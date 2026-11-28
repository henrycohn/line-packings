module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_21_gram544_run : box27686_21_gram532_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram532_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram532_right

private def box27686_21_gram544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram532_right 0 0 1 7 (-82107188418115) false).map Grid.toRows)
private def box27686_21_gram544_left : Option (Grid 12) := box27686_21_gram544_leftRows.map Grid.ofRows
private theorem box27686_21_gram544_left_eq : splitChild? row27686Orientation.signs box27686_21_gram532_right 0 0 1 7 (-82107188418115) false = box27686_21_gram544_left := by decide +kernel

private def box27686_21_gram544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram532_right 0 0 1 7 (-82107188418115) true).map Grid.toRows)
private def box27686_21_gram544_right : Option (Grid 12) := box27686_21_gram544_rightRows.map Grid.ofRows
private theorem box27686_21_gram544_right_eq : splitChild? row27686Orientation.signs box27686_21_gram532_right 0 0 1 7 (-82107188418115) true = box27686_21_gram544_right := by decide +kernel

private def box27686_21_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram544_left.bind (run row27686Orientation.signs 7 0x9731403132709143a37143717031))).map Grid.toRows)
private def box27686_21_gram545_run0 : Option (Grid 12) := box27686_21_gram545_run0Rows.map Grid.ofRows
private theorem box27686_21_gram545_run0_eq : (box27686_21_gram544_left.bind (run row27686Orientation.signs 7 0x9731403132709143a37143717031)) = box27686_21_gram545_run0 := by decide +kernel

private theorem box27686_21_gram545_run : box27686_21_gram544_left.bind (run row27686Orientation.signs 7 0x9731403132709143a37143717031) = box27686_21_gram545_run0 :=
  box27686_21_gram545_run0_eq

private def box27686_21_gram545_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram545_run0 0 0 1 10 (127832457398717) false).map Grid.toRows)
private def box27686_21_gram545_left : Option (Grid 12) := box27686_21_gram545_leftRows.map Grid.ofRows
private theorem box27686_21_gram545_left_eq : splitChild? row27686Orientation.signs box27686_21_gram545_run0 0 0 1 10 (127832457398717) false = box27686_21_gram545_left := by decide +kernel

private def box27686_21_gram545_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram545_run0 0 0 1 10 (127832457398717) true).map Grid.toRows)
private def box27686_21_gram545_right : Option (Grid 12) := box27686_21_gram545_rightRows.map Grid.ofRows
private theorem box27686_21_gram545_right_eq : splitChild? row27686Orientation.signs box27686_21_gram545_run0 0 0 1 10 (127832457398717) true = box27686_21_gram545_right := by decide +kernel

private def box27686_21_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram545_left.bind (run row27686Orientation.signs 32 0x52b6b265b2a3b573a2735273ba81b7818741a341a490b398b198b794917498a3b193a940b398a09490a38493a9839783987381735371a341a9409740981087a380a3a07387a175a1a471a371a341))).map Grid.toRows)
private def box27686_21_gram546_run0 : Option (Grid 12) := box27686_21_gram546_run0Rows.map Grid.ofRows
private theorem box27686_21_gram546_run0_eq : (box27686_21_gram545_left.bind (run row27686Orientation.signs 32 0x52b6b265b2a3b573a2735273ba81b7818741a341a490b398b198b794917498a3b193a940b398a09490a38493a9839783987381735371a341a9409740981087a380a3a07387a175a1a471a371a341)) = box27686_21_gram546_run0 := by decide +kernel

private def box27686_21_gram546_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram546_run0.bind (run row27686Orientation.signs 7 0x52b6b265b2a3b573a2735273ba81))).map Grid.toRows)
private def box27686_21_gram546_run32 : Option (Grid 12) := box27686_21_gram546_run32Rows.map Grid.ofRows
private theorem box27686_21_gram546_run32_eq : (box27686_21_gram546_run0.bind (run row27686Orientation.signs 7 0x52b6b265b2a3b573a2735273ba81)) = box27686_21_gram546_run32 := by decide +kernel

private theorem box27686_21_gram546_run : box27686_21_gram545_left.bind (run row27686Orientation.signs 39 0x52b6b265b2a3b573a2735273ba81b7818741a341a490b398b198b794917498a3b193a940b398a09490a38493a9839783987381735371a341a9409740981087a380a3a07387a175a1a471a371a341) = box27686_21_gram546_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x52b6b265b2a3b573a2735273ba81b7818741a341a490b398b198b794917498a3b193a940b398a09490a38493a9839783987381735371a341a9409740981087a380a3a07387a175a1a471a371a341 box27686_21_gram546_run0_eq (box27686_21_gram546_run32_eq)

def box27686_21_gram546 : Tree 12 := .close 39 0x52b6b265b2a3b573a2735273ba81b7818741a341a490b398b198b794917498a3b193a940b398a09490a38493a9839783987381735371a341a9409740981087a380a3a07387a175a1a471a371a341
private theorem box27686_21_gram546_checked : box27686_21_gram546.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram545_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram546_run (by decide +kernel)

private def box27686_21_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram545_right.bind (run row27686Orientation.signs 21 0x87416320849360525031a940984087a35273a073807384715371a34184a7a67587a387a175a1a471a341))).map Grid.toRows)
private def box27686_21_gram547_run0 : Option (Grid 12) := box27686_21_gram547_run0Rows.map Grid.ofRows
private theorem box27686_21_gram547_run0_eq : (box27686_21_gram545_right.bind (run row27686Orientation.signs 21 0x87416320849360525031a940984087a35273a073807384715371a34184a7a67587a387a175a1a471a341)) = box27686_21_gram547_run0 := by decide +kernel

private theorem box27686_21_gram547_run : box27686_21_gram545_right.bind (run row27686Orientation.signs 21 0x87416320849360525031a940984087a35273a073807384715371a34184a7a67587a387a175a1a471a341) = box27686_21_gram547_run0 :=
  box27686_21_gram547_run0_eq

private def box27686_21_gram547_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram547_run0 0 0 3 7 (12071748093761) false).map Grid.toRows)
private def box27686_21_gram547_left : Option (Grid 12) := box27686_21_gram547_leftRows.map Grid.ofRows
private theorem box27686_21_gram547_left_eq : splitChild? row27686Orientation.signs box27686_21_gram547_run0 0 0 3 7 (12071748093761) false = box27686_21_gram547_left := by decide +kernel

private def box27686_21_gram547_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram547_run0 0 0 3 7 (12071748093761) true).map Grid.toRows)
private def box27686_21_gram547_right : Option (Grid 12) := box27686_21_gram547_rightRows.map Grid.ofRows
private theorem box27686_21_gram547_right_eq : splitChild? row27686Orientation.signs box27686_21_gram547_run0 0 0 3 7 (12071748093761) true = box27686_21_gram547_right := by decide +kernel

private def box27686_21_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram547_left.bind (run row27686Orientation.signs 32 0xa965a693956263529671957192a096b863b8b3989174a98397839873a2735273a34186213270a940974061a587a390a3a983827381732173a073a65376536352a3715371437170313270))).map Grid.toRows)
private def box27686_21_gram548_run0 : Option (Grid 12) := box27686_21_gram548_run0Rows.map Grid.ofRows
private theorem box27686_21_gram548_run0_eq : (box27686_21_gram547_left.bind (run row27686Orientation.signs 32 0xa965a693956263529671957192a096b863b8b3989174a98397839873a2735273a34186213270a940974061a587a390a3a983827381732173a073a65376536352a3715371437170313270)) = box27686_21_gram548_run0 := by decide +kernel

private def box27686_21_gram548_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram548_run0.bind (run row27686Orientation.signs 5 0xa965a693956263529671))).map Grid.toRows)
private def box27686_21_gram548_run32 : Option (Grid 12) := box27686_21_gram548_run32Rows.map Grid.ofRows
private theorem box27686_21_gram548_run32_eq : (box27686_21_gram548_run0.bind (run row27686Orientation.signs 5 0xa965a693956263529671)) = box27686_21_gram548_run32 := by decide +kernel

private theorem box27686_21_gram548_run : box27686_21_gram547_left.bind (run row27686Orientation.signs 37 0xa965a693956263529671957192a096b863b8b3989174a98397839873a2735273a34186213270a940974061a587a390a3a983827381732173a073a65376536352a3715371437170313270) = box27686_21_gram548_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xa965a693956263529671957192a096b863b8b3989174a98397839873a2735273a34186213270a940974061a587a390a3a983827381732173a073a65376536352a3715371437170313270 box27686_21_gram548_run0_eq (box27686_21_gram548_run32_eq)

def box27686_21_gram548 : Tree 12 := .close 37 0xa965a693956263529671957192a096b863b8b3989174a98397839873a2735273a34186213270a940974061a587a390a3a983827381732173a073a65376536352a3715371437170313270
private theorem box27686_21_gram548_checked : box27686_21_gram548.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram547_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram548_run (by decide +kernel)

private def box27686_21_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram547_right.bind (run row27686Orientation.signs 32 0x7062769160919671974060a996b861a5917498a390a3978398734031a6218621a9409740914061a587a382a390a3a983a273827381732173a073a65376536352a3715371437170313270))).map Grid.toRows)
private def box27686_21_gram549_run0 : Option (Grid 12) := box27686_21_gram549_run0Rows.map Grid.ofRows
private theorem box27686_21_gram549_run0_eq : (box27686_21_gram547_right.bind (run row27686Orientation.signs 32 0x7062769160919671974060a996b861a5917498a390a3978398734031a6218621a9409740914061a587a382a390a3a983a273827381732173a073a65376536352a3715371437170313270)) = box27686_21_gram549_run0 := by decide +kernel

private def box27686_21_gram549_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram549_run0.bind (run row27686Orientation.signs 5 0x70627691609196719740))).map Grid.toRows)
private def box27686_21_gram549_run32 : Option (Grid 12) := box27686_21_gram549_run32Rows.map Grid.ofRows
private theorem box27686_21_gram549_run32_eq : (box27686_21_gram549_run0.bind (run row27686Orientation.signs 5 0x70627691609196719740)) = box27686_21_gram549_run32 := by decide +kernel

private theorem box27686_21_gram549_run : box27686_21_gram547_right.bind (run row27686Orientation.signs 37 0x7062769160919671974060a996b861a5917498a390a3978398734031a6218621a9409740914061a587a382a390a3a983a273827381732173a073a65376536352a3715371437170313270) = box27686_21_gram549_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x7062769160919671974060a996b861a5917498a390a3978398734031a6218621a9409740914061a587a382a390a3a983a273827381732173a073a65376536352a3715371437170313270 box27686_21_gram549_run0_eq (box27686_21_gram549_run32_eq)

def box27686_21_gram549 : Tree 12 := .close 37 0x7062769160919671974060a996b861a5917498a390a3978398734031a6218621a9409740914061a587a382a390a3a983a273827381732173a073a65376536352a3715371437170313270
private theorem box27686_21_gram549_checked : box27686_21_gram549.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram547_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram549_run (by decide +kernel)

def box27686_21_gram547 : Tree 12 := .split 21 0x87416320849360525031a940984087a35273a073807384715371a34184a7a67587a387a175a1a471a341 3 7 (12071748093761) box27686_21_gram548 box27686_21_gram549
private theorem box27686_21_gram547_checked : box27686_21_gram547.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram545_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram547_run box27686_21_gram547_left_eq box27686_21_gram547_right_eq box27686_21_gram548_checked box27686_21_gram549_checked

def box27686_21_gram545 : Tree 12 := .split 7 0x9731403132709143a37143717031 1 10 (127832457398717) box27686_21_gram546 box27686_21_gram547
private theorem box27686_21_gram545_checked : box27686_21_gram545.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram544_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram545_run box27686_21_gram545_left_eq box27686_21_gram545_right_eq box27686_21_gram546_checked box27686_21_gram547_checked

private def box27686_21_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram544_right.bind (run row27686Orientation.signs 20 0x849321739853954354715371a9408573a0734031327087a375a375a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_21_gram550_run0 : Option (Grid 12) := box27686_21_gram550_run0Rows.map Grid.ofRows
private theorem box27686_21_gram550_run0_eq : (box27686_21_gram544_right.bind (run row27686Orientation.signs 20 0x849321739853954354715371a9408573a0734031327087a375a375a1a471a3716371537143717031)) = box27686_21_gram550_run0 := by decide +kernel

private theorem box27686_21_gram550_run : box27686_21_gram544_right.bind (run row27686Orientation.signs 20 0x849321739853954354715371a9408573a0734031327087a375a375a1a471a3716371537143717031) = box27686_21_gram550_run0 :=
  box27686_21_gram550_run0_eq

private def box27686_21_gram550_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram550_run0 0 0 1 10 (127832457398717) false).map Grid.toRows)
private def box27686_21_gram550_left : Option (Grid 12) := box27686_21_gram550_leftRows.map Grid.ofRows
private theorem box27686_21_gram550_left_eq : splitChild? row27686Orientation.signs box27686_21_gram550_run0 0 0 1 10 (127832457398717) false = box27686_21_gram550_left := by decide +kernel

private def box27686_21_gram550_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram550_run0 0 0 1 10 (127832457398717) true).map Grid.toRows)
private def box27686_21_gram550_right : Option (Grid 12) := box27686_21_gram550_rightRows.map Grid.ofRows
private theorem box27686_21_gram550_right_eq : splitChild? row27686Orientation.signs box27686_21_gram550_run0 0 0 1 10 (127832457398717) true = box27686_21_gram550_right := by decide +kernel

private def box27686_21_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram550_left.bind (run row27686Orientation.signs 32 0x529696a5a6939562967196b861a592a3a693769263529671974186213270a9409840914096b861a59574917492a390a38493a9839783a2738273527381732173a0738073a653765363528471a05170518741503186213270a940984061a587a390a38493a9838273527381732173a07380735073a65363528471547153717051a341a9409840321084a787a390a380a3a98352732173a07380735073637287a175a1a471a371a3413210))).map Grid.toRows)
private def box27686_21_gram551_run0 : Option (Grid 12) := box27686_21_gram551_run0Rows.map Grid.ofRows
private theorem box27686_21_gram551_run0_eq : (box27686_21_gram550_left.bind (run row27686Orientation.signs 32 0x529696a5a6939562967196b861a592a3a693769263529671974186213270a9409840914096b861a59574917492a390a38493a9839783a2738273527381732173a0738073a653765363528471a05170518741503186213270a940984061a587a390a38493a9838273527381732173a07380735073a65363528471547153717051a341a9409840321084a787a390a380a3a98352732173a07380735073637287a175a1a471a371a3413210)) = box27686_21_gram551_run0 := by decide +kernel

private def box27686_21_gram551_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram551_run0.bind (run row27686Orientation.signs 32 0x529696a5a6939562967196b861a592a3a693769263529671974186213270a9409840914096b861a59574917492a390a38493a9839783a2738273527381732173a0738073a653765363528471a05170518741503186213270a940984061a587a390a38493a98382735273))).map Grid.toRows)
private def box27686_21_gram551_run32 : Option (Grid 12) := box27686_21_gram551_run32Rows.map Grid.ofRows
private theorem box27686_21_gram551_run32_eq : (box27686_21_gram551_run0.bind (run row27686Orientation.signs 32 0x529696a5a6939562967196b861a592a3a693769263529671974186213270a9409840914096b861a59574917492a390a38493a9839783a2738273527381732173a0738073a653765363528471a05170518741503186213270a940984061a587a390a38493a98382735273)) = box27686_21_gram551_run32 := by decide +kernel

private def box27686_21_gram551_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram551_run32.bind (run row27686Orientation.signs 21 0x529696a5a6939562967196b861a592a3a693769263529671974186213270a9409840914096b861a59574))).map Grid.toRows)
private def box27686_21_gram551_run64 : Option (Grid 12) := box27686_21_gram551_run64Rows.map Grid.ofRows
private theorem box27686_21_gram551_run64_eq : (box27686_21_gram551_run32.bind (run row27686Orientation.signs 21 0x529696a5a6939562967196b861a592a3a693769263529671974186213270a9409840914096b861a59574)) = box27686_21_gram551_run64 := by decide +kernel

private theorem box27686_21_gram551_run : box27686_21_gram550_left.bind (run row27686Orientation.signs 85 0x529696a5a6939562967196b861a592a3a693769263529671974186213270a9409840914096b861a59574917492a390a38493a9839783a2738273527381732173a0738073a653765363528471a05170518741503186213270a940984061a587a390a38493a9838273527381732173a07380735073a65363528471547153717051a341a9409840321084a787a390a380a3a98352732173a07380735073637287a175a1a471a371a3413210) = box27686_21_gram551_run64 :=
  run_from_eq row27686Orientation.signs 32 53 0x529696a5a6939562967196b861a592a3a693769263529671974186213270a9409840914096b861a59574917492a390a38493a9839783a2738273527381732173a0738073a653765363528471a05170518741503186213270a940984061a587a390a38493a9838273527381732173a07380735073a65363528471547153717051a341a9409840321084a787a390a380a3a98352732173a07380735073637287a175a1a471a371a3413210 box27686_21_gram551_run0_eq (run_from_eq row27686Orientation.signs 32 21 0x529696a5a6939562967196b861a592a3a693769263529671974186213270a9409840914096b861a59574917492a390a38493a9839783a2738273527381732173a0738073a653765363528471a05170518741503186213270a940984061a587a390a38493a98382735273 box27686_21_gram551_run32_eq (box27686_21_gram551_run64_eq))

def box27686_21_gram551 : Tree 12 := .close 85 0x529696a5a6939562967196b861a592a3a693769263529671974186213270a9409840914096b861a59574917492a390a38493a9839783a2738273527381732173a0738073a653765363528471a05170518741503186213270a940984061a587a390a38493a9838273527381732173a07380735073a65363528471547153717051a341a9409840321084a787a390a380a3a98352732173a07380735073637287a175a1a471a371a3413210
private theorem box27686_21_gram551_checked : box27686_21_gram551.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram550_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram551_run (by decide +kernel)

private def box27686_21_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram550_right.bind (run row27686Orientation.signs 14 0x84717051503198405371a34184a7527380735073637287a175a1a471))).map Grid.toRows)
private def box27686_21_gram552_run0 : Option (Grid 12) := box27686_21_gram552_run0Rows.map Grid.ofRows
private theorem box27686_21_gram552_run0_eq : (box27686_21_gram550_right.bind (run row27686Orientation.signs 14 0x84717051503198405371a34184a7527380735073637287a175a1a471)) = box27686_21_gram552_run0 := by decide +kernel

private theorem box27686_21_gram552_run : box27686_21_gram550_right.bind (run row27686Orientation.signs 14 0x84717051503198405371a34184a7527380735073637287a175a1a471) = box27686_21_gram552_run0 :=
  box27686_21_gram552_run0_eq

private def box27686_21_gram552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram552_run0 0 0 3 7 (12071748093761) false).map Grid.toRows)
private def box27686_21_gram552_left : Option (Grid 12) := box27686_21_gram552_leftRows.map Grid.ofRows
private theorem box27686_21_gram552_left_eq : splitChild? row27686Orientation.signs box27686_21_gram552_run0 0 0 3 7 (12071748093761) false = box27686_21_gram552_left := by decide +kernel

private def box27686_21_gram552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram552_run0 0 0 3 7 (12071748093761) true).map Grid.toRows)
private def box27686_21_gram552_right : Option (Grid 12) := box27686_21_gram552_rightRows.map Grid.ofRows
private theorem box27686_21_gram552_right_eq : splitChild? row27686Orientation.signs box27686_21_gram552_run0 0 0 3 7 (12071748093761) true = box27686_21_gram552_right := by decide +kernel

private def box27686_21_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram552_left.bind (run row27686Orientation.signs 32 0x98b696a586a5a6938573956263529671637198409540321086b996b8527321738073507376a2763287a19671847154719741a6218621a94098409140321061a592a390a38493a983a27382738173217380737653635284715371973150314031a6213270a9409840914061a587a375a390a380a38493a983a27352732173a0738073a65391436352a3715371437170313270))).map Grid.toRows)
private def box27686_21_gram553_run0 : Option (Grid 12) := box27686_21_gram553_run0Rows.map Grid.ofRows
private theorem box27686_21_gram553_run0_eq : (box27686_21_gram552_left.bind (run row27686Orientation.signs 32 0x98b696a586a5a6938573956263529671637198409540321086b996b8527321738073507376a2763287a19671847154719741a6218621a94098409140321061a592a390a38493a983a27382738173217380737653635284715371973150314031a6213270a9409840914061a587a375a390a380a38493a983a27352732173a0738073a65391436352a3715371437170313270)) = box27686_21_gram553_run0 := by decide +kernel

private def box27686_21_gram553_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram553_run0.bind (run row27686Orientation.signs 32 0x98b696a586a5a6938573956263529671637198409540321086b996b8527321738073507376a2763287a19671847154719741a6218621a94098409140321061a592a390a38493a983a2738273817321738073))).map Grid.toRows)
private def box27686_21_gram553_run32 : Option (Grid 12) := box27686_21_gram553_run32Rows.map Grid.ofRows
private theorem box27686_21_gram553_run32_eq : (box27686_21_gram553_run0.bind (run row27686Orientation.signs 32 0x98b696a586a5a6938573956263529671637198409540321086b996b8527321738073507376a2763287a19671847154719741a6218621a94098409140321061a592a390a38493a983a2738273817321738073)) = box27686_21_gram553_run32 := by decide +kernel

private def box27686_21_gram553_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram553_run32.bind (run row27686Orientation.signs 9 0x98b696a586a5a69385739562635296716371))).map Grid.toRows)
private def box27686_21_gram553_run64 : Option (Grid 12) := box27686_21_gram553_run64Rows.map Grid.ofRows
private theorem box27686_21_gram553_run64_eq : (box27686_21_gram553_run32.bind (run row27686Orientation.signs 9 0x98b696a586a5a69385739562635296716371)) = box27686_21_gram553_run64 := by decide +kernel

private theorem box27686_21_gram553_run : box27686_21_gram552_left.bind (run row27686Orientation.signs 73 0x98b696a586a5a6938573956263529671637198409540321086b996b8527321738073507376a2763287a19671847154719741a6218621a94098409140321061a592a390a38493a983a27382738173217380737653635284715371973150314031a6213270a9409840914061a587a375a390a380a38493a983a27352732173a0738073a65391436352a3715371437170313270) = box27686_21_gram553_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x98b696a586a5a6938573956263529671637198409540321086b996b8527321738073507376a2763287a19671847154719741a6218621a94098409140321061a592a390a38493a983a27382738173217380737653635284715371973150314031a6213270a9409840914061a587a375a390a380a38493a983a27352732173a0738073a65391436352a3715371437170313270 box27686_21_gram553_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x98b696a586a5a6938573956263529671637198409540321086b996b8527321738073507376a2763287a19671847154719741a6218621a94098409140321061a592a390a38493a983a2738273817321738073 box27686_21_gram553_run32_eq (box27686_21_gram553_run64_eq))

def box27686_21_gram553 : Tree 12 := .close 73 0x98b696a586a5a6938573956263529671637198409540321086b996b8527321738073507376a2763287a19671847154719741a6218621a94098409140321061a592a390a38493a983a27382738173217380737653635284715371973150314031a6213270a9409840914061a587a375a390a380a38493a983a27352732173a0738073a65391436352a3715371437170313270
private theorem box27686_21_gram553_checked : box27686_21_gram553.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram552_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram553_run (by decide +kernel)

private def box27686_21_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram552_right.bind (run row27686Orientation.signs 32 0x986363727691967186217621321086b996b861a59671a621862198409740914061a590a38493a9839783a273827381732173807376536352847197314031a6213270a940984061a587a390a380a38493a983a27352732173a073a65391436352a37163715371437170313270))).map Grid.toRows)
private def box27686_21_gram554_run0 : Option (Grid 12) := box27686_21_gram554_run0Rows.map Grid.ofRows
private theorem box27686_21_gram554_run0_eq : (box27686_21_gram552_right.bind (run row27686Orientation.signs 32 0x986363727691967186217621321086b996b861a59671a621862198409740914061a590a38493a9839783a273827381732173807376536352847197314031a6213270a940984061a587a390a380a38493a983a27352732173a073a65391436352a37163715371437170313270)) = box27686_21_gram554_run0 := by decide +kernel

private def box27686_21_gram554_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram554_run0.bind (run row27686Orientation.signs 22 0x986363727691967186217621321086b996b861a59671a621862198409740914061a590a38493a9839783a273))).map Grid.toRows)
private def box27686_21_gram554_run32 : Option (Grid 12) := box27686_21_gram554_run32Rows.map Grid.ofRows
private theorem box27686_21_gram554_run32_eq : (box27686_21_gram554_run0.bind (run row27686Orientation.signs 22 0x986363727691967186217621321086b996b861a59671a621862198409740914061a590a38493a9839783a273)) = box27686_21_gram554_run32 := by decide +kernel

private theorem box27686_21_gram554_run : box27686_21_gram552_right.bind (run row27686Orientation.signs 54 0x986363727691967186217621321086b996b861a59671a621862198409740914061a590a38493a9839783a273827381732173807376536352847197314031a6213270a940984061a587a390a380a38493a983a27352732173a073a65391436352a37163715371437170313270) = box27686_21_gram554_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x986363727691967186217621321086b996b861a59671a621862198409740914061a590a38493a9839783a273827381732173807376536352847197314031a6213270a940984061a587a390a380a38493a983a27352732173a073a65391436352a37163715371437170313270 box27686_21_gram554_run0_eq (box27686_21_gram554_run32_eq)

def box27686_21_gram554 : Tree 12 := .close 54 0x986363727691967186217621321086b996b861a59671a621862198409740914061a590a38493a9839783a273827381732173807376536352847197314031a6213270a940984061a587a390a380a38493a983a27352732173a073a65391436352a37163715371437170313270
private theorem box27686_21_gram554_checked : box27686_21_gram554.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram552_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram554_run (by decide +kernel)

def box27686_21_gram552 : Tree 12 := .split 14 0x84717051503198405371a34184a7527380735073637287a175a1a471 3 7 (12071748093761) box27686_21_gram553 box27686_21_gram554
private theorem box27686_21_gram552_checked : box27686_21_gram552.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram550_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram552_run box27686_21_gram552_left_eq box27686_21_gram552_right_eq box27686_21_gram553_checked box27686_21_gram554_checked

def box27686_21_gram550 : Tree 12 := .split 20 0x849321739853954354715371a9408573a0734031327087a375a375a1a471a3716371537143717031 1 10 (127832457398717) box27686_21_gram551 box27686_21_gram552
private theorem box27686_21_gram550_checked : box27686_21_gram550.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram544_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram550_run box27686_21_gram550_left_eq box27686_21_gram550_right_eq box27686_21_gram551_checked box27686_21_gram552_checked

def box27686_21_gram544 : Tree 12 := .split 0 0x0 1 7 (-82107188418115) box27686_21_gram545 box27686_21_gram550
theorem box27686_21_gram544_checked : box27686_21_gram544.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram532_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram544_run box27686_21_gram544_left_eq box27686_21_gram544_right_eq box27686_21_gram545_checked box27686_21_gram550_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
