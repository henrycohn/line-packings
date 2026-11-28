module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box05.Bounds

/-! # Gram checks for row 23830 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23830_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram0_left.bind (run row23830Orientation.signs 11 0x42515021213032102153213032102153213032102153))).map Grid.toRows)
private def box23830_5_gram1_run0 : Option (Grid 12) := box23830_5_gram1_run0Rows.map Grid.ofRows
private theorem box23830_5_gram1_run0_eq : (box23830_5_gram0_left.bind (run row23830Orientation.signs 11 0x42515021213032102153213032102153213032102153)) = box23830_5_gram1_run0 := by decide +kernel

private theorem box23830_5_gram1_run : box23830_5_gram0_left.bind (run row23830Orientation.signs 11 0x42515021213032102153213032102153213032102153) = box23830_5_gram1_run0 :=
  box23830_5_gram1_run0_eq

private def box23830_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram1_run0 0 0 1 11 (65738790323292) false).map Grid.toRows)
private def box23830_5_gram1_left : Option (Grid 12) := box23830_5_gram1_leftRows.map Grid.ofRows
private theorem box23830_5_gram1_left_eq : splitChild? row23830Orientation.signs box23830_5_gram1_run0 0 0 1 11 (65738790323292) false = box23830_5_gram1_left := by decide +kernel

private def box23830_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram1_run0 0 0 1 11 (65738790323292) true).map Grid.toRows)
private def box23830_5_gram1_right : Option (Grid 12) := box23830_5_gram1_rightRows.map Grid.ofRows
private theorem box23830_5_gram1_right_eq : splitChild? row23830Orientation.signs box23830_5_gram1_run0 0 0 1 11 (65738790323292) true = box23830_5_gram1_right := by decide +kernel

private def box23830_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram1_left.bind (run row23830Orientation.signs 32 0x7385b154425385b154b1405143215021324021304253215340514321502132402130b154425321533240425354b140514321502132402130b1544253215354b1432132402130b1544253215354b140514321502132402130b1544253215354b140514321502132402130b1544253215354b140514321502132402130b1544253215354b1432132402130b1544253215354b143213240b154425354b184514321b154425354b1b041))).map Grid.toRows)
private def box23830_5_gram2_run0 : Option (Grid 12) := box23830_5_gram2_run0Rows.map Grid.ofRows
private theorem box23830_5_gram2_run0_eq : (box23830_5_gram1_left.bind (run row23830Orientation.signs 32 0x7385b154425385b154b1405143215021324021304253215340514321502132402130b154425321533240425354b140514321502132402130b1544253215354b1432132402130b1544253215354b140514321502132402130b1544253215354b140514321502132402130b1544253215354b140514321502132402130b1544253215354b1432132402130b1544253215354b143213240b154425354b184514321b154425354b1b041)) = box23830_5_gram2_run0 := by decide +kernel

private def box23830_5_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram2_run0.bind (run row23830Orientation.signs 32 0x7385b154425385b154b1405143215021324021304253215340514321502132402130b154425321533240425354b140514321502132402130b1544253215354b1432132402130b1544253215354b140514321502132402130b1544253215354b14051432150213240))).map Grid.toRows)
private def box23830_5_gram2_run32 : Option (Grid 12) := box23830_5_gram2_run32Rows.map Grid.ofRows
private theorem box23830_5_gram2_run32_eq : (box23830_5_gram2_run0.bind (run row23830Orientation.signs 32 0x7385b154425385b154b1405143215021324021304253215340514321502132402130b154425321533240425354b140514321502132402130b1544253215354b1432132402130b1544253215354b140514321502132402130b1544253215354b14051432150213240)) = box23830_5_gram2_run32 := by decide +kernel

private def box23830_5_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram2_run32.bind (run row23830Orientation.signs 20 0x7385b154425385b154b1405143215021324021304253215340514321502132402130b15442532153))).map Grid.toRows)
private def box23830_5_gram2_run64 : Option (Grid 12) := box23830_5_gram2_run64Rows.map Grid.ofRows
private theorem box23830_5_gram2_run64_eq : (box23830_5_gram2_run32.bind (run row23830Orientation.signs 20 0x7385b154425385b154b1405143215021324021304253215340514321502132402130b15442532153)) = box23830_5_gram2_run64 := by decide +kernel

private theorem box23830_5_gram2_run : box23830_5_gram1_left.bind (run row23830Orientation.signs 84 0x7385b154425385b154b1405143215021324021304253215340514321502132402130b154425321533240425354b140514321502132402130b1544253215354b1432132402130b1544253215354b140514321502132402130b1544253215354b140514321502132402130b1544253215354b140514321502132402130b1544253215354b1432132402130b1544253215354b143213240b154425354b184514321b154425354b1b041) = box23830_5_gram2_run64 :=
  run_from_eq row23830Orientation.signs 32 52 0x7385b154425385b154b1405143215021324021304253215340514321502132402130b154425321533240425354b140514321502132402130b1544253215354b1432132402130b1544253215354b140514321502132402130b1544253215354b140514321502132402130b1544253215354b140514321502132402130b1544253215354b1432132402130b1544253215354b143213240b154425354b184514321b154425354b1b041 box23830_5_gram2_run0_eq (run_from_eq row23830Orientation.signs 32 20 0x7385b154425385b154b1405143215021324021304253215340514321502132402130b154425321533240425354b140514321502132402130b1544253215354b1432132402130b1544253215354b140514321502132402130b1544253215354b14051432150213240 box23830_5_gram2_run32_eq (box23830_5_gram2_run64_eq))

private def box23830_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram2_run64 0 0 0 5 (173070790357882) false).map Grid.toRows)
private def box23830_5_gram2_left : Option (Grid 12) := box23830_5_gram2_leftRows.map Grid.ofRows
private theorem box23830_5_gram2_left_eq : splitChild? row23830Orientation.signs box23830_5_gram2_run64 0 0 0 5 (173070790357882) false = box23830_5_gram2_left := by decide +kernel

private def box23830_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram2_run64 0 0 0 5 (173070790357882) true).map Grid.toRows)
private def box23830_5_gram2_right : Option (Grid 12) := box23830_5_gram2_rightRows.map Grid.ofRows
private theorem box23830_5_gram2_right_eq : splitChild? row23830Orientation.signs box23830_5_gram2_run64 0 0 0 5 (173070790357882) true = box23830_5_gram2_right := by decide +kernel

private def box23830_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram2_left.bind (run row23830Orientation.signs 32 0x658785b6867585b476a465b28672764275328432743286b182b1b251823164b061b0b69032402140213074205310b210738542537053904386427532703285b184b154b1b05140514321502164902150324021305310))).map Grid.toRows)
private def box23830_5_gram3_run0 : Option (Grid 12) := box23830_5_gram3_run0Rows.map Grid.ofRows
private theorem box23830_5_gram3_run0_eq : (box23830_5_gram2_left.bind (run row23830Orientation.signs 32 0x658785b6867585b476a465b28672764275328432743286b182b1b251823164b061b0b69032402140213074205310b210738542537053904386427532703285b184b154b1b05140514321502164902150324021305310)) = box23830_5_gram3_run0 := by decide +kernel

private def box23830_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram3_run0.bind (run row23830Orientation.signs 11 0x658785b6867585b476a465b286727642753284327432))).map Grid.toRows)
private def box23830_5_gram3_run32 : Option (Grid 12) := box23830_5_gram3_run32Rows.map Grid.ofRows
private theorem box23830_5_gram3_run32_eq : (box23830_5_gram3_run0.bind (run row23830Orientation.signs 11 0x658785b6867585b476a465b286727642753284327432)) = box23830_5_gram3_run32 := by decide +kernel

private theorem box23830_5_gram3_run : box23830_5_gram2_left.bind (run row23830Orientation.signs 43 0x658785b6867585b476a465b28672764275328432743286b182b1b251823164b061b0b69032402140213074205310b210738542537053904386427532703285b184b154b1b05140514321502164902150324021305310) = box23830_5_gram3_run32 :=
  run_from_eq row23830Orientation.signs 32 11 0x658785b6867585b476a465b28672764275328432743286b182b1b251823164b061b0b69032402140213074205310b210738542537053904386427532703285b184b154b1b05140514321502164902150324021305310 box23830_5_gram3_run0_eq (box23830_5_gram3_run32_eq)

def box23830_5_gram3 : Tree 12 := .close 43 0x658785b6867585b476a465b28672764275328432743286b182b1b251823164b061b0b69032402140213074205310b210738542537053904386427532703285b184b154b1b05140514321502164902150324021305310
private theorem box23830_5_gram3_checked : box23830_5_gram3.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box23830_5_gram3_run (by decide +kernel)

private def box23830_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram2_right.bind (run row23830Orientation.signs 32 0x658785b6867576a465727642743286b165b164b061b0b6903240742064a776a44253904376427432703294b064b0b69064903240742043107385425390438642703284b1b051405143216490324021305310))).map Grid.toRows)
private def box23830_5_gram4_run0 : Option (Grid 12) := box23830_5_gram4_run0Rows.map Grid.ofRows
private theorem box23830_5_gram4_run0_eq : (box23830_5_gram2_right.bind (run row23830Orientation.signs 32 0x658785b6867576a465727642743286b165b164b061b0b6903240742064a776a44253904376427432703294b064b0b69064903240742043107385425390438642703284b1b051405143216490324021305310)) = box23830_5_gram4_run0 := by decide +kernel

private def box23830_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram4_run0.bind (run row23830Orientation.signs 9 0x658785b6867576a465727642743286b165b1))).map Grid.toRows)
private def box23830_5_gram4_run32 : Option (Grid 12) := box23830_5_gram4_run32Rows.map Grid.ofRows
private theorem box23830_5_gram4_run32_eq : (box23830_5_gram4_run0.bind (run row23830Orientation.signs 9 0x658785b6867576a465727642743286b165b1)) = box23830_5_gram4_run32 := by decide +kernel

private theorem box23830_5_gram4_run : box23830_5_gram2_right.bind (run row23830Orientation.signs 41 0x658785b6867576a465727642743286b165b164b061b0b6903240742064a776a44253904376427432703294b064b0b69064903240742043107385425390438642703284b1b051405143216490324021305310) = box23830_5_gram4_run32 :=
  run_from_eq row23830Orientation.signs 32 9 0x658785b6867576a465727642743286b165b164b061b0b6903240742064a776a44253904376427432703294b064b0b69064903240742043107385425390438642703284b1b051405143216490324021305310 box23830_5_gram4_run0_eq (box23830_5_gram4_run32_eq)

def box23830_5_gram4 : Tree 12 := .close 41 0x658785b6867576a465727642743286b165b164b061b0b6903240742064a776a44253904376427432703294b064b0b69064903240742043107385425390438642703284b1b051405143216490324021305310
private theorem box23830_5_gram4_checked : box23830_5_gram4.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box23830_5_gram4_run (by decide +kernel)

def box23830_5_gram2 : Tree 12 := .split 84 0x7385b154425385b154b1405143215021324021304253215340514321502132402130b154425321533240425354b140514321502132402130b1544253215354b1432132402130b1544253215354b140514321502132402130b1544253215354b140514321502132402130b1544253215354b140514321502132402130b1544253215354b1432132402130b1544253215354b143213240b154425354b184514321b154425354b1b041 0 5 (173070790357882) box23830_5_gram3 box23830_5_gram4
private theorem box23830_5_gram2_checked : box23830_5_gram2.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box23830_5_gram2_run box23830_5_gram2_left_eq box23830_5_gram2_right_eq box23830_5_gram3_checked box23830_5_gram4_checked

private theorem box23830_5_gram5_run : box23830_5_gram1_right.bind (run row23830Orientation.signs 0 0x0) = box23830_5_gram1_right :=
  run_from_zero row23830Orientation.signs 0 box23830_5_gram1_right

private def box23830_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram1_right 0 0 0 5 (162939057227888) false).map Grid.toRows)
private def box23830_5_gram5_left : Option (Grid 12) := box23830_5_gram5_leftRows.map Grid.ofRows
private theorem box23830_5_gram5_left_eq : splitChild? row23830Orientation.signs box23830_5_gram1_right 0 0 0 5 (162939057227888) false = box23830_5_gram5_left := by decide +kernel

private def box23830_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram1_right 0 0 0 5 (162939057227888) true).map Grid.toRows)
private def box23830_5_gram5_right : Option (Grid 12) := box23830_5_gram5_rightRows.map Grid.ofRows
private theorem box23830_5_gram5_right_eq : splitChild? row23830Orientation.signs box23830_5_gram1_right 0 0 0 5 (162939057227888) true = box23830_5_gram5_right := by decide +kernel

private def box23830_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram5_left.bind (run row23830Orientation.signs 23 0x50212130215332515321213053203210215321305320531032105021215021303210502121502130321050212150))).map Grid.toRows)
private def box23830_5_gram6_run0 : Option (Grid 12) := box23830_5_gram6_run0Rows.map Grid.ofRows
private theorem box23830_5_gram6_run0_eq : (box23830_5_gram5_left.bind (run row23830Orientation.signs 23 0x50212130215332515321213053203210215321305320531032105021215021303210502121502130321050212150)) = box23830_5_gram6_run0 := by decide +kernel

private theorem box23830_5_gram6_run : box23830_5_gram5_left.bind (run row23830Orientation.signs 23 0x50212130215332515321213053203210215321305320531032105021215021303210502121502130321050212150) = box23830_5_gram6_run0 :=
  box23830_5_gram6_run0_eq

def box23830_5_gram6 : Tree 12 := .close 23 0x50212130215332515321213053203210215321305320531032105021215021303210502121502130321050212150
private theorem box23830_5_gram6_checked : box23830_5_gram6.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box23830_5_gram6_run (by decide +kernel)

private theorem box23830_5_gram7_run : box23830_5_gram5_right.bind (run row23830Orientation.signs 0 0x0) = box23830_5_gram5_right :=
  run_from_zero row23830Orientation.signs 0 box23830_5_gram5_right

private def box23830_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram5_right 0 0 1 11 (89116408366095) false).map Grid.toRows)
private def box23830_5_gram7_left : Option (Grid 12) := box23830_5_gram7_leftRows.map Grid.ofRows
private theorem box23830_5_gram7_left_eq : splitChild? row23830Orientation.signs box23830_5_gram5_right 0 0 1 11 (89116408366095) false = box23830_5_gram7_left := by decide +kernel

private def box23830_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram5_right 0 0 1 11 (89116408366095) true).map Grid.toRows)
private def box23830_5_gram7_right : Option (Grid 12) := box23830_5_gram7_rightRows.map Grid.ofRows
private theorem box23830_5_gram7_right_eq : splitChild? row23830Orientation.signs box23830_5_gram5_right 0 0 1 11 (89116408366095) true = box23830_5_gram7_right := by decide +kernel

private theorem box23830_5_gram8_run : box23830_5_gram7_left.bind (run row23830Orientation.signs 0 0x0) = box23830_5_gram7_left :=
  run_from_zero row23830Orientation.signs 0 box23830_5_gram7_left

private def box23830_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram7_left 0 0 0 5 (184471777903999) false).map Grid.toRows)
private def box23830_5_gram8_left : Option (Grid 12) := box23830_5_gram8_leftRows.map Grid.ofRows
private theorem box23830_5_gram8_left_eq : splitChild? row23830Orientation.signs box23830_5_gram7_left 0 0 0 5 (184471777903999) false = box23830_5_gram8_left := by decide +kernel

private def box23830_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram7_left 0 0 0 5 (184471777903999) true).map Grid.toRows)
private def box23830_5_gram8_right : Option (Grid 12) := box23830_5_gram8_rightRows.map Grid.ofRows
private theorem box23830_5_gram8_right_eq : splitChild? row23830Orientation.signs box23830_5_gram7_left 0 0 0 5 (184471777903999) true = box23830_5_gram8_right := by decide +kernel

private def box23830_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram8_left.bind (run row23830Orientation.signs 4 0x86b9b690b0515310))).map Grid.toRows)
private def box23830_5_gram9_run0 : Option (Grid 12) := box23830_5_gram9_run0Rows.map Grid.ofRows
private theorem box23830_5_gram9_run0_eq : (box23830_5_gram8_left.bind (run row23830Orientation.signs 4 0x86b9b690b0515310)) = box23830_5_gram9_run0 := by decide +kernel

private theorem box23830_5_gram9_run : box23830_5_gram8_left.bind (run row23830Orientation.signs 4 0x86b9b690b0515310) = box23830_5_gram9_run0 :=
  box23830_5_gram9_run0_eq

private def box23830_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram9_run0 0 0 1 11 (77427599344693) false).map Grid.toRows)
private def box23830_5_gram9_left : Option (Grid 12) := box23830_5_gram9_leftRows.map Grid.ofRows
private theorem box23830_5_gram9_left_eq : splitChild? row23830Orientation.signs box23830_5_gram9_run0 0 0 1 11 (77427599344693) false = box23830_5_gram9_left := by decide +kernel

private def box23830_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram9_run0 0 0 1 11 (77427599344693) true).map Grid.toRows)
private def box23830_5_gram9_right : Option (Grid 12) := box23830_5_gram9_rightRows.map Grid.ofRows
private theorem box23830_5_gram9_right_eq : splitChild? row23830Orientation.signs box23830_5_gram9_run0 0 0 1 11 (77427599344693) true = box23830_5_gram9_right := by decide +kernel

private def box23830_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram9_left.bind (run row23830Orientation.signs 10 0x32407385425394b0435140514321425354b1b051))).map Grid.toRows)
private def box23830_5_gram10_run0 : Option (Grid 12) := box23830_5_gram10_run0Rows.map Grid.ofRows
private theorem box23830_5_gram10_run0_eq : (box23830_5_gram9_left.bind (run row23830Orientation.signs 10 0x32407385425394b0435140514321425354b1b051)) = box23830_5_gram10_run0 := by decide +kernel

private theorem box23830_5_gram10_run : box23830_5_gram9_left.bind (run row23830Orientation.signs 10 0x32407385425394b0435140514321425354b1b051) = box23830_5_gram10_run0 :=
  box23830_5_gram10_run0_eq

private def box23830_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram10_run0 0 0 0 5 (173705417565943) false).map Grid.toRows)
private def box23830_5_gram10_left : Option (Grid 12) := box23830_5_gram10_leftRows.map Grid.ofRows
private theorem box23830_5_gram10_left_eq : splitChild? row23830Orientation.signs box23830_5_gram10_run0 0 0 0 5 (173705417565943) false = box23830_5_gram10_left := by decide +kernel

private def box23830_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram10_run0 0 0 0 5 (173705417565943) true).map Grid.toRows)
private def box23830_5_gram10_right : Option (Grid 12) := box23830_5_gram10_rightRows.map Grid.ofRows
private theorem box23830_5_gram10_right_eq : splitChild? row23830Orientation.signs box23830_5_gram10_run0 0 0 0 5 (173705417565943) true = box23830_5_gram10_right := by decide +kernel

private def box23830_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram10_left.bind (run row23830Orientation.signs 30 0x74a67685867576a465b28672753286b176b1b781b25164b061b0b690213074207120321073858253425371537053904375324351b051405121505310))).map Grid.toRows)
private def box23830_5_gram11_run0 : Option (Grid 12) := box23830_5_gram11_run0Rows.map Grid.ofRows
private theorem box23830_5_gram11_run0_eq : (box23830_5_gram10_left.bind (run row23830Orientation.signs 30 0x74a67685867576a465b28672753286b176b1b781b25164b061b0b690213074207120321073858253425371537053904375324351b051405121505310)) = box23830_5_gram11_run0 := by decide +kernel

private theorem box23830_5_gram11_run : box23830_5_gram10_left.bind (run row23830Orientation.signs 30 0x74a67685867576a465b28672753286b176b1b781b25164b061b0b690213074207120321073858253425371537053904375324351b051405121505310) = box23830_5_gram11_run0 :=
  box23830_5_gram11_run0_eq

def box23830_5_gram11 : Tree 12 := .close 30 0x74a67685867576a465b28672753286b176b1b781b25164b061b0b690213074207120321073858253425371537053904375324351b051405121505310
private theorem box23830_5_gram11_checked : box23830_5_gram11.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box23830_5_gram11_run (by decide +kernel)

private def box23830_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram10_right.bind (run row23830Orientation.signs 21 0x74a67685867576a4867276527532743286b165b164b061b0b690738582534253904375324351b0515310))).map Grid.toRows)
private def box23830_5_gram12_run0 : Option (Grid 12) := box23830_5_gram12_run0Rows.map Grid.ofRows
private theorem box23830_5_gram12_run0_eq : (box23830_5_gram10_right.bind (run row23830Orientation.signs 21 0x74a67685867576a4867276527532743286b165b164b061b0b690738582534253904375324351b0515310)) = box23830_5_gram12_run0 := by decide +kernel

private theorem box23830_5_gram12_run : box23830_5_gram10_right.bind (run row23830Orientation.signs 21 0x74a67685867576a4867276527532743286b165b164b061b0b690738582534253904375324351b0515310) = box23830_5_gram12_run0 :=
  box23830_5_gram12_run0_eq

def box23830_5_gram12 : Tree 12 := .close 21 0x74a67685867576a4867276527532743286b165b164b061b0b690738582534253904375324351b0515310
private theorem box23830_5_gram12_checked : box23830_5_gram12.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box23830_5_gram12_run (by decide +kernel)

def box23830_5_gram10 : Tree 12 := .split 10 0x32407385425394b0435140514321425354b1b051 0 5 (173705417565943) box23830_5_gram11 box23830_5_gram12
private theorem box23830_5_gram10_checked : box23830_5_gram10.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram9_left = true :=
  Tree.checkToFrom_split_eq box23830_5_gram10_run box23830_5_gram10_left_eq box23830_5_gram10_right_eq box23830_5_gram11_checked box23830_5_gram12_checked

private def box23830_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram9_right.bind (run row23830Orientation.signs 8 0x94b064b086b973854051b69054b1b051))).map Grid.toRows)
private def box23830_5_gram13_run0 : Option (Grid 12) := box23830_5_gram13_run0Rows.map Grid.ofRows
private theorem box23830_5_gram13_run0_eq : (box23830_5_gram9_right.bind (run row23830Orientation.signs 8 0x94b064b086b973854051b69054b1b051)) = box23830_5_gram13_run0 := by decide +kernel

private theorem box23830_5_gram13_run : box23830_5_gram9_right.bind (run row23830Orientation.signs 8 0x94b064b086b973854051b69054b1b051) = box23830_5_gram13_run0 :=
  box23830_5_gram13_run0_eq

private def box23830_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram13_run0 0 0 0 5 (173705417565943) false).map Grid.toRows)
private def box23830_5_gram13_left : Option (Grid 12) := box23830_5_gram13_leftRows.map Grid.ofRows
private theorem box23830_5_gram13_left_eq : splitChild? row23830Orientation.signs box23830_5_gram13_run0 0 0 0 5 (173705417565943) false = box23830_5_gram13_left := by decide +kernel

private def box23830_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram13_run0 0 0 0 5 (173705417565943) true).map Grid.toRows)
private def box23830_5_gram13_right : Option (Grid 12) := box23830_5_gram13_rightRows.map Grid.ofRows
private theorem box23830_5_gram13_right_eq : splitChild? row23830Orientation.signs box23830_5_gram13_run0 0 0 0 5 (173705417565943) true = box23830_5_gram13_right := by decide +kernel

private def box23830_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram13_left.bind (run row23830Orientation.signs 32 0x64a774a67685867576a465b28672753286b176b1b781b25164b061b0b6902130742071203210738576a47453825371537053b7624351b2514251b051405121505310))).map Grid.toRows)
private def box23830_5_gram14_run0 : Option (Grid 12) := box23830_5_gram14_run0Rows.map Grid.ofRows
private theorem box23830_5_gram14_run0_eq : (box23830_5_gram13_left.bind (run row23830Orientation.signs 32 0x64a774a67685867576a465b28672753286b176b1b781b25164b061b0b6902130742071203210738576a47453825371537053b7624351b2514251b051405121505310)) = box23830_5_gram14_run0 := by decide +kernel

private def box23830_5_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram14_run0.bind (run row23830Orientation.signs 1 0x64a7))).map Grid.toRows)
private def box23830_5_gram14_run32 : Option (Grid 12) := box23830_5_gram14_run32Rows.map Grid.ofRows
private theorem box23830_5_gram14_run32_eq : (box23830_5_gram14_run0.bind (run row23830Orientation.signs 1 0x64a7)) = box23830_5_gram14_run32 := by decide +kernel

private theorem box23830_5_gram14_run : box23830_5_gram13_left.bind (run row23830Orientation.signs 33 0x64a774a67685867576a465b28672753286b176b1b781b25164b061b0b6902130742071203210738576a47453825371537053b7624351b2514251b051405121505310) = box23830_5_gram14_run32 :=
  run_from_eq row23830Orientation.signs 32 1 0x64a774a67685867576a465b28672753286b176b1b781b25164b061b0b6902130742071203210738576a47453825371537053b7624351b2514251b051405121505310 box23830_5_gram14_run0_eq (box23830_5_gram14_run32_eq)

def box23830_5_gram14 : Tree 12 := .close 33 0x64a774a67685867576a465b28672753286b176b1b781b25164b061b0b6902130742071203210738576a47453825371537053b7624351b2514251b051405121505310
private theorem box23830_5_gram14_checked : box23830_5_gram14.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box23830_5_gram14_run (by decide +kernel)

private def box23830_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram13_right.bind (run row23830Orientation.signs 30 0x64a774a67685867576a4867265727652753286b1654164b061b0b69074203210738576a47453825370539043753243514251b0514051325021505310))).map Grid.toRows)
private def box23830_5_gram15_run0 : Option (Grid 12) := box23830_5_gram15_run0Rows.map Grid.ofRows
private theorem box23830_5_gram15_run0_eq : (box23830_5_gram13_right.bind (run row23830Orientation.signs 30 0x64a774a67685867576a4867265727652753286b1654164b061b0b69074203210738576a47453825370539043753243514251b0514051325021505310)) = box23830_5_gram15_run0 := by decide +kernel

private theorem box23830_5_gram15_run : box23830_5_gram13_right.bind (run row23830Orientation.signs 30 0x64a774a67685867576a4867265727652753286b1654164b061b0b69074203210738576a47453825370539043753243514251b0514051325021505310) = box23830_5_gram15_run0 :=
  box23830_5_gram15_run0_eq

def box23830_5_gram15 : Tree 12 := .close 30 0x64a774a67685867576a4867265727652753286b1654164b061b0b69074203210738576a47453825370539043753243514251b0514051325021505310
private theorem box23830_5_gram15_checked : box23830_5_gram15.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box23830_5_gram15_run (by decide +kernel)

def box23830_5_gram13 : Tree 12 := .split 8 0x94b064b086b973854051b69054b1b051 0 5 (173705417565943) box23830_5_gram14 box23830_5_gram15
private theorem box23830_5_gram13_checked : box23830_5_gram13.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram9_right = true :=
  Tree.checkToFrom_split_eq box23830_5_gram13_run box23830_5_gram13_left_eq box23830_5_gram13_right_eq box23830_5_gram14_checked box23830_5_gram15_checked

def box23830_5_gram9 : Tree 12 := .split 4 0x86b9b690b0515310 1 11 (77427599344693) box23830_5_gram10 box23830_5_gram13
private theorem box23830_5_gram9_checked : box23830_5_gram9.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram8_left = true :=
  Tree.checkToFrom_split_eq box23830_5_gram9_run box23830_5_gram9_left_eq box23830_5_gram9_right_eq box23830_5_gram10_checked box23830_5_gram13_checked

private def box23830_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram8_right.bind (run row23830Orientation.signs 2 0x73855310))).map Grid.toRows)
private def box23830_5_gram16_run0 : Option (Grid 12) := box23830_5_gram16_run0Rows.map Grid.ofRows
private theorem box23830_5_gram16_run0_eq : (box23830_5_gram8_right.bind (run row23830Orientation.signs 2 0x73855310)) = box23830_5_gram16_run0 := by decide +kernel

private theorem box23830_5_gram16_run : box23830_5_gram8_right.bind (run row23830Orientation.signs 2 0x73855310) = box23830_5_gram16_run0 :=
  box23830_5_gram16_run0_eq

private def box23830_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram16_run0 0 0 1 11 (77427599344693) false).map Grid.toRows)
private def box23830_5_gram16_left : Option (Grid 12) := box23830_5_gram16_leftRows.map Grid.ofRows
private theorem box23830_5_gram16_left_eq : splitChild? row23830Orientation.signs box23830_5_gram16_run0 0 0 1 11 (77427599344693) false = box23830_5_gram16_left := by decide +kernel

private def box23830_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram16_run0 0 0 1 11 (77427599344693) true).map Grid.toRows)
private def box23830_5_gram16_right : Option (Grid 12) := box23830_5_gram16_rightRows.map Grid.ofRows
private theorem box23830_5_gram16_right_eq : splitChild? row23830Orientation.signs box23830_5_gram16_run0 0 0 1 11 (77427599344693) true = box23830_5_gram16_right := by decide +kernel

private def box23830_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram16_left.bind (run row23830Orientation.signs 15 0x94b06490324042539043703294b0324086b943514051b690425354b1b051))).map Grid.toRows)
private def box23830_5_gram17_run0 : Option (Grid 12) := box23830_5_gram17_run0Rows.map Grid.ofRows
private theorem box23830_5_gram17_run0_eq : (box23830_5_gram16_left.bind (run row23830Orientation.signs 15 0x94b06490324042539043703294b0324086b943514051b690425354b1b051)) = box23830_5_gram17_run0 := by decide +kernel

private theorem box23830_5_gram17_run : box23830_5_gram16_left.bind (run row23830Orientation.signs 15 0x94b06490324042539043703294b0324086b943514051b690425354b1b051) = box23830_5_gram17_run0 :=
  box23830_5_gram17_run0_eq

private def box23830_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram17_run0 0 0 0 5 (195238138242054) false).map Grid.toRows)
private def box23830_5_gram17_left : Option (Grid 12) := box23830_5_gram17_leftRows.map Grid.ofRows
private theorem box23830_5_gram17_left_eq : splitChild? row23830Orientation.signs box23830_5_gram17_run0 0 0 0 5 (195238138242054) false = box23830_5_gram17_left := by decide +kernel

private def box23830_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram17_run0 0 0 0 5 (195238138242054) true).map Grid.toRows)
private def box23830_5_gram17_right : Option (Grid 12) := box23830_5_gram17_rightRows.map Grid.ofRows
private theorem box23830_5_gram17_right_eq : splitChild? row23830Orientation.signs box23830_5_gram17_run0 0 0 0 5 (195238138242054) true = box23830_5_gram17_right := by decide +kernel

private def box23830_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram17_left.bind (run row23830Orientation.signs 26 0x74a67685867576a486727652753286b165b164b061b0b690649032407420738576a4825342537053904374324351b05140515310))).map Grid.toRows)
private def box23830_5_gram18_run0 : Option (Grid 12) := box23830_5_gram18_run0Rows.map Grid.ofRows
private theorem box23830_5_gram18_run0_eq : (box23830_5_gram17_left.bind (run row23830Orientation.signs 26 0x74a67685867576a486727652753286b165b164b061b0b690649032407420738576a4825342537053904374324351b05140515310)) = box23830_5_gram18_run0 := by decide +kernel

private theorem box23830_5_gram18_run : box23830_5_gram17_left.bind (run row23830Orientation.signs 26 0x74a67685867576a486727652753286b165b164b061b0b690649032407420738576a4825342537053904374324351b05140515310) = box23830_5_gram18_run0 :=
  box23830_5_gram18_run0_eq

def box23830_5_gram18 : Tree 12 := .close 26 0x74a67685867576a486727652753286b165b164b061b0b690649032407420738576a4825342537053904374324351b05140515310
private theorem box23830_5_gram18_checked : box23830_5_gram18.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram17_left = true :=
  Tree.checkToFrom_close_eq box23830_5_gram18_run (by decide +kernel)

private def box23830_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram17_right.bind (run row23830Orientation.signs 21 0x64a774a67685867576a486727642743286b165b164b061b0b69076a482534253904374324351b0515310))).map Grid.toRows)
private def box23830_5_gram19_run0 : Option (Grid 12) := box23830_5_gram19_run0Rows.map Grid.ofRows
private theorem box23830_5_gram19_run0_eq : (box23830_5_gram17_right.bind (run row23830Orientation.signs 21 0x64a774a67685867576a486727642743286b165b164b061b0b69076a482534253904374324351b0515310)) = box23830_5_gram19_run0 := by decide +kernel

private theorem box23830_5_gram19_run : box23830_5_gram17_right.bind (run row23830Orientation.signs 21 0x64a774a67685867576a486727642743286b165b164b061b0b69076a482534253904374324351b0515310) = box23830_5_gram19_run0 :=
  box23830_5_gram19_run0_eq

def box23830_5_gram19 : Tree 12 := .close 21 0x64a774a67685867576a486727642743286b165b164b061b0b69076a482534253904374324351b0515310
private theorem box23830_5_gram19_checked : box23830_5_gram19.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram17_right = true :=
  Tree.checkToFrom_close_eq box23830_5_gram19_run (by decide +kernel)

def box23830_5_gram17 : Tree 12 := .split 15 0x94b06490324042539043703294b0324086b943514051b690425354b1b051 0 5 (195238138242054) box23830_5_gram18 box23830_5_gram19
private theorem box23830_5_gram17_checked : box23830_5_gram17.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram16_left = true :=
  Tree.checkToFrom_split_eq box23830_5_gram17_run box23830_5_gram17_left_eq box23830_5_gram17_right_eq box23830_5_gram18_checked box23830_5_gram19_checked

private def box23830_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram16_right.bind (run row23830Orientation.signs 24 0x86b994b064b0b690649032404253904394b032404253904394b03240904394b04253904370324351405194b054b1b051))).map Grid.toRows)
private def box23830_5_gram20_run0 : Option (Grid 12) := box23830_5_gram20_run0Rows.map Grid.ofRows
private theorem box23830_5_gram20_run0_eq : (box23830_5_gram16_right.bind (run row23830Orientation.signs 24 0x86b994b064b0b690649032404253904394b032404253904394b03240904394b04253904370324351405194b054b1b051)) = box23830_5_gram20_run0 := by decide +kernel

private theorem box23830_5_gram20_run : box23830_5_gram16_right.bind (run row23830Orientation.signs 24 0x86b994b064b0b690649032404253904394b032404253904394b03240904394b04253904370324351405194b054b1b051) = box23830_5_gram20_run0 :=
  box23830_5_gram20_run0_eq

private def box23830_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram20_run0 0 0 0 5 (195238138242054) false).map Grid.toRows)
private def box23830_5_gram20_left : Option (Grid 12) := box23830_5_gram20_leftRows.map Grid.ofRows
private theorem box23830_5_gram20_left_eq : splitChild? row23830Orientation.signs box23830_5_gram20_run0 0 0 0 5 (195238138242054) false = box23830_5_gram20_left := by decide +kernel

private def box23830_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram20_run0 0 0 0 5 (195238138242054) true).map Grid.toRows)
private def box23830_5_gram20_right : Option (Grid 12) := box23830_5_gram20_rightRows.map Grid.ofRows
private theorem box23830_5_gram20_right_eq : splitChild? row23830Orientation.signs box23830_5_gram20_run0 0 0 0 5 (195238138242054) true = box23830_5_gram20_right := by decide +kernel

private def box23830_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram20_left.bind (run row23830Orientation.signs 32 0x60a4a0946094a9649043a07294b064b0b69064a774a6a296a276768576a49243904386727652753286b1654194b064b061b0b690649032407420738576a4745382534253705390434351b05140515310))).map Grid.toRows)
private def box23830_5_gram21_run0 : Option (Grid 12) := box23830_5_gram21_run0Rows.map Grid.ofRows
private theorem box23830_5_gram21_run0_eq : (box23830_5_gram20_left.bind (run row23830Orientation.signs 32 0x60a4a0946094a9649043a07294b064b0b69064a774a6a296a276768576a49243904386727652753286b1654194b064b061b0b690649032407420738576a4745382534253705390434351b05140515310)) = box23830_5_gram21_run0 := by decide +kernel

private def box23830_5_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram21_run0.bind (run row23830Orientation.signs 8 0x60a4a0946094a9649043a07294b064b0))).map Grid.toRows)
private def box23830_5_gram21_run32 : Option (Grid 12) := box23830_5_gram21_run32Rows.map Grid.ofRows
private theorem box23830_5_gram21_run32_eq : (box23830_5_gram21_run0.bind (run row23830Orientation.signs 8 0x60a4a0946094a9649043a07294b064b0)) = box23830_5_gram21_run32 := by decide +kernel

private theorem box23830_5_gram21_run : box23830_5_gram20_left.bind (run row23830Orientation.signs 40 0x60a4a0946094a9649043a07294b064b0b69064a774a6a296a276768576a49243904386727652753286b1654194b064b061b0b690649032407420738576a4745382534253705390434351b05140515310) = box23830_5_gram21_run32 :=
  run_from_eq row23830Orientation.signs 32 8 0x60a4a0946094a9649043a07294b064b0b69064a774a6a296a276768576a49243904386727652753286b1654194b064b061b0b690649032407420738576a4745382534253705390434351b05140515310 box23830_5_gram21_run0_eq (box23830_5_gram21_run32_eq)

def box23830_5_gram21 : Tree 12 := .close 40 0x60a4a0946094a9649043a07294b064b0b69064a774a6a296a276768576a49243904386727652753286b1654194b064b061b0b690649032407420738576a4745382534253705390434351b05140515310
private theorem box23830_5_gram21_checked : box23830_5_gram21.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram20_left = true :=
  Tree.checkToFrom_close_eq box23830_5_gram21_run (by decide +kernel)

private def box23830_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram20_right.bind (run row23830Orientation.signs 32 0xa394a374a9647453a3727342649064a774a6a2767685867576a4904386727652743286b1654194b064b061b0b6906490324076a474538253425390434351b05140515310))).map Grid.toRows)
private def box23830_5_gram22_run0 : Option (Grid 12) := box23830_5_gram22_run0Rows.map Grid.ofRows
private theorem box23830_5_gram22_run0_eq : (box23830_5_gram20_right.bind (run row23830Orientation.signs 32 0xa394a374a9647453a3727342649064a774a6a2767685867576a4904386727652743286b1654194b064b061b0b6906490324076a474538253425390434351b05140515310)) = box23830_5_gram22_run0 := by decide +kernel

private def box23830_5_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram22_run0.bind (run row23830Orientation.signs 2 0xa394a374))).map Grid.toRows)
private def box23830_5_gram22_run32 : Option (Grid 12) := box23830_5_gram22_run32Rows.map Grid.ofRows
private theorem box23830_5_gram22_run32_eq : (box23830_5_gram22_run0.bind (run row23830Orientation.signs 2 0xa394a374)) = box23830_5_gram22_run32 := by decide +kernel

private theorem box23830_5_gram22_run : box23830_5_gram20_right.bind (run row23830Orientation.signs 34 0xa394a374a9647453a3727342649064a774a6a2767685867576a4904386727652743286b1654194b064b061b0b6906490324076a474538253425390434351b05140515310) = box23830_5_gram22_run32 :=
  run_from_eq row23830Orientation.signs 32 2 0xa394a374a9647453a3727342649064a774a6a2767685867576a4904386727652743286b1654194b064b061b0b6906490324076a474538253425390434351b05140515310 box23830_5_gram22_run0_eq (box23830_5_gram22_run32_eq)

def box23830_5_gram22 : Tree 12 := .close 34 0xa394a374a9647453a3727342649064a774a6a2767685867576a4904386727652743286b1654194b064b061b0b6906490324076a474538253425390434351b05140515310
private theorem box23830_5_gram22_checked : box23830_5_gram22.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram20_right = true :=
  Tree.checkToFrom_close_eq box23830_5_gram22_run (by decide +kernel)

def box23830_5_gram20 : Tree 12 := .split 24 0x86b994b064b0b690649032404253904394b032404253904394b03240904394b04253904370324351405194b054b1b051 0 5 (195238138242054) box23830_5_gram21 box23830_5_gram22
private theorem box23830_5_gram20_checked : box23830_5_gram20.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram16_right = true :=
  Tree.checkToFrom_split_eq box23830_5_gram20_run box23830_5_gram20_left_eq box23830_5_gram20_right_eq box23830_5_gram21_checked box23830_5_gram22_checked

def box23830_5_gram16 : Tree 12 := .split 2 0x73855310 1 11 (77427599344693) box23830_5_gram17 box23830_5_gram20
private theorem box23830_5_gram16_checked : box23830_5_gram16.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram8_right = true :=
  Tree.checkToFrom_split_eq box23830_5_gram16_run box23830_5_gram16_left_eq box23830_5_gram16_right_eq box23830_5_gram17_checked box23830_5_gram20_checked

def box23830_5_gram8 : Tree 12 := .split 0 0x0 0 5 (184471777903999) box23830_5_gram9 box23830_5_gram16
private theorem box23830_5_gram8_checked : box23830_5_gram8.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram7_left = true :=
  Tree.checkToFrom_split_eq box23830_5_gram8_run box23830_5_gram8_left_eq box23830_5_gram8_right_eq box23830_5_gram9_checked box23830_5_gram16_checked

private theorem box23830_5_gram23_run : box23830_5_gram7_right.bind (run row23830Orientation.signs 0 0x0) = box23830_5_gram7_right :=
  run_from_zero row23830Orientation.signs 0 box23830_5_gram7_right

private def box23830_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram7_right 0 0 0 5 (184471777903999) false).map Grid.toRows)
private def box23830_5_gram23_left : Option (Grid 12) := box23830_5_gram23_leftRows.map Grid.ofRows
private theorem box23830_5_gram23_left_eq : splitChild? row23830Orientation.signs box23830_5_gram7_right 0 0 0 5 (184471777903999) false = box23830_5_gram23_left := by decide +kernel

private def box23830_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram7_right 0 0 0 5 (184471777903999) true).map Grid.toRows)
private def box23830_5_gram23_right : Option (Grid 12) := box23830_5_gram23_rightRows.map Grid.ofRows
private theorem box23830_5_gram23_right_eq : splitChild? row23830Orientation.signs box23830_5_gram7_right 0 0 0 5 (184471777903999) true = box23830_5_gram23_right := by decide +kernel

private def box23830_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram23_left.bind (run row23830Orientation.signs 3 0x703232505310))).map Grid.toRows)
private def box23830_5_gram24_run0 : Option (Grid 12) := box23830_5_gram24_run0Rows.map Grid.ofRows
private theorem box23830_5_gram24_run0_eq : (box23830_5_gram23_left.bind (run row23830Orientation.signs 3 0x703232505310)) = box23830_5_gram24_run0 := by decide +kernel

private theorem box23830_5_gram24_run : box23830_5_gram23_left.bind (run row23830Orientation.signs 3 0x703232505310) = box23830_5_gram24_run0 :=
  box23830_5_gram24_run0_eq

private def box23830_5_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram24_run0 0 0 1 11 (100805217387496) false).map Grid.toRows)
private def box23830_5_gram24_left : Option (Grid 12) := box23830_5_gram24_leftRows.map Grid.ofRows
private theorem box23830_5_gram24_left_eq : splitChild? row23830Orientation.signs box23830_5_gram24_run0 0 0 1 11 (100805217387496) false = box23830_5_gram24_left := by decide +kernel

private def box23830_5_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram24_run0 0 0 1 11 (100805217387496) true).map Grid.toRows)
private def box23830_5_gram24_right : Option (Grid 12) := box23830_5_gram24_rightRows.map Grid.ofRows
private theorem box23830_5_gram24_right_eq : splitChild? row23830Orientation.signs box23830_5_gram24_run0 0 0 1 11 (100805217387496) true = box23830_5_gram24_right := by decide +kernel

private def box23830_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram24_left.bind (run row23830Orientation.signs 13 0x76a464b0742086b94253705343514051b690738554b1b0517120))).map Grid.toRows)
private def box23830_5_gram25_run0 : Option (Grid 12) := box23830_5_gram25_run0Rows.map Grid.ofRows
private theorem box23830_5_gram25_run0_eq : (box23830_5_gram24_left.bind (run row23830Orientation.signs 13 0x76a464b0742086b94253705343514051b690738554b1b0517120)) = box23830_5_gram25_run0 := by decide +kernel

private theorem box23830_5_gram25_run : box23830_5_gram24_left.bind (run row23830Orientation.signs 13 0x76a464b0742086b94253705343514051b690738554b1b0517120) = box23830_5_gram25_run0 :=
  box23830_5_gram25_run0_eq

private def box23830_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram25_run0 0 0 0 5 (173705417565943) false).map Grid.toRows)
private def box23830_5_gram25_left : Option (Grid 12) := box23830_5_gram25_leftRows.map Grid.ofRows
private theorem box23830_5_gram25_left_eq : splitChild? row23830Orientation.signs box23830_5_gram25_run0 0 0 0 5 (173705417565943) false = box23830_5_gram25_left := by decide +kernel

private def box23830_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram25_run0 0 0 0 5 (173705417565943) true).map Grid.toRows)
private def box23830_5_gram25_right : Option (Grid 12) := box23830_5_gram25_rightRows.map Grid.ofRows
private theorem box23830_5_gram25_right_eq : splitChild? row23830Orientation.signs box23830_5_gram25_run0 0 0 0 5 (173705417565943) true = box23830_5_gram25_right := by decide +kernel

private def box23830_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram25_left.bind (run row23830Orientation.signs 32 0x74a67685867576a465b2867265727642753286b18691b25164b091b0b690213074203210738598b38253425361b261727132b3514351b251b0514051325021505310))).map Grid.toRows)
private def box23830_5_gram26_run0 : Option (Grid 12) := box23830_5_gram26_run0Rows.map Grid.ofRows
private theorem box23830_5_gram26_run0_eq : (box23830_5_gram25_left.bind (run row23830Orientation.signs 32 0x74a67685867576a465b2867265727642753286b18691b25164b091b0b690213074203210738598b38253425361b261727132b3514351b251b0514051325021505310)) = box23830_5_gram26_run0 := by decide +kernel

private def box23830_5_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram26_run0.bind (run row23830Orientation.signs 1 0x74a6))).map Grid.toRows)
private def box23830_5_gram26_run32 : Option (Grid 12) := box23830_5_gram26_run32Rows.map Grid.ofRows
private theorem box23830_5_gram26_run32_eq : (box23830_5_gram26_run0.bind (run row23830Orientation.signs 1 0x74a6)) = box23830_5_gram26_run32 := by decide +kernel

private theorem box23830_5_gram26_run : box23830_5_gram25_left.bind (run row23830Orientation.signs 33 0x74a67685867576a465b2867265727642753286b18691b25164b091b0b690213074203210738598b38253425361b261727132b3514351b251b0514051325021505310) = box23830_5_gram26_run32 :=
  run_from_eq row23830Orientation.signs 32 1 0x74a67685867576a465b2867265727642753286b18691b25164b091b0b690213074203210738598b38253425361b261727132b3514351b251b0514051325021505310 box23830_5_gram26_run0_eq (box23830_5_gram26_run32_eq)

def box23830_5_gram26 : Tree 12 := .close 33 0x74a67685867576a465b2867265727642753286b18691b25164b091b0b690213074203210738598b38253425361b261727132b3514351b251b0514051325021505310
private theorem box23830_5_gram26_checked : box23830_5_gram26.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram25_left = true :=
  Tree.checkToFrom_close_eq box23830_5_gram26_run (by decide +kernel)

private def box23830_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram25_right.bind (run row23830Orientation.signs 31 0xa974a964976497439762742064a742a774a6a276738576a4765297327532654194b064b061b09240742032107385425375324351b0514051325021505310))).map Grid.toRows)
private def box23830_5_gram27_run0 : Option (Grid 12) := box23830_5_gram27_run0Rows.map Grid.ofRows
private theorem box23830_5_gram27_run0_eq : (box23830_5_gram25_right.bind (run row23830Orientation.signs 31 0xa974a964976497439762742064a742a774a6a276738576a4765297327532654194b064b061b09240742032107385425375324351b0514051325021505310)) = box23830_5_gram27_run0 := by decide +kernel

private theorem box23830_5_gram27_run : box23830_5_gram25_right.bind (run row23830Orientation.signs 31 0xa974a964976497439762742064a742a774a6a276738576a4765297327532654194b064b061b09240742032107385425375324351b0514051325021505310) = box23830_5_gram27_run0 :=
  box23830_5_gram27_run0_eq

def box23830_5_gram27 : Tree 12 := .close 31 0xa974a964976497439762742064a742a774a6a276738576a4765297327532654194b064b061b09240742032107385425375324351b0514051325021505310
private theorem box23830_5_gram27_checked : box23830_5_gram27.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram25_right = true :=
  Tree.checkToFrom_close_eq box23830_5_gram27_run (by decide +kernel)

def box23830_5_gram25 : Tree 12 := .split 13 0x76a464b0742086b94253705343514051b690738554b1b0517120 0 5 (173705417565943) box23830_5_gram26 box23830_5_gram27
private theorem box23830_5_gram25_checked : box23830_5_gram25.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram24_left = true :=
  Tree.checkToFrom_split_eq box23830_5_gram25_run box23830_5_gram25_left_eq box23830_5_gram25_right_eq box23830_5_gram26_checked box23830_5_gram27_checked

private def box23830_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram24_right.bind (run row23830Orientation.signs 16 0x94a6a940a072a27676a494b064b074204253705343514051b690738554b1b051))).map Grid.toRows)
private def box23830_5_gram28_run0 : Option (Grid 12) := box23830_5_gram28_run0Rows.map Grid.ofRows
private theorem box23830_5_gram28_run0_eq : (box23830_5_gram24_right.bind (run row23830Orientation.signs 16 0x94a6a940a072a27676a494b064b074204253705343514051b690738554b1b051)) = box23830_5_gram28_run0 := by decide +kernel

private theorem box23830_5_gram28_run : box23830_5_gram24_right.bind (run row23830Orientation.signs 16 0x94a6a940a072a27676a494b064b074204253705343514051b690738554b1b051) = box23830_5_gram28_run0 :=
  box23830_5_gram28_run0_eq

def box23830_5_gram28 : Tree 12 := .close 16 0x94a6a940a072a27676a494b064b074204253705343514051b690738554b1b051
private theorem box23830_5_gram28_checked : box23830_5_gram28.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram24_right = true :=
  Tree.checkToFrom_close_eq box23830_5_gram28_run (by decide +kernel)

def box23830_5_gram24 : Tree 12 := .split 3 0x703232505310 1 11 (100805217387496) box23830_5_gram25 box23830_5_gram28
private theorem box23830_5_gram24_checked : box23830_5_gram24.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram23_left = true :=
  Tree.checkToFrom_split_eq box23830_5_gram24_run box23830_5_gram24_left_eq box23830_5_gram24_right_eq box23830_5_gram25_checked box23830_5_gram28_checked

private def box23830_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram23_right.bind (run row23830Orientation.signs 2 0x73855310))).map Grid.toRows)
private def box23830_5_gram29_run0 : Option (Grid 12) := box23830_5_gram29_run0Rows.map Grid.ofRows
private theorem box23830_5_gram29_run0_eq : (box23830_5_gram23_right.bind (run row23830Orientation.signs 2 0x73855310)) = box23830_5_gram29_run0 := by decide +kernel

private theorem box23830_5_gram29_run : box23830_5_gram23_right.bind (run row23830Orientation.signs 2 0x73855310) = box23830_5_gram29_run0 :=
  box23830_5_gram29_run0_eq

private def box23830_5_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram29_run0 0 0 1 11 (100805217387496) false).map Grid.toRows)
private def box23830_5_gram29_left : Option (Grid 12) := box23830_5_gram29_leftRows.map Grid.ofRows
private theorem box23830_5_gram29_left_eq : splitChild? row23830Orientation.signs box23830_5_gram29_run0 0 0 1 11 (100805217387496) false = box23830_5_gram29_left := by decide +kernel

private def box23830_5_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram29_run0 0 0 1 11 (100805217387496) true).map Grid.toRows)
private def box23830_5_gram29_right : Option (Grid 12) := box23830_5_gram29_rightRows.map Grid.ofRows
private theorem box23830_5_gram29_right_eq : splitChild? row23830Orientation.signs box23830_5_gram29_run0 0 0 1 11 (100805217387496) true = box23830_5_gram29_right := by decide +kernel

private def box23830_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram29_left.bind (run row23830Orientation.signs 10 0x703294b032404253904394b04351405154b1b051))).map Grid.toRows)
private def box23830_5_gram30_run0 : Option (Grid 12) := box23830_5_gram30_run0Rows.map Grid.ofRows
private theorem box23830_5_gram30_run0_eq : (box23830_5_gram29_left.bind (run row23830Orientation.signs 10 0x703294b032404253904394b04351405154b1b051)) = box23830_5_gram30_run0 := by decide +kernel

private theorem box23830_5_gram30_run : box23830_5_gram29_left.bind (run row23830Orientation.signs 10 0x703294b032404253904394b04351405154b1b051) = box23830_5_gram30_run0 :=
  box23830_5_gram30_run0_eq

private def box23830_5_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram30_run0 0 0 0 5 (195238138242054) false).map Grid.toRows)
private def box23830_5_gram30_left : Option (Grid 12) := box23830_5_gram30_leftRows.map Grid.ofRows
private theorem box23830_5_gram30_left_eq : splitChild? row23830Orientation.signs box23830_5_gram30_run0 0 0 0 5 (195238138242054) false = box23830_5_gram30_left := by decide +kernel

private def box23830_5_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram30_run0 0 0 0 5 (195238138242054) true).map Grid.toRows)
private def box23830_5_gram30_right : Option (Grid 12) := box23830_5_gram30_rightRows.map Grid.ofRows
private theorem box23830_5_gram30_right_eq : splitChild? row23830Orientation.signs box23830_5_gram30_run0 0 0 0 5 (195238138242054) true = box23830_5_gram30_right := by decide +kernel

private def box23830_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram30_left.bind (run row23830Orientation.signs 22 0x60a4a094a964a07264a774a6a27676a47652654164b061b0b690649074204253705390434351b05140515310))).map Grid.toRows)
private def box23830_5_gram31_run0 : Option (Grid 12) := box23830_5_gram31_run0Rows.map Grid.ofRows
private theorem box23830_5_gram31_run0_eq : (box23830_5_gram30_left.bind (run row23830Orientation.signs 22 0x60a4a094a964a07264a774a6a27676a47652654164b061b0b690649074204253705390434351b05140515310)) = box23830_5_gram31_run0 := by decide +kernel

private theorem box23830_5_gram31_run : box23830_5_gram30_left.bind (run row23830Orientation.signs 22 0x60a4a094a964a07264a774a6a27676a47652654164b061b0b690649074204253705390434351b05140515310) = box23830_5_gram31_run0 :=
  box23830_5_gram31_run0_eq

def box23830_5_gram31 : Tree 12 := .close 22 0x60a4a094a964a07264a774a6a27676a47652654164b061b0b690649074204253705390434351b05140515310
private theorem box23830_5_gram31_checked : box23830_5_gram31.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram30_left = true :=
  Tree.checkToFrom_close_eq box23830_5_gram31_run (by decide +kernel)

private def box23830_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram30_right.bind (run row23830Orientation.signs 32 0x60a4a0946094a9649043a072704294b064b0b69064a774a6a296a27676a474537053924390437652654194b064b061b0b690649032407385425390434351b05140515310))).map Grid.toRows)
private def box23830_5_gram32_run0 : Option (Grid 12) := box23830_5_gram32_run0Rows.map Grid.ofRows
private theorem box23830_5_gram32_run0_eq : (box23830_5_gram30_right.bind (run row23830Orientation.signs 32 0x60a4a0946094a9649043a072704294b064b0b69064a774a6a296a27676a474537053924390437652654194b064b061b0b690649032407385425390434351b05140515310)) = box23830_5_gram32_run0 := by decide +kernel

private def box23830_5_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram32_run0.bind (run row23830Orientation.signs 2 0x60a4a094))).map Grid.toRows)
private def box23830_5_gram32_run32 : Option (Grid 12) := box23830_5_gram32_run32Rows.map Grid.ofRows
private theorem box23830_5_gram32_run32_eq : (box23830_5_gram32_run0.bind (run row23830Orientation.signs 2 0x60a4a094)) = box23830_5_gram32_run32 := by decide +kernel

private theorem box23830_5_gram32_run : box23830_5_gram30_right.bind (run row23830Orientation.signs 34 0x60a4a0946094a9649043a072704294b064b0b69064a774a6a296a27676a474537053924390437652654194b064b061b0b690649032407385425390434351b05140515310) = box23830_5_gram32_run32 :=
  run_from_eq row23830Orientation.signs 32 2 0x60a4a0946094a9649043a072704294b064b0b69064a774a6a296a27676a474537053924390437652654194b064b061b0b690649032407385425390434351b05140515310 box23830_5_gram32_run0_eq (box23830_5_gram32_run32_eq)

def box23830_5_gram32 : Tree 12 := .close 34 0x60a4a0946094a9649043a072704294b064b0b69064a774a6a296a27676a474537053924390437652654194b064b061b0b690649032407385425390434351b05140515310
private theorem box23830_5_gram32_checked : box23830_5_gram32.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram30_right = true :=
  Tree.checkToFrom_close_eq box23830_5_gram32_run (by decide +kernel)

def box23830_5_gram30 : Tree 12 := .split 10 0x703294b032404253904394b04351405154b1b051 0 5 (195238138242054) box23830_5_gram31 box23830_5_gram32
private theorem box23830_5_gram30_checked : box23830_5_gram30.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram29_left = true :=
  Tree.checkToFrom_split_eq box23830_5_gram30_run box23830_5_gram30_left_eq box23830_5_gram30_right_eq box23830_5_gram31_checked box23830_5_gram32_checked

private def box23830_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram29_right.bind (run row23830Orientation.signs 8 0x703294b0324043514051425354b1b051))).map Grid.toRows)
private def box23830_5_gram33_run0 : Option (Grid 12) := box23830_5_gram33_run0Rows.map Grid.ofRows
private theorem box23830_5_gram33_run0_eq : (box23830_5_gram29_right.bind (run row23830Orientation.signs 8 0x703294b0324043514051425354b1b051)) = box23830_5_gram33_run0 := by decide +kernel

private theorem box23830_5_gram33_run : box23830_5_gram29_right.bind (run row23830Orientation.signs 8 0x703294b0324043514051425354b1b051) = box23830_5_gram33_run0 :=
  box23830_5_gram33_run0_eq

private def box23830_5_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram33_run0 0 0 0 5 (195238138242054) false).map Grid.toRows)
private def box23830_5_gram33_left : Option (Grid 12) := box23830_5_gram33_leftRows.map Grid.ofRows
private theorem box23830_5_gram33_left_eq : splitChild? row23830Orientation.signs box23830_5_gram33_run0 0 0 0 5 (195238138242054) false = box23830_5_gram33_left := by decide +kernel

private def box23830_5_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram33_run0 0 0 0 5 (195238138242054) true).map Grid.toRows)
private def box23830_5_gram33_right : Option (Grid 12) := box23830_5_gram33_rightRows.map Grid.ofRows
private theorem box23830_5_gram33_right_eq : splitChild? row23830Orientation.signs box23830_5_gram33_run0 0 0 0 5 (195238138242054) true = box23830_5_gram33_right := by decide +kernel

private def box23830_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram33_left.bind (run row23830Orientation.signs 32 0xa094a964a07264b0b69064a774a6a27676a4904376527532654194b064b061b0b690742064a774a6738576a44253904376527532654194b064b061b0b690742032107385425370534351b0514051325021505310))).map Grid.toRows)
private def box23830_5_gram34_run0 : Option (Grid 12) := box23830_5_gram34_run0Rows.map Grid.ofRows
private theorem box23830_5_gram34_run0_eq : (box23830_5_gram33_left.bind (run row23830Orientation.signs 32 0xa094a964a07264b0b69064a774a6a27676a4904376527532654194b064b061b0b690742064a774a6738576a44253904376527532654194b064b061b0b690742032107385425370534351b0514051325021505310)) = box23830_5_gram34_run0 := by decide +kernel

private def box23830_5_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram34_run0.bind (run row23830Orientation.signs 10 0xa094a964a07264b0b69064a774a6a27676a49043))).map Grid.toRows)
private def box23830_5_gram34_run32 : Option (Grid 12) := box23830_5_gram34_run32Rows.map Grid.ofRows
private theorem box23830_5_gram34_run32_eq : (box23830_5_gram34_run0.bind (run row23830Orientation.signs 10 0xa094a964a07264b0b69064a774a6a27676a49043)) = box23830_5_gram34_run32 := by decide +kernel

private theorem box23830_5_gram34_run : box23830_5_gram33_left.bind (run row23830Orientation.signs 42 0xa094a964a07264b0b69064a774a6a27676a4904376527532654194b064b061b0b690742064a774a6738576a44253904376527532654194b064b061b0b690742032107385425370534351b0514051325021505310) = box23830_5_gram34_run32 :=
  run_from_eq row23830Orientation.signs 32 10 0xa094a964a07264b0b69064a774a6a27676a4904376527532654194b064b061b0b690742064a774a6738576a44253904376527532654194b064b061b0b690742032107385425370534351b0514051325021505310 box23830_5_gram34_run0_eq (box23830_5_gram34_run32_eq)

def box23830_5_gram34 : Tree 12 := .close 42 0xa094a964a07264b0b69064a774a6a27676a4904376527532654194b064b061b0b690742064a774a6738576a44253904376527532654194b064b061b0b690742032107385425370534351b0514051325021505310
private theorem box23830_5_gram34_checked : box23830_5_gram34.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram33_left = true :=
  Tree.checkToFrom_close_eq box23830_5_gram34_run (by decide +kernel)

private def box23830_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram33_right.bind (run row23830Orientation.signs 27 0x60a4a094a964a07294b064b0b69064a774a6a27676a47453705390437652654194b064b061b0b6906490738590434351b05140515310))).map Grid.toRows)
private def box23830_5_gram35_run0 : Option (Grid 12) := box23830_5_gram35_run0Rows.map Grid.ofRows
private theorem box23830_5_gram35_run0_eq : (box23830_5_gram33_right.bind (run row23830Orientation.signs 27 0x60a4a094a964a07294b064b0b69064a774a6a27676a47453705390437652654194b064b061b0b6906490738590434351b05140515310)) = box23830_5_gram35_run0 := by decide +kernel

private theorem box23830_5_gram35_run : box23830_5_gram33_right.bind (run row23830Orientation.signs 27 0x60a4a094a964a07294b064b0b69064a774a6a27676a47453705390437652654194b064b061b0b6906490738590434351b05140515310) = box23830_5_gram35_run0 :=
  box23830_5_gram35_run0_eq

def box23830_5_gram35 : Tree 12 := .close 27 0x60a4a094a964a07294b064b0b69064a774a6a27676a47453705390437652654194b064b061b0b6906490738590434351b05140515310
private theorem box23830_5_gram35_checked : box23830_5_gram35.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram33_right = true :=
  Tree.checkToFrom_close_eq box23830_5_gram35_run (by decide +kernel)

def box23830_5_gram33 : Tree 12 := .split 8 0x703294b0324043514051425354b1b051 0 5 (195238138242054) box23830_5_gram34 box23830_5_gram35
private theorem box23830_5_gram33_checked : box23830_5_gram33.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram29_right = true :=
  Tree.checkToFrom_split_eq box23830_5_gram33_run box23830_5_gram33_left_eq box23830_5_gram33_right_eq box23830_5_gram34_checked box23830_5_gram35_checked

def box23830_5_gram29 : Tree 12 := .split 2 0x73855310 1 11 (100805217387496) box23830_5_gram30 box23830_5_gram33
private theorem box23830_5_gram29_checked : box23830_5_gram29.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram23_right = true :=
  Tree.checkToFrom_split_eq box23830_5_gram29_run box23830_5_gram29_left_eq box23830_5_gram29_right_eq box23830_5_gram30_checked box23830_5_gram33_checked

def box23830_5_gram23 : Tree 12 := .split 0 0x0 0 5 (184471777903999) box23830_5_gram24 box23830_5_gram29
private theorem box23830_5_gram23_checked : box23830_5_gram23.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram7_right = true :=
  Tree.checkToFrom_split_eq box23830_5_gram23_run box23830_5_gram23_left_eq box23830_5_gram23_right_eq box23830_5_gram24_checked box23830_5_gram29_checked

def box23830_5_gram7 : Tree 12 := .split 0 0x0 1 11 (89116408366095) box23830_5_gram8 box23830_5_gram23
private theorem box23830_5_gram7_checked : box23830_5_gram7.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box23830_5_gram7_run box23830_5_gram7_left_eq box23830_5_gram7_right_eq box23830_5_gram8_checked box23830_5_gram23_checked

def box23830_5_gram5 : Tree 12 := .split 0 0x0 0 5 (162939057227888) box23830_5_gram6 box23830_5_gram7
private theorem box23830_5_gram5_checked : box23830_5_gram5.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box23830_5_gram5_run box23830_5_gram5_left_eq box23830_5_gram5_right_eq box23830_5_gram6_checked box23830_5_gram7_checked

def box23830_5_gram1 : Tree 12 := .split 11 0x42515021213032102153213032102153213032102153 1 11 (65738790323292) box23830_5_gram2 box23830_5_gram5
theorem box23830_5_gram1_checked : box23830_5_gram1.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box23830_5_gram1_run box23830_5_gram1_left_eq box23830_5_gram1_right_eq box23830_5_gram2_checked box23830_5_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
