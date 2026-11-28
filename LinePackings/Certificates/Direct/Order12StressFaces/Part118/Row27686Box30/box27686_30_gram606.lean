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
private def box27686_30_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram605_left.bind (run row27686Orientation.signs 6 0x98314031a073914343717341))).map Grid.toRows)
private def box27686_30_gram606_run0 : Option (Grid 12) := box27686_30_gram606_run0Rows.map Grid.ofRows
private theorem box27686_30_gram606_run0_eq : (box27686_30_gram605_left.bind (run row27686Orientation.signs 6 0x98314031a073914343717341)) = box27686_30_gram606_run0 := by decide +kernel

private theorem box27686_30_gram606_run : box27686_30_gram605_left.bind (run row27686Orientation.signs 6 0x98314031a073914343717341) = box27686_30_gram606_run0 :=
  box27686_30_gram606_run0_eq

private def box27686_30_gram606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram606_run0 0 0 1 10 (129496903496070) false).map Grid.toRows)
private def box27686_30_gram606_left : Option (Grid 12) := box27686_30_gram606_leftRows.map Grid.ofRows
private theorem box27686_30_gram606_left_eq : splitChild? row27686Orientation.signs box27686_30_gram606_run0 0 0 1 10 (129496903496070) false = box27686_30_gram606_left := by decide +kernel

private def box27686_30_gram606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram606_run0 0 0 1 10 (129496903496070) true).map Grid.toRows)
private def box27686_30_gram606_right : Option (Grid 12) := box27686_30_gram606_rightRows.map Grid.ofRows
private theorem box27686_30_gram606_right_eq : splitChild? row27686Orientation.signs box27686_30_gram606_run0 0 0 1 10 (129496903496070) true = box27686_30_gram606_right := by decide +kernel

private def box27686_30_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram606_left.bind (run row27686Orientation.signs 12 0xa940a98398408091847180a38493a341a04187a3a471a341))).map Grid.toRows)
private def box27686_30_gram607_run0 : Option (Grid 12) := box27686_30_gram607_run0Rows.map Grid.ofRows
private theorem box27686_30_gram607_run0_eq : (box27686_30_gram606_left.bind (run row27686Orientation.signs 12 0xa940a98398408091847180a38493a341a04187a3a471a341)) = box27686_30_gram607_run0 := by decide +kernel

private theorem box27686_30_gram607_run : box27686_30_gram606_left.bind (run row27686Orientation.signs 12 0xa940a98398408091847180a38493a341a04187a3a471a341) = box27686_30_gram607_run0 :=
  box27686_30_gram607_run0_eq

private def box27686_30_gram607_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram607_run0 0 0 3 7 (-34762663430956) false).map Grid.toRows)
private def box27686_30_gram607_left : Option (Grid 12) := box27686_30_gram607_leftRows.map Grid.ofRows
private theorem box27686_30_gram607_left_eq : splitChild? row27686Orientation.signs box27686_30_gram607_run0 0 0 3 7 (-34762663430956) false = box27686_30_gram607_left := by decide +kernel

private def box27686_30_gram607_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram607_run0 0 0 3 7 (-34762663430956) true).map Grid.toRows)
private def box27686_30_gram607_right : Option (Grid 12) := box27686_30_gram607_rightRows.map Grid.ofRows
private theorem box27686_30_gram607_right_eq : splitChild? row27686Orientation.signs box27686_30_gram607_run0 0 0 3 7 (-34762663430956) true = box27686_30_gram607_right := by decide +kernel

private def box27686_30_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram607_left.bind (run row27686Orientation.signs 3 0x417371434371))).map Grid.toRows)
private def box27686_30_gram608_run0 : Option (Grid 12) := box27686_30_gram608_run0Rows.map Grid.ofRows
private theorem box27686_30_gram608_run0_eq : (box27686_30_gram607_left.bind (run row27686Orientation.signs 3 0x417371434371)) = box27686_30_gram608_run0 := by decide +kernel

private theorem box27686_30_gram608_run : box27686_30_gram607_left.bind (run row27686Orientation.signs 3 0x417371434371) = box27686_30_gram608_run0 :=
  box27686_30_gram608_run0_eq

def box27686_30_gram608 : Tree 12 := .close 3 0x417371434371
private theorem box27686_30_gram608_checked : box27686_30_gram608.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram607_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram608_run (by decide +kernel)

private def box27686_30_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram607_right.bind (run row27686Orientation.signs 5 0xb7838793974097a37031))).map Grid.toRows)
private def box27686_30_gram609_run0 : Option (Grid 12) := box27686_30_gram609_run0Rows.map Grid.ofRows
private theorem box27686_30_gram609_run0_eq : (box27686_30_gram607_right.bind (run row27686Orientation.signs 5 0xb7838793974097a37031)) = box27686_30_gram609_run0 := by decide +kernel

private theorem box27686_30_gram609_run : box27686_30_gram607_right.bind (run row27686Orientation.signs 5 0xb7838793974097a37031) = box27686_30_gram609_run0 :=
  box27686_30_gram609_run0_eq

private def box27686_30_gram609_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram609_run0 0 0 1 7 (-110665985879622) false).map Grid.toRows)
private def box27686_30_gram609_left : Option (Grid 12) := box27686_30_gram609_leftRows.map Grid.ofRows
private theorem box27686_30_gram609_left_eq : splitChild? row27686Orientation.signs box27686_30_gram609_run0 0 0 1 7 (-110665985879622) false = box27686_30_gram609_left := by decide +kernel

private def box27686_30_gram609_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram609_run0 0 0 1 7 (-110665985879622) true).map Grid.toRows)
private def box27686_30_gram609_right : Option (Grid 12) := box27686_30_gram609_rightRows.map Grid.ofRows
private theorem box27686_30_gram609_right_eq : splitChild? row27686Orientation.signs box27686_30_gram609_run0 0 0 1 7 (-110665985879622) true = box27686_30_gram609_right := by decide +kernel

private def box27686_30_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram609_left.bind (run row27686Orientation.signs 12 0x40a8a09490a380a38493a9839873a341a04187a3a471a371))).map Grid.toRows)
private def box27686_30_gram610_run0 : Option (Grid 12) := box27686_30_gram610_run0Rows.map Grid.ofRows
private theorem box27686_30_gram610_run0_eq : (box27686_30_gram609_left.bind (run row27686Orientation.signs 12 0x40a8a09490a380a38493a9839873a341a04187a3a471a371)) = box27686_30_gram610_run0 := by decide +kernel

private theorem box27686_30_gram610_run : box27686_30_gram609_left.bind (run row27686Orientation.signs 12 0x40a8a09490a380a38493a9839873a341a04187a3a471a371) = box27686_30_gram610_run0 :=
  box27686_30_gram610_run0_eq

def box27686_30_gram610 : Tree 12 := .close 12 0x40a8a09490a380a38493a9839873a341a04187a3a471a371
private theorem box27686_30_gram610_checked : box27686_30_gram610.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram609_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram610_run (by decide +kernel)

private def box27686_30_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram609_right.bind (run row27686Orientation.signs 30 0x845185b995b8b5989873b573957385738571b3a9b398b79497a387a387938493a983987354715371a341a940974087a390a3a07375a1a471a3717031))).map Grid.toRows)
private def box27686_30_gram611_run0 : Option (Grid 12) := box27686_30_gram611_run0Rows.map Grid.ofRows
private theorem box27686_30_gram611_run0_eq : (box27686_30_gram609_right.bind (run row27686Orientation.signs 30 0x845185b995b8b5989873b573957385738571b3a9b398b79497a387a387938493a983987354715371a341a940974087a390a3a07375a1a471a3717031)) = box27686_30_gram611_run0 := by decide +kernel

private theorem box27686_30_gram611_run : box27686_30_gram609_right.bind (run row27686Orientation.signs 30 0x845185b995b8b5989873b573957385738571b3a9b398b79497a387a387938493a983987354715371a341a940974087a390a3a07375a1a471a3717031) = box27686_30_gram611_run0 :=
  box27686_30_gram611_run0_eq

def box27686_30_gram611 : Tree 12 := .close 30 0x845185b995b8b5989873b573957385738571b3a9b398b79497a387a387938493a983987354715371a341a940974087a390a3a07375a1a471a3717031
private theorem box27686_30_gram611_checked : box27686_30_gram611.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram609_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram611_run (by decide +kernel)

def box27686_30_gram609 : Tree 12 := .split 5 0xb7838793974097a37031 1 7 (-110665985879622) box27686_30_gram610 box27686_30_gram611
private theorem box27686_30_gram609_checked : box27686_30_gram609.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram607_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram609_run box27686_30_gram609_left_eq box27686_30_gram609_right_eq box27686_30_gram610_checked box27686_30_gram611_checked

def box27686_30_gram607 : Tree 12 := .split 12 0xa940a98398408091847180a38493a341a04187a3a471a341 3 7 (-34762663430956) box27686_30_gram608 box27686_30_gram609
private theorem box27686_30_gram607_checked : box27686_30_gram607.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram606_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram607_run box27686_30_gram607_left_eq box27686_30_gram607_right_eq box27686_30_gram608_checked box27686_30_gram609_checked

private def box27686_30_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram606_right.bind (run row27686Orientation.signs 9 0x98408091847187a380a38493a341a041a471))).map Grid.toRows)
private def box27686_30_gram612_run0 : Option (Grid 12) := box27686_30_gram612_run0Rows.map Grid.ofRows
private theorem box27686_30_gram612_run0_eq : (box27686_30_gram606_right.bind (run row27686Orientation.signs 9 0x98408091847187a380a38493a341a041a471)) = box27686_30_gram612_run0 := by decide +kernel

private theorem box27686_30_gram612_run : box27686_30_gram606_right.bind (run row27686Orientation.signs 9 0x98408091847187a380a38493a341a041a471) = box27686_30_gram612_run0 :=
  box27686_30_gram612_run0_eq

private def box27686_30_gram612_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram612_run0 0 0 3 7 (-34762663430956) false).map Grid.toRows)
private def box27686_30_gram612_left : Option (Grid 12) := box27686_30_gram612_leftRows.map Grid.ofRows
private theorem box27686_30_gram612_left_eq : splitChild? row27686Orientation.signs box27686_30_gram612_run0 0 0 3 7 (-34762663430956) false = box27686_30_gram612_left := by decide +kernel

private def box27686_30_gram612_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram612_run0 0 0 3 7 (-34762663430956) true).map Grid.toRows)
private def box27686_30_gram612_right : Option (Grid 12) := box27686_30_gram612_rightRows.map Grid.ofRows
private theorem box27686_30_gram612_right_eq : splitChild? row27686Orientation.signs box27686_30_gram612_run0 0 0 3 7 (-34762663430956) true = box27686_30_gram612_right := by decide +kernel

private def box27686_30_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram612_left.bind (run row27686Orientation.signs 3 0x417371434371))).map Grid.toRows)
private def box27686_30_gram613_run0 : Option (Grid 12) := box27686_30_gram613_run0Rows.map Grid.ofRows
private theorem box27686_30_gram613_run0_eq : (box27686_30_gram612_left.bind (run row27686Orientation.signs 3 0x417371434371)) = box27686_30_gram613_run0 := by decide +kernel

private theorem box27686_30_gram613_run : box27686_30_gram612_left.bind (run row27686Orientation.signs 3 0x417371434371) = box27686_30_gram613_run0 :=
  box27686_30_gram613_run0_eq

def box27686_30_gram613 : Tree 12 := .close 3 0x417371434371
private theorem box27686_30_gram613_checked : box27686_30_gram613.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram612_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram613_run (by decide +kernel)

private def box27686_30_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram612_right.bind (run row27686Orientation.signs 5 0x98408471a94087a3a983))).map Grid.toRows)
private def box27686_30_gram614_run0 : Option (Grid 12) := box27686_30_gram614_run0Rows.map Grid.ofRows
private theorem box27686_30_gram614_run0_eq : (box27686_30_gram612_right.bind (run row27686Orientation.signs 5 0x98408471a94087a3a983)) = box27686_30_gram614_run0 := by decide +kernel

private theorem box27686_30_gram614_run : box27686_30_gram612_right.bind (run row27686Orientation.signs 5 0x98408471a94087a3a983) = box27686_30_gram614_run0 :=
  box27686_30_gram614_run0_eq

private def box27686_30_gram614_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram614_run0 0 0 1 7 (-110665985879622) false).map Grid.toRows)
private def box27686_30_gram614_left : Option (Grid 12) := box27686_30_gram614_leftRows.map Grid.ofRows
private theorem box27686_30_gram614_left_eq : splitChild? row27686Orientation.signs box27686_30_gram614_run0 0 0 1 7 (-110665985879622) false = box27686_30_gram614_left := by decide +kernel

private def box27686_30_gram614_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram614_run0 0 0 1 7 (-110665985879622) true).map Grid.toRows)
private def box27686_30_gram614_right : Option (Grid 12) := box27686_30_gram614_rightRows.map Grid.ofRows
private theorem box27686_30_gram614_right_eq : splitChild? row27686Orientation.signs box27686_30_gram614_run0 0 0 1 7 (-110665985879622) true = box27686_30_gram614_right := by decide +kernel

private def box27686_30_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram614_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b732b7a8b375b265b783b573ba81b3a9b198b193b7839873a94097409140b398b79497a387a390a38793a9839873527353718741a341a04140313270974097a387a390a38493a98375a1a471a37143717031))).map Grid.toRows)
private def box27686_30_gram615_run0 : Option (Grid 12) := box27686_30_gram615_run0Rows.map Grid.ofRows
private theorem box27686_30_gram615_run0_eq : (box27686_30_gram614_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b732b7a8b375b265b783b573ba81b3a9b198b193b7839873a94097409140b398b79497a387a390a38793a9839873527353718741a341a04140313270974097a387a390a38493a98375a1a471a37143717031)) = box27686_30_gram615_run0 := by decide +kernel

private def box27686_30_gram615_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram615_run0.bind (run row27686Orientation.signs 13 0xb265b573b273b753b732b7a8b375b265b783b573ba81b3a9b198))).map Grid.toRows)
private def box27686_30_gram615_run32 : Option (Grid 12) := box27686_30_gram615_run32Rows.map Grid.ofRows
private theorem box27686_30_gram615_run32_eq : (box27686_30_gram615_run0.bind (run row27686Orientation.signs 13 0xb265b573b273b753b732b7a8b375b265b783b573ba81b3a9b198)) = box27686_30_gram615_run32 := by decide +kernel

private theorem box27686_30_gram615_run : box27686_30_gram614_left.bind (run row27686Orientation.signs 45 0xb265b573b273b753b732b7a8b375b265b783b573ba81b3a9b198b193b7839873a94097409140b398b79497a387a390a38793a9839873527353718741a341a04140313270974097a387a390a38493a98375a1a471a37143717031) = box27686_30_gram615_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0xb265b573b273b753b732b7a8b375b265b783b573ba81b3a9b198b193b7839873a94097409140b398b79497a387a390a38793a9839873527353718741a341a04140313270974097a387a390a38493a98375a1a471a37143717031 box27686_30_gram615_run0_eq (box27686_30_gram615_run32_eq)

def box27686_30_gram615 : Tree 12 := .close 45 0xb265b573b273b753b732b7a8b375b265b783b573ba81b3a9b198b193b7839873a94097409140b398b79497a387a390a38793a9839873527353718741a341a04140313270974097a387a390a38493a98375a1a471a37143717031
private theorem box27686_30_gram615_checked : box27686_30_gram615.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram614_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram615_run (by decide +kernel)

private def box27686_30_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram614_right.bind (run row27686Orientation.signs 32 0x43b9b375b793b375b793b375b793b792b375b26592a3b573b79292a0a9b8b7a8b375b265b573b792b352ba90b265b065b573b7926072973192a0a9409140b26592a390a3b573a9b8b7a8ba81b781b198b193b09392738173765363526320b39887939873917360525041973150319740914087a3a273527354715371a341a04140313270904375a1a471a3716371437197317031))).map Grid.toRows)
private def box27686_30_gram616_run0 : Option (Grid 12) := box27686_30_gram616_run0Rows.map Grid.ofRows
private theorem box27686_30_gram616_run0_eq : (box27686_30_gram614_right.bind (run row27686Orientation.signs 32 0x43b9b375b793b375b793b375b793b792b375b26592a3b573b79292a0a9b8b7a8b375b265b573b792b352ba90b265b065b573b7926072973192a0a9409140b26592a390a3b573a9b8b7a8ba81b781b198b193b09392738173765363526320b39887939873917360525041973150319740914087a3a273527354715371a341a04140313270904375a1a471a3716371437197317031)) = box27686_30_gram616_run0 := by decide +kernel

private def box27686_30_gram616_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram616_run0.bind (run row27686Orientation.signs 32 0x43b9b375b793b375b793b375b793b792b375b26592a3b573b79292a0a9b8b7a8b375b265b573b792b352ba90b265b065b573b7926072973192a0a9409140b26592a390a3b573a9b8b7a8ba81b781b198b193b093))).map Grid.toRows)
private def box27686_30_gram616_run32 : Option (Grid 12) := box27686_30_gram616_run32Rows.map Grid.ofRows
private theorem box27686_30_gram616_run32_eq : (box27686_30_gram616_run0.bind (run row27686Orientation.signs 32 0x43b9b375b793b375b793b375b793b792b375b26592a3b573b79292a0a9b8b7a8b375b265b573b792b352ba90b265b065b573b7926072973192a0a9409140b26592a390a3b573a9b8b7a8ba81b781b198b193b093)) = box27686_30_gram616_run32 := by decide +kernel

private def box27686_30_gram616_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram616_run32.bind (run row27686Orientation.signs 10 0x43b9b375b793b375b793b375b793b792b375b265))).map Grid.toRows)
private def box27686_30_gram616_run64 : Option (Grid 12) := box27686_30_gram616_run64Rows.map Grid.ofRows
private theorem box27686_30_gram616_run64_eq : (box27686_30_gram616_run32.bind (run row27686Orientation.signs 10 0x43b9b375b793b375b793b375b793b792b375b265)) = box27686_30_gram616_run64 := by decide +kernel

private theorem box27686_30_gram616_run : box27686_30_gram614_right.bind (run row27686Orientation.signs 74 0x43b9b375b793b375b793b375b793b792b375b26592a3b573b79292a0a9b8b7a8b375b265b573b792b352ba90b265b065b573b7926072973192a0a9409140b26592a390a3b573a9b8b7a8ba81b781b198b193b09392738173765363526320b39887939873917360525041973150319740914087a3a273527354715371a341a04140313270904375a1a471a3716371437197317031) = box27686_30_gram616_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x43b9b375b793b375b793b375b793b792b375b26592a3b573b79292a0a9b8b7a8b375b265b573b792b352ba90b265b065b573b7926072973192a0a9409140b26592a390a3b573a9b8b7a8ba81b781b198b193b09392738173765363526320b39887939873917360525041973150319740914087a3a273527354715371a341a04140313270904375a1a471a3716371437197317031 box27686_30_gram616_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x43b9b375b793b375b793b375b793b792b375b26592a3b573b79292a0a9b8b7a8b375b265b573b792b352ba90b265b065b573b7926072973192a0a9409140b26592a390a3b573a9b8b7a8ba81b781b198b193b093 box27686_30_gram616_run32_eq (box27686_30_gram616_run64_eq))

private def box27686_30_gram616_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram616_run64 0 0 1 10 (134397727331711) false).map Grid.toRows)
private def box27686_30_gram616_left : Option (Grid 12) := box27686_30_gram616_leftRows.map Grid.ofRows
private theorem box27686_30_gram616_left_eq : splitChild? row27686Orientation.signs box27686_30_gram616_run64 0 0 1 10 (134397727331711) false = box27686_30_gram616_left := by decide +kernel

private def box27686_30_gram616_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram616_run64 0 0 1 10 (134397727331711) true).map Grid.toRows)
private def box27686_30_gram616_right : Option (Grid 12) := box27686_30_gram616_rightRows.map Grid.ofRows
private theorem box27686_30_gram616_right_eq : splitChild? row27686Orientation.signs box27686_30_gram616_run64 0 0 1 10 (134397727331711) true = box27686_30_gram616_right := by decide +kernel

private def box27686_30_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram616_left.bind (run row27686Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27686_30_gram617_run0 : Option (Grid 12) := box27686_30_gram617_run0Rows.map Grid.ofRows
private theorem box27686_30_gram617_run0_eq : (box27686_30_gram616_left.bind (run row27686Orientation.signs 1 0x7341)) = box27686_30_gram617_run0 := by decide +kernel

private theorem box27686_30_gram617_run : box27686_30_gram616_left.bind (run row27686Orientation.signs 1 0x7341) = box27686_30_gram617_run0 :=
  box27686_30_gram617_run0_eq

def box27686_30_gram617 : Tree 12 := .close 1 0x7341
private theorem box27686_30_gram617_checked : box27686_30_gram617.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram616_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram617_run (by decide +kernel)

private def box27686_30_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram616_right.bind (run row27686Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27686_30_gram618_run0 : Option (Grid 12) := box27686_30_gram618_run0Rows.map Grid.ofRows
private theorem box27686_30_gram618_run0_eq : (box27686_30_gram616_right.bind (run row27686Orientation.signs 1 0x7341)) = box27686_30_gram618_run0 := by decide +kernel

private theorem box27686_30_gram618_run : box27686_30_gram616_right.bind (run row27686Orientation.signs 1 0x7341) = box27686_30_gram618_run0 :=
  box27686_30_gram618_run0_eq

def box27686_30_gram618 : Tree 12 := .close 1 0x7341
private theorem box27686_30_gram618_checked : box27686_30_gram618.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram616_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram618_run (by decide +kernel)

def box27686_30_gram616 : Tree 12 := .split 74 0x43b9b375b793b375b793b375b793b792b375b26592a3b573b79292a0a9b8b7a8b375b265b573b792b352ba90b265b065b573b7926072973192a0a9409140b26592a390a3b573a9b8b7a8ba81b781b198b193b09392738173765363526320b39887939873917360525041973150319740914087a3a273527354715371a341a04140313270904375a1a471a3716371437197317031 1 10 (134397727331711) box27686_30_gram617 box27686_30_gram618
private theorem box27686_30_gram616_checked : box27686_30_gram616.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram614_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram616_run box27686_30_gram616_left_eq box27686_30_gram616_right_eq box27686_30_gram617_checked box27686_30_gram618_checked

def box27686_30_gram614 : Tree 12 := .split 5 0x98408471a94087a3a983 1 7 (-110665985879622) box27686_30_gram615 box27686_30_gram616
private theorem box27686_30_gram614_checked : box27686_30_gram614.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram612_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram614_run box27686_30_gram614_left_eq box27686_30_gram614_right_eq box27686_30_gram615_checked box27686_30_gram616_checked

def box27686_30_gram612 : Tree 12 := .split 9 0x98408091847187a380a38493a341a041a471 3 7 (-34762663430956) box27686_30_gram613 box27686_30_gram614
private theorem box27686_30_gram612_checked : box27686_30_gram612.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram606_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram612_run box27686_30_gram612_left_eq box27686_30_gram612_right_eq box27686_30_gram613_checked box27686_30_gram614_checked

def box27686_30_gram606 : Tree 12 := .split 6 0x98314031a073914343717341 1 10 (129496903496070) box27686_30_gram607 box27686_30_gram612
theorem box27686_30_gram606_checked : box27686_30_gram606.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram605_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram606_run box27686_30_gram606_left_eq box27686_30_gram606_right_eq box27686_30_gram607_checked box27686_30_gram612_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
