module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

/-! # Gram checks for row 27686 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_11_gram830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram814_right.bind (run row27686Orientation.signs 7 0x9230954143a7a4715471a3717031))).map Grid.toRows)
private def box27686_11_gram830_run0 : Option (Grid 12) := box27686_11_gram830_run0Rows.map Grid.ofRows
private theorem box27686_11_gram830_run0_eq : (box27686_11_gram814_right.bind (run row27686Orientation.signs 7 0x9230954143a7a4715471a3717031)) = box27686_11_gram830_run0 := by decide +kernel

private theorem box27686_11_gram830_run : box27686_11_gram814_right.bind (run row27686Orientation.signs 7 0x9230954143a7a4715471a3717031) = box27686_11_gram830_run0 :=
  box27686_11_gram830_run0_eq

private def box27686_11_gram830_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram830_run0 0 0 1 10 (136074157382387) false).map Grid.toRows)
private def box27686_11_gram830_left : Option (Grid 12) := box27686_11_gram830_leftRows.map Grid.ofRows
private theorem box27686_11_gram830_left_eq : splitChild? row27686Orientation.signs box27686_11_gram830_run0 0 0 1 10 (136074157382387) false = box27686_11_gram830_left := by decide +kernel

private def box27686_11_gram830_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram830_run0 0 0 1 10 (136074157382387) true).map Grid.toRows)
private def box27686_11_gram830_right : Option (Grid 12) := box27686_11_gram830_rightRows.map Grid.ofRows
private theorem box27686_11_gram830_right_eq : splitChild? row27686Orientation.signs box27686_11_gram830_run0 0 0 1 10 (136074157382387) true = box27686_11_gram830_right := by decide +kernel

private def box27686_11_gram831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram830_left.bind (run row27686Orientation.signs 3 0xa051507375a1))).map Grid.toRows)
private def box27686_11_gram831_run0 : Option (Grid 12) := box27686_11_gram831_run0Rows.map Grid.ofRows
private theorem box27686_11_gram831_run0_eq : (box27686_11_gram830_left.bind (run row27686Orientation.signs 3 0xa051507375a1)) = box27686_11_gram831_run0 := by decide +kernel

private theorem box27686_11_gram831_run : box27686_11_gram830_left.bind (run row27686Orientation.signs 3 0xa051507375a1) = box27686_11_gram831_run0 :=
  box27686_11_gram831_run0_eq

private def box27686_11_gram831_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram831_run0 0 0 3 7 (49902999851959) false).map Grid.toRows)
private def box27686_11_gram831_left : Option (Grid 12) := box27686_11_gram831_leftRows.map Grid.ofRows
private theorem box27686_11_gram831_left_eq : splitChild? row27686Orientation.signs box27686_11_gram831_run0 0 0 3 7 (49902999851959) false = box27686_11_gram831_left := by decide +kernel

private def box27686_11_gram831_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram831_run0 0 0 3 7 (49902999851959) true).map Grid.toRows)
private def box27686_11_gram831_right : Option (Grid 12) := box27686_11_gram831_rightRows.map Grid.ofRows
private theorem box27686_11_gram831_right_eq : splitChild? row27686Orientation.signs box27686_11_gram831_run0 0 0 3 7 (49902999851959) true = box27686_11_gram831_right := by decide +kernel

private def box27686_11_gram832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram831_left.bind (run row27686Orientation.signs 3 0x403191434371))).map Grid.toRows)
private def box27686_11_gram832_run0 : Option (Grid 12) := box27686_11_gram832_run0Rows.map Grid.ofRows
private theorem box27686_11_gram832_run0_eq : (box27686_11_gram831_left.bind (run row27686Orientation.signs 3 0x403191434371)) = box27686_11_gram832_run0 := by decide +kernel

private theorem box27686_11_gram832_run : box27686_11_gram831_left.bind (run row27686Orientation.signs 3 0x403191434371) = box27686_11_gram832_run0 :=
  box27686_11_gram832_run0_eq

private def box27686_11_gram832_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram832_run0 0 0 1 7 (-77798873050952) false).map Grid.toRows)
private def box27686_11_gram832_left : Option (Grid 12) := box27686_11_gram832_leftRows.map Grid.ofRows
private theorem box27686_11_gram832_left_eq : splitChild? row27686Orientation.signs box27686_11_gram832_run0 0 0 1 7 (-77798873050952) false = box27686_11_gram832_left := by decide +kernel

private def box27686_11_gram832_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram832_run0 0 0 1 7 (-77798873050952) true).map Grid.toRows)
private def box27686_11_gram832_right : Option (Grid 12) := box27686_11_gram832_rightRows.map Grid.ofRows
private theorem box27686_11_gram832_right_eq : splitChild? row27686Orientation.signs box27686_11_gram832_run0 0 0 1 7 (-77798873050952) true = box27686_11_gram832_right := by decide +kernel

private def box27686_11_gram833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram832_left.bind (run row27686Orientation.signs 28 0x93a8a398a983987387a1a9409740a08481939873a0738073914084a787a3879384939871a3414031974087a39143a471a371437197317031))).map Grid.toRows)
private def box27686_11_gram833_run0 : Option (Grid 12) := box27686_11_gram833_run0Rows.map Grid.ofRows
private theorem box27686_11_gram833_run0_eq : (box27686_11_gram832_left.bind (run row27686Orientation.signs 28 0x93a8a398a983987387a1a9409740a08481939873a0738073914084a787a3879384939871a3414031974087a39143a471a371437197317031)) = box27686_11_gram833_run0 := by decide +kernel

private theorem box27686_11_gram833_run : box27686_11_gram832_left.bind (run row27686Orientation.signs 28 0x93a8a398a983987387a1a9409740a08481939873a0738073914084a787a3879384939871a3414031974087a39143a471a371437197317031) = box27686_11_gram833_run0 :=
  box27686_11_gram833_run0_eq

def box27686_11_gram833 : Tree 12 := .close 28 0x93a8a398a983987387a1a9409740a08481939873a0738073914084a787a3879384939871a3414031974087a39143a471a371437197317031
private theorem box27686_11_gram833_checked : box27686_11_gram833.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram832_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram833_run (by decide +kernel)

private def box27686_11_gram834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram832_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b792b562b352b781b39852b6b265b184b2a392a3a9839783b57387a1ba81b7818741a94098409740b398b198b7949174b19381939783807387a18471903192a098409140b398917497838173807387a184718741903191748193978387a1984081938073847187419031984091408493817380738471874198a084a0a94087a38493a983a2735273a073807398715371a34197314031327087a3914375a1a471a37143717031))).map Grid.toRows)
private def box27686_11_gram834_run0 : Option (Grid 12) := box27686_11_gram834_run0Rows.map Grid.ofRows
private theorem box27686_11_gram834_run0_eq : (box27686_11_gram832_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b792b562b352b781b39852b6b265b184b2a392a3a9839783b57387a1ba81b7818741a94098409740b398b198b7949174b19381939783807387a18471903192a098409140b398917497838173807387a184718741903191748193978387a1984081938073847187419031984091408493817380738471874198a084a0a94087a38493a983a2735273a073807398715371a34197314031327087a3914375a1a471a37143717031)) = box27686_11_gram834_run0 := by decide +kernel

private def box27686_11_gram834_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram834_run0.bind (run row27686Orientation.signs 32 0xb265b573b273b753b792b562b352b781b39852b6b265b184b2a392a3a9839783b57387a1ba81b7818741a94098409740b398b198b7949174b19381939783807387a18471903192a098409140b398917497838173807387a184718741903191748193978387a19840819380738471))).map Grid.toRows)
private def box27686_11_gram834_run32 : Option (Grid 12) := box27686_11_gram834_run32Rows.map Grid.ofRows
private theorem box27686_11_gram834_run32_eq : (box27686_11_gram834_run0.bind (run row27686Orientation.signs 32 0xb265b573b273b753b792b562b352b781b39852b6b265b184b2a392a3a9839783b57387a1ba81b7818741a94098409740b398b198b7949174b19381939783807387a18471903192a098409140b398917497838173807387a184718741903191748193978387a19840819380738471)) = box27686_11_gram834_run32 := by decide +kernel

private def box27686_11_gram834_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram834_run32.bind (run row27686Orientation.signs 23 0xb265b573b273b753b792b562b352b781b39852b6b265b184b2a392a3a9839783b57387a1ba81b7818741a9409840))).map Grid.toRows)
private def box27686_11_gram834_run64 : Option (Grid 12) := box27686_11_gram834_run64Rows.map Grid.ofRows
private theorem box27686_11_gram834_run64_eq : (box27686_11_gram834_run32.bind (run row27686Orientation.signs 23 0xb265b573b273b753b792b562b352b781b39852b6b265b184b2a392a3a9839783b57387a1ba81b7818741a9409840)) = box27686_11_gram834_run64 := by decide +kernel

private theorem box27686_11_gram834_run : box27686_11_gram832_right.bind (run row27686Orientation.signs 87 0xb265b573b273b753b792b562b352b781b39852b6b265b184b2a392a3a9839783b57387a1ba81b7818741a94098409740b398b198b7949174b19381939783807387a18471903192a098409140b398917497838173807387a184718741903191748193978387a1984081938073847187419031984091408493817380738471874198a084a0a94087a38493a983a2735273a073807398715371a34197314031327087a3914375a1a471a37143717031) = box27686_11_gram834_run64 :=
  run_from_eq row27686Orientation.signs 32 55 0xb265b573b273b753b792b562b352b781b39852b6b265b184b2a392a3a9839783b57387a1ba81b7818741a94098409740b398b198b7949174b19381939783807387a18471903192a098409140b398917497838173807387a184718741903191748193978387a1984081938073847187419031984091408493817380738471874198a084a0a94087a38493a983a2735273a073807398715371a34197314031327087a3914375a1a471a37143717031 box27686_11_gram834_run0_eq (run_from_eq row27686Orientation.signs 32 23 0xb265b573b273b753b792b562b352b781b39852b6b265b184b2a392a3a9839783b57387a1ba81b7818741a94098409740b398b198b7949174b19381939783807387a18471903192a098409140b398917497838173807387a184718741903191748193978387a19840819380738471 box27686_11_gram834_run32_eq (box27686_11_gram834_run64_eq))

def box27686_11_gram834 : Tree 12 := .close 87 0xb265b573b273b753b792b562b352b781b39852b6b265b184b2a392a3a9839783b57387a1ba81b7818741a94098409740b398b198b7949174b19381939783807387a18471903192a098409140b398917497838173807387a184718741903191748193978387a1984081938073847187419031984091408493817380738471874198a084a0a94087a38493a983a2735273a073807398715371a34197314031327087a3914375a1a471a37143717031
private theorem box27686_11_gram834_checked : box27686_11_gram834.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram832_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram834_run (by decide +kernel)

def box27686_11_gram832 : Tree 12 := .split 3 0x403191434371 1 7 (-77798873050952) box27686_11_gram833 box27686_11_gram834
private theorem box27686_11_gram832_checked : box27686_11_gram832.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram831_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram832_run box27686_11_gram832_left_eq box27686_11_gram832_right_eq box27686_11_gram833_checked box27686_11_gram834_checked

private def box27686_11_gram835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram831_right.bind (run row27686Orientation.signs 3 0x403191434371))).map Grid.toRows)
private def box27686_11_gram835_run0 : Option (Grid 12) := box27686_11_gram835_run0Rows.map Grid.ofRows
private theorem box27686_11_gram835_run0_eq : (box27686_11_gram831_right.bind (run row27686Orientation.signs 3 0x403191434371)) = box27686_11_gram835_run0 := by decide +kernel

private theorem box27686_11_gram835_run : box27686_11_gram831_right.bind (run row27686Orientation.signs 3 0x403191434371) = box27686_11_gram835_run0 :=
  box27686_11_gram835_run0_eq

private def box27686_11_gram835_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram835_run0 0 0 1 7 (-77798873050952) false).map Grid.toRows)
private def box27686_11_gram835_left : Option (Grid 12) := box27686_11_gram835_leftRows.map Grid.ofRows
private theorem box27686_11_gram835_left_eq : splitChild? row27686Orientation.signs box27686_11_gram835_run0 0 0 1 7 (-77798873050952) false = box27686_11_gram835_left := by decide +kernel

private def box27686_11_gram835_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram835_run0 0 0 1 7 (-77798873050952) true).map Grid.toRows)
private def box27686_11_gram835_right : Option (Grid 12) := box27686_11_gram835_rightRows.map Grid.ofRows
private theorem box27686_11_gram835_right_eq : splitChild? row27686Orientation.signs box27686_11_gram835_run0 0 0 1 7 (-77798873050952) true = box27686_11_gram835_right := by decide +kernel

private def box27686_11_gram836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram835_left.bind (run row27686Orientation.signs 25 0x93a8a39898a3a9839873a9409840a084849380739871a341403184a09740843087a380a3a0739143a471a371437197317031))).map Grid.toRows)
private def box27686_11_gram836_run0 : Option (Grid 12) := box27686_11_gram836_run0Rows.map Grid.ofRows
private theorem box27686_11_gram836_run0_eq : (box27686_11_gram835_left.bind (run row27686Orientation.signs 25 0x93a8a39898a3a9839873a9409840a084849380739871a341403184a09740843087a380a3a0739143a471a371437197317031)) = box27686_11_gram836_run0 := by decide +kernel

private theorem box27686_11_gram836_run : box27686_11_gram835_left.bind (run row27686Orientation.signs 25 0x93a8a39898a3a9839873a9409840a084849380739871a341403184a09740843087a380a3a0739143a471a371437197317031) = box27686_11_gram836_run0 :=
  box27686_11_gram836_run0_eq

def box27686_11_gram836 : Tree 12 := .close 25 0x93a8a39898a3a9839873a9409840a084849380739871a341403184a09740843087a380a3a0739143a471a371437197317031
private theorem box27686_11_gram836_checked : box27686_11_gram836.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram835_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram836_run (by decide +kernel)

private def box27686_11_gram837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram835_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b781874184909840b398b19884a7b794b1849174b193819397839173807387a1809190319840b39884a79174819397839873807387a1a48184718741849381939873847184a0984097409140843087a384935273a073807398715371a3414031327087a3914375a1a471a371437197317031))).map Grid.toRows)
private def box27686_11_gram837_run0 : Option (Grid 12) := box27686_11_gram837_run0Rows.map Grid.ofRows
private theorem box27686_11_gram837_run0_eq : (box27686_11_gram835_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b781874184909840b398b19884a7b794b1849174b193819397839173807387a1809190319840b39884a79174819397839873807387a1a48184718741849381939873847184a0984097409140843087a384935273a073807398715371a3414031327087a3914375a1a471a371437197317031)) = box27686_11_gram837_run0 := by decide +kernel

private def box27686_11_gram837_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram837_run0.bind (run row27686Orientation.signs 28 0x52b6b573b273b781874184909840b398b19884a7b794b1849174b193819397839173807387a1809190319840b39884a79174819397839873))).map Grid.toRows)
private def box27686_11_gram837_run32 : Option (Grid 12) := box27686_11_gram837_run32Rows.map Grid.ofRows
private theorem box27686_11_gram837_run32_eq : (box27686_11_gram837_run0.bind (run row27686Orientation.signs 28 0x52b6b573b273b781874184909840b398b19884a7b794b1849174b193819397839173807387a1809190319840b39884a79174819397839873)) = box27686_11_gram837_run32 := by decide +kernel

private theorem box27686_11_gram837_run : box27686_11_gram835_right.bind (run row27686Orientation.signs 60 0x52b6b573b273b781874184909840b398b19884a7b794b1849174b193819397839173807387a1809190319840b39884a79174819397839873807387a1a48184718741849381939873847184a0984097409140843087a384935273a073807398715371a3414031327087a3914375a1a471a371437197317031) = box27686_11_gram837_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x52b6b573b273b781874184909840b398b19884a7b794b1849174b193819397839173807387a1809190319840b39884a79174819397839873807387a1a48184718741849381939873847184a0984097409140843087a384935273a073807398715371a3414031327087a3914375a1a471a371437197317031 box27686_11_gram837_run0_eq (box27686_11_gram837_run32_eq)

def box27686_11_gram837 : Tree 12 := .close 60 0x52b6b573b273b781874184909840b398b19884a7b794b1849174b193819397839173807387a1809190319840b39884a79174819397839873807387a1a48184718741849381939873847184a0984097409140843087a384935273a073807398715371a3414031327087a3914375a1a471a371437197317031
private theorem box27686_11_gram837_checked : box27686_11_gram837.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram835_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram837_run (by decide +kernel)

def box27686_11_gram835 : Tree 12 := .split 3 0x403191434371 1 7 (-77798873050952) box27686_11_gram836 box27686_11_gram837
private theorem box27686_11_gram835_checked : box27686_11_gram835.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram831_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram835_run box27686_11_gram835_left_eq box27686_11_gram835_right_eq box27686_11_gram836_checked box27686_11_gram837_checked

def box27686_11_gram831 : Tree 12 := .split 3 0xa051507375a1 3 7 (49902999851959) box27686_11_gram832 box27686_11_gram835
private theorem box27686_11_gram831_checked : box27686_11_gram831.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram830_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram831_run box27686_11_gram831_left_eq box27686_11_gram831_right_eq box27686_11_gram832_checked box27686_11_gram835_checked

private theorem box27686_11_gram838_run : box27686_11_gram830_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram830_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram830_right

private def box27686_11_gram838_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram830_right 0 0 3 7 (49902999851959) false).map Grid.toRows)
private def box27686_11_gram838_left : Option (Grid 12) := box27686_11_gram838_leftRows.map Grid.ofRows
private theorem box27686_11_gram838_left_eq : splitChild? row27686Orientation.signs box27686_11_gram830_right 0 0 3 7 (49902999851959) false = box27686_11_gram838_left := by decide +kernel

private def box27686_11_gram838_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram830_right 0 0 3 7 (49902999851959) true).map Grid.toRows)
private def box27686_11_gram838_right : Option (Grid 12) := box27686_11_gram838_rightRows.map Grid.ofRows
private theorem box27686_11_gram838_right_eq : splitChild? row27686Orientation.signs box27686_11_gram830_right 0 0 3 7 (49902999851959) true = box27686_11_gram838_right := by decide +kernel

private theorem box27686_11_gram839_run : box27686_11_gram838_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram838_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram838_left

private def box27686_11_gram839_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram838_left 0 0 1 7 (-77798873050952) false).map Grid.toRows)
private def box27686_11_gram839_left : Option (Grid 12) := box27686_11_gram839_leftRows.map Grid.ofRows
private theorem box27686_11_gram839_left_eq : splitChild? row27686Orientation.signs box27686_11_gram838_left 0 0 1 7 (-77798873050952) false = box27686_11_gram839_left := by decide +kernel

private def box27686_11_gram839_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram838_left 0 0 1 7 (-77798873050952) true).map Grid.toRows)
private def box27686_11_gram839_right : Option (Grid 12) := box27686_11_gram839_rightRows.map Grid.ofRows
private theorem box27686_11_gram839_right_eq : splitChild? row27686Orientation.signs box27686_11_gram838_left 0 0 1 7 (-77798873050952) true = box27686_11_gram839_right := by decide +kernel

private def box27686_11_gram840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram839_left.bind (run row27686Orientation.signs 27 0x984084a7849376a2a940984087a38493a2732173a073807363725371a3414031327084a787a35073914375a1a471a371637143717031))).map Grid.toRows)
private def box27686_11_gram840_run0 : Option (Grid 12) := box27686_11_gram840_run0Rows.map Grid.ofRows
private theorem box27686_11_gram840_run0_eq : (box27686_11_gram839_left.bind (run row27686Orientation.signs 27 0x984084a7849376a2a940984087a38493a2732173a073807363725371a3414031327084a787a35073914375a1a471a371637143717031)) = box27686_11_gram840_run0 := by decide +kernel

private theorem box27686_11_gram840_run : box27686_11_gram839_left.bind (run row27686Orientation.signs 27 0x984084a7849376a2a940984087a38493a2732173a073807363725371a3414031327084a787a35073914375a1a471a371637143717031) = box27686_11_gram840_run0 :=
  box27686_11_gram840_run0_eq

private def box27686_11_gram840_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram840_run0 0 0 1 10 (147729214248674) false).map Grid.toRows)
private def box27686_11_gram840_left : Option (Grid 12) := box27686_11_gram840_leftRows.map Grid.ofRows
private theorem box27686_11_gram840_left_eq : splitChild? row27686Orientation.signs box27686_11_gram840_run0 0 0 1 10 (147729214248674) false = box27686_11_gram840_left := by decide +kernel

private def box27686_11_gram840_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram840_run0 0 0 1 10 (147729214248674) true).map Grid.toRows)
private def box27686_11_gram840_right : Option (Grid 12) := box27686_11_gram840_rightRows.map Grid.ofRows
private theorem box27686_11_gram840_right_eq : splitChild? row27686Orientation.signs box27686_11_gram840_run0 0 0 1 10 (147729214248674) true = box27686_11_gram840_right := by decide +kernel

private def box27686_11_gram841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram840_left.bind (run row27686Orientation.signs 32 0x218686756175216581936182763285718261862186b963b9b39861a5917498a397a387a396a382a387938193a98398738573a2738273a653967263525371a34192a0a94097409140a67597a387a392a390a3a983a2735273a07375a1a471a371a051))).map Grid.toRows)
private def box27686_11_gram841_run0 : Option (Grid 12) := box27686_11_gram841_run0Rows.map Grid.ofRows
private theorem box27686_11_gram841_run0_eq : (box27686_11_gram840_left.bind (run row27686Orientation.signs 32 0x218686756175216581936182763285718261862186b963b9b39861a5917498a397a387a396a382a387938193a98398738573a2738273a653967263525371a34192a0a94097409140a67597a387a392a390a3a983a2735273a07375a1a471a371a051)) = box27686_11_gram841_run0 := by decide +kernel

private def box27686_11_gram841_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram841_run0.bind (run row27686Orientation.signs 17 0x218686756175216581936182763285718261862186b963b9b39861a5917498a397a3))).map Grid.toRows)
private def box27686_11_gram841_run32 : Option (Grid 12) := box27686_11_gram841_run32Rows.map Grid.ofRows
private theorem box27686_11_gram841_run32_eq : (box27686_11_gram841_run0.bind (run row27686Orientation.signs 17 0x218686756175216581936182763285718261862186b963b9b39861a5917498a397a3)) = box27686_11_gram841_run32 := by decide +kernel

private theorem box27686_11_gram841_run : box27686_11_gram840_left.bind (run row27686Orientation.signs 49 0x218686756175216581936182763285718261862186b963b9b39861a5917498a397a387a396a382a387938193a98398738573a2738273a653967263525371a34192a0a94097409140a67597a387a392a390a3a983a2735273a07375a1a471a371a051) = box27686_11_gram841_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x218686756175216581936182763285718261862186b963b9b39861a5917498a397a387a396a382a387938193a98398738573a2738273a653967263525371a34192a0a94097409140a67597a387a392a390a3a983a2735273a07375a1a471a371a051 box27686_11_gram841_run0_eq (box27686_11_gram841_run32_eq)

def box27686_11_gram841 : Tree 12 := .close 49 0x218686756175216581936182763285718261862186b963b9b39861a5917498a397a387a396a382a387938193a98398738573a2738273a653967263525371a34192a0a94097409140a67597a387a392a390a3a983a2735273a07375a1a471a371a051
private theorem box27686_11_gram841_checked : box27686_11_gram841.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram840_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram841_run (by decide +kernel)

private def box27686_11_gram842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram840_right.bind (run row27686Orientation.signs 32 0x98b6987396718621762186b982a796a561a5769296729571a62192a0a94098409740914084a761a597a387a392a390a380a3879384938193a9839873a27382732173a073a653914363525371a341403132a0a94098409740914084a743a7a67597a387a3a273527375a1a471a051a341))).map Grid.toRows)
private def box27686_11_gram842_run0 : Option (Grid 12) := box27686_11_gram842_run0Rows.map Grid.ofRows
private theorem box27686_11_gram842_run0_eq : (box27686_11_gram840_right.bind (run row27686Orientation.signs 32 0x98b6987396718621762186b982a796a561a5769296729571a62192a0a94098409740914084a761a597a387a392a390a380a3879384938193a9839873a27382732173a073a653914363525371a341403132a0a94098409740914084a743a7a67597a387a3a273527375a1a471a051a341)) = box27686_11_gram842_run0 := by decide +kernel

private def box27686_11_gram842_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram842_run0.bind (run row27686Orientation.signs 24 0x98b6987396718621762186b982a796a561a5769296729571a62192a0a94098409740914084a761a597a387a392a390a3))).map Grid.toRows)
private def box27686_11_gram842_run32 : Option (Grid 12) := box27686_11_gram842_run32Rows.map Grid.ofRows
private theorem box27686_11_gram842_run32_eq : (box27686_11_gram842_run0.bind (run row27686Orientation.signs 24 0x98b6987396718621762186b982a796a561a5769296729571a62192a0a94098409740914084a761a597a387a392a390a3)) = box27686_11_gram842_run32 := by decide +kernel

private theorem box27686_11_gram842_run : box27686_11_gram840_right.bind (run row27686Orientation.signs 56 0x98b6987396718621762186b982a796a561a5769296729571a62192a0a94098409740914084a761a597a387a392a390a380a3879384938193a9839873a27382732173a073a653914363525371a341403132a0a94098409740914084a743a7a67597a387a3a273527375a1a471a051a341) = box27686_11_gram842_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x98b6987396718621762186b982a796a561a5769296729571a62192a0a94098409740914084a761a597a387a392a390a380a3879384938193a9839873a27382732173a073a653914363525371a341403132a0a94098409740914084a743a7a67597a387a3a273527375a1a471a051a341 box27686_11_gram842_run0_eq (box27686_11_gram842_run32_eq)

def box27686_11_gram842 : Tree 12 := .close 56 0x98b6987396718621762186b982a796a561a5769296729571a62192a0a94098409740914084a761a597a387a392a390a380a3879384938193a9839873a27382732173a073a653914363525371a341403132a0a94098409740914084a743a7a67597a387a3a273527375a1a471a051a341
private theorem box27686_11_gram842_checked : box27686_11_gram842.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram840_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram842_run (by decide +kernel)

def box27686_11_gram840 : Tree 12 := .split 27 0x984084a7849376a2a940984087a38493a2732173a073807363725371a3414031327084a787a35073914375a1a471a371637143717031 1 10 (147729214248674) box27686_11_gram841 box27686_11_gram842
private theorem box27686_11_gram840_checked : box27686_11_gram840.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram839_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram840_run box27686_11_gram840_left_eq box27686_11_gram840_right_eq box27686_11_gram841_checked box27686_11_gram842_checked

private def box27686_11_gram843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram839_right.bind (run row27686Orientation.signs 15 0x9731635250315273217350736372537140313270914375a1a47143717031))).map Grid.toRows)
private def box27686_11_gram843_run0 : Option (Grid 12) := box27686_11_gram843_run0Rows.map Grid.ofRows
private theorem box27686_11_gram843_run0_eq : (box27686_11_gram839_right.bind (run row27686Orientation.signs 15 0x9731635250315273217350736372537140313270914375a1a47143717031)) = box27686_11_gram843_run0 := by decide +kernel

private theorem box27686_11_gram843_run : box27686_11_gram839_right.bind (run row27686Orientation.signs 15 0x9731635250315273217350736372537140313270914375a1a47143717031) = box27686_11_gram843_run0 :=
  box27686_11_gram843_run0_eq

private def box27686_11_gram843_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram843_run0 0 0 1 10 (147729214248674) false).map Grid.toRows)
private def box27686_11_gram843_left : Option (Grid 12) := box27686_11_gram843_leftRows.map Grid.ofRows
private theorem box27686_11_gram843_left_eq : splitChild? row27686Orientation.signs box27686_11_gram843_run0 0 0 1 10 (147729214248674) false = box27686_11_gram843_left := by decide +kernel

private def box27686_11_gram843_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram843_run0 0 0 1 10 (147729214248674) true).map Grid.toRows)
private def box27686_11_gram843_right : Option (Grid 12) := box27686_11_gram843_rightRows.map Grid.ofRows
private theorem box27686_11_gram843_right_eq : splitChild? row27686Orientation.signs box27686_11_gram843_run0 0 0 1 10 (147729214248674) true = box27686_11_gram843_right := by decide +kernel

private def box27686_11_gram844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram843_left.bind (run row27686Orientation.signs 32 0x6493967264726372976264a176919671632196b861a5a621862192a042a0984061a592a382a390a384938193a98397839873a273827380738471a341a621a94098409740914084a761a587a380a3a273a0738073a65387a182a1a471a371a051a341))).map Grid.toRows)
private def box27686_11_gram844_run0 : Option (Grid 12) := box27686_11_gram844_run0Rows.map Grid.ofRows
private theorem box27686_11_gram844_run0_eq : (box27686_11_gram843_left.bind (run row27686Orientation.signs 32 0x6493967264726372976264a176919671632196b861a5a621862192a042a0984061a592a382a390a384938193a98397839873a273827380738471a341a621a94098409740914084a761a587a380a3a273a0738073a65387a182a1a471a371a051a341)) = box27686_11_gram844_run0 := by decide +kernel

private def box27686_11_gram844_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram844_run0.bind (run row27686Orientation.signs 17 0x6493967264726372976264a176919671632196b861a5a621862192a042a0984061a5))).map Grid.toRows)
private def box27686_11_gram844_run32 : Option (Grid 12) := box27686_11_gram844_run32Rows.map Grid.ofRows
private theorem box27686_11_gram844_run32_eq : (box27686_11_gram844_run0.bind (run row27686Orientation.signs 17 0x6493967264726372976264a176919671632196b861a5a621862192a042a0984061a5)) = box27686_11_gram844_run32 := by decide +kernel

private theorem box27686_11_gram844_run : box27686_11_gram843_left.bind (run row27686Orientation.signs 49 0x6493967264726372976264a176919671632196b861a5a621862192a042a0984061a592a382a390a384938193a98397839873a273827380738471a341a621a94098409740914084a761a587a380a3a273a0738073a65387a182a1a471a371a051a341) = box27686_11_gram844_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x6493967264726372976264a176919671632196b861a5a621862192a042a0984061a592a382a390a384938193a98397839873a273827380738471a341a621a94098409740914084a761a587a380a3a273a0738073a65387a182a1a471a371a051a341 box27686_11_gram844_run0_eq (box27686_11_gram844_run32_eq)

def box27686_11_gram844 : Tree 12 := .close 49 0x6493967264726372976264a176919671632196b861a5a621862192a042a0984061a592a382a390a384938193a98397839873a273827380738471a341a621a94098409740914084a761a587a380a3a273a0738073a65387a182a1a471a371a051a341
private theorem box27686_11_gram844_checked : box27686_11_gram844.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram843_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram844_run (by decide +kernel)

private def box27686_11_gram845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram843_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a598738273967182619731a6218621762132a09740914061a587a390a3a273827321739143a341a62132a0a940984043a761a587a390a38493a2732173a0738073a65376a2635284715371a341403132a0a940984084a743a7a67587a3a2735273a073807375a182a1a471a051a341))).map Grid.toRows)
private def box27686_11_gram845_run0 : Option (Grid 12) := box27686_11_gram845_run0Rows.map Grid.ofRows
private theorem box27686_11_gram845_run0_eq : (box27686_11_gram843_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a598738273967182619731a6218621762132a09740914061a587a390a3a273827321739143a341a62132a0a940984043a761a587a390a38493a2732173a0738073a65376a2635284715371a341403132a0a940984084a743a7a67587a3a2735273a073807375a182a1a471a051a341)) = box27686_11_gram845_run0 := by decide +kernel

private def box27686_11_gram845_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram845_run0.bind (run row27686Orientation.signs 28 0x862186b996b898b661a598738273967182619731a6218621762132a09740914061a587a390a3a273827321739143a341a62132a0a9409840))).map Grid.toRows)
private def box27686_11_gram845_run32 : Option (Grid 12) := box27686_11_gram845_run32Rows.map Grid.ofRows
private theorem box27686_11_gram845_run32_eq : (box27686_11_gram845_run0.bind (run row27686Orientation.signs 28 0x862186b996b898b661a598738273967182619731a6218621762132a09740914061a587a390a3a273827321739143a341a62132a0a9409840)) = box27686_11_gram845_run32 := by decide +kernel

private theorem box27686_11_gram845_run : box27686_11_gram843_right.bind (run row27686Orientation.signs 60 0x862186b996b898b661a598738273967182619731a6218621762132a09740914061a587a390a3a273827321739143a341a62132a0a940984043a761a587a390a38493a2732173a0738073a65376a2635284715371a341403132a0a940984084a743a7a67587a3a2735273a073807375a182a1a471a051a341) = box27686_11_gram845_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x862186b996b898b661a598738273967182619731a6218621762132a09740914061a587a390a3a273827321739143a341a62132a0a940984043a761a587a390a38493a2732173a0738073a65376a2635284715371a341403132a0a940984084a743a7a67587a3a2735273a073807375a182a1a471a051a341 box27686_11_gram845_run0_eq (box27686_11_gram845_run32_eq)

def box27686_11_gram845 : Tree 12 := .close 60 0x862186b996b898b661a598738273967182619731a6218621762132a09740914061a587a390a3a273827321739143a341a62132a0a940984043a761a587a390a38493a2732173a0738073a65376a2635284715371a341403132a0a940984084a743a7a67587a3a2735273a073807375a182a1a471a051a341
private theorem box27686_11_gram845_checked : box27686_11_gram845.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram843_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram845_run (by decide +kernel)

def box27686_11_gram843 : Tree 12 := .split 15 0x9731635250315273217350736372537140313270914375a1a47143717031 1 10 (147729214248674) box27686_11_gram844 box27686_11_gram845
private theorem box27686_11_gram843_checked : box27686_11_gram843.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram839_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram843_run box27686_11_gram843_left_eq box27686_11_gram843_right_eq box27686_11_gram844_checked box27686_11_gram845_checked

def box27686_11_gram839 : Tree 12 := .split 0 0x0 1 7 (-77798873050952) box27686_11_gram840 box27686_11_gram843
private theorem box27686_11_gram839_checked : box27686_11_gram839.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram838_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram839_run box27686_11_gram839_left_eq box27686_11_gram839_right_eq box27686_11_gram840_checked box27686_11_gram843_checked

private def box27686_11_gram846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram838_right.bind (run row27686Orientation.signs 2 0x91434371))).map Grid.toRows)
private def box27686_11_gram846_run0 : Option (Grid 12) := box27686_11_gram846_run0Rows.map Grid.ofRows
private theorem box27686_11_gram846_run0_eq : (box27686_11_gram838_right.bind (run row27686Orientation.signs 2 0x91434371)) = box27686_11_gram846_run0 := by decide +kernel

private theorem box27686_11_gram846_run : box27686_11_gram838_right.bind (run row27686Orientation.signs 2 0x91434371) = box27686_11_gram846_run0 :=
  box27686_11_gram846_run0_eq

private def box27686_11_gram846_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram846_run0 0 0 1 7 (-77798873050952) false).map Grid.toRows)
private def box27686_11_gram846_left : Option (Grid 12) := box27686_11_gram846_leftRows.map Grid.ofRows
private theorem box27686_11_gram846_left_eq : splitChild? row27686Orientation.signs box27686_11_gram846_run0 0 0 1 7 (-77798873050952) false = box27686_11_gram846_left := by decide +kernel

private def box27686_11_gram846_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram846_run0 0 0 1 7 (-77798873050952) true).map Grid.toRows)
private def box27686_11_gram846_right : Option (Grid 12) := box27686_11_gram846_rightRows.map Grid.ofRows
private theorem box27686_11_gram846_right_eq : splitChild? row27686Orientation.signs box27686_11_gram846_run0 0 0 1 7 (-77798873050952) true = box27686_11_gram846_right := by decide +kernel

private def box27686_11_gram847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram846_left.bind (run row27686Orientation.signs 12 0x637276536372537140313270507375a1a471437197317031))).map Grid.toRows)
private def box27686_11_gram847_run0 : Option (Grid 12) := box27686_11_gram847_run0Rows.map Grid.ofRows
private theorem box27686_11_gram847_run0_eq : (box27686_11_gram846_left.bind (run row27686Orientation.signs 12 0x637276536372537140313270507375a1a471437197317031)) = box27686_11_gram847_run0 := by decide +kernel

private theorem box27686_11_gram847_run : box27686_11_gram846_left.bind (run row27686Orientation.signs 12 0x637276536372537140313270507375a1a471437197317031) = box27686_11_gram847_run0 :=
  box27686_11_gram847_run0_eq

private def box27686_11_gram847_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram847_run0 0 0 1 10 (147729214248674) false).map Grid.toRows)
private def box27686_11_gram847_left : Option (Grid 12) := box27686_11_gram847_leftRows.map Grid.ofRows
private theorem box27686_11_gram847_left_eq : splitChild? row27686Orientation.signs box27686_11_gram847_run0 0 0 1 10 (147729214248674) false = box27686_11_gram847_left := by decide +kernel

private def box27686_11_gram847_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram847_run0 0 0 1 10 (147729214248674) true).map Grid.toRows)
private def box27686_11_gram847_right : Option (Grid 12) := box27686_11_gram847_rightRows.map Grid.ofRows
private theorem box27686_11_gram847_right_eq : splitChild? row27686Orientation.signs box27686_11_gram847_run0 0 0 1 10 (147729214248674) true = box27686_11_gram847_right := by decide +kernel

private def box27686_11_gram848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram847_left.bind (run row27686Orientation.signs 15 0x93a898a3a9839873a341a9409840974084a787a380a3a073a471a051a341))).map Grid.toRows)
private def box27686_11_gram848_run0 : Option (Grid 12) := box27686_11_gram848_run0Rows.map Grid.ofRows
private theorem box27686_11_gram848_run0_eq : (box27686_11_gram847_left.bind (run row27686Orientation.signs 15 0x93a898a3a9839873a341a9409840974084a787a380a3a073a471a051a341)) = box27686_11_gram848_run0 := by decide +kernel

private theorem box27686_11_gram848_run : box27686_11_gram847_left.bind (run row27686Orientation.signs 15 0x93a898a3a9839873a341a9409840974084a787a380a3a073a471a051a341) = box27686_11_gram848_run0 :=
  box27686_11_gram848_run0_eq

def box27686_11_gram848 : Tree 12 := .close 15 0x93a898a3a9839873a341a9409840974084a787a380a3a073a471a051a341
private theorem box27686_11_gram848_checked : box27686_11_gram848.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram847_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram848_run (by decide +kernel)

private def box27686_11_gram849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram847_right.bind (run row27686Orientation.signs 32 0x862186b996b882a796a561a581939873957382732173967295718741a621862192a032a082a761a587a390a3879384938193a9839873a27382732173a653914363525371a34132a0a94098409740914084a743a7a67587a380a3a2735273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_11_gram849_run0 : Option (Grid 12) := box27686_11_gram849_run0Rows.map Grid.ofRows
private theorem box27686_11_gram849_run0_eq : (box27686_11_gram847_right.bind (run row27686Orientation.signs 32 0x862186b996b882a796a561a581939873957382732173967295718741a621862192a032a082a761a587a390a3879384938193a9839873a27382732173a653914363525371a34132a0a94098409740914084a743a7a67587a380a3a2735273a07375a1a471a051a341)) = box27686_11_gram849_run0 := by decide +kernel

private def box27686_11_gram849_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram849_run0.bind (run row27686Orientation.signs 20 0x862186b996b882a796a561a581939873957382732173967295718741a621862192a032a082a761a5))).map Grid.toRows)
private def box27686_11_gram849_run32 : Option (Grid 12) := box27686_11_gram849_run32Rows.map Grid.ofRows
private theorem box27686_11_gram849_run32_eq : (box27686_11_gram849_run0.bind (run row27686Orientation.signs 20 0x862186b996b882a796a561a581939873957382732173967295718741a621862192a032a082a761a5)) = box27686_11_gram849_run32 := by decide +kernel

private theorem box27686_11_gram849_run : box27686_11_gram847_right.bind (run row27686Orientation.signs 52 0x862186b996b882a796a561a581939873957382732173967295718741a621862192a032a082a761a587a390a3879384938193a9839873a27382732173a653914363525371a34132a0a94098409740914084a743a7a67587a380a3a2735273a07375a1a471a051a341) = box27686_11_gram849_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x862186b996b882a796a561a581939873957382732173967295718741a621862192a032a082a761a587a390a3879384938193a9839873a27382732173a653914363525371a34132a0a94098409740914084a743a7a67587a380a3a2735273a07375a1a471a051a341 box27686_11_gram849_run0_eq (box27686_11_gram849_run32_eq)

def box27686_11_gram849 : Tree 12 := .close 52 0x862186b996b882a796a561a581939873957382732173967295718741a621862192a032a082a761a587a390a3879384938193a9839873a27382732173a653914363525371a34132a0a94098409740914084a743a7a67587a380a3a2735273a07375a1a471a051a341
private theorem box27686_11_gram849_checked : box27686_11_gram849.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram847_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram849_run (by decide +kernel)

def box27686_11_gram847 : Tree 12 := .split 12 0x637276536372537140313270507375a1a471437197317031 1 10 (147729214248674) box27686_11_gram848 box27686_11_gram849
private theorem box27686_11_gram847_checked : box27686_11_gram847.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram846_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram847_run box27686_11_gram847_left_eq box27686_11_gram847_right_eq box27686_11_gram848_checked box27686_11_gram849_checked

private def box27686_11_gram850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram846_right.bind (run row27686Orientation.signs 19 0x84936372984080739740914084a787a321735371a34140313270507375a1a471437197317031))).map Grid.toRows)
private def box27686_11_gram850_run0 : Option (Grid 12) := box27686_11_gram850_run0Rows.map Grid.ofRows
private theorem box27686_11_gram850_run0_eq : (box27686_11_gram846_right.bind (run row27686Orientation.signs 19 0x84936372984080739740914084a787a321735371a34140313270507375a1a471437197317031)) = box27686_11_gram850_run0 := by decide +kernel

private theorem box27686_11_gram850_run : box27686_11_gram846_right.bind (run row27686Orientation.signs 19 0x84936372984080739740914084a787a321735371a34140313270507375a1a471437197317031) = box27686_11_gram850_run0 :=
  box27686_11_gram850_run0_eq

private def box27686_11_gram850_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram850_run0 0 0 1 10 (147729214248674) false).map Grid.toRows)
private def box27686_11_gram850_left : Option (Grid 12) := box27686_11_gram850_leftRows.map Grid.ofRows
private theorem box27686_11_gram850_left_eq : splitChild? row27686Orientation.signs box27686_11_gram850_run0 0 0 1 10 (147729214248674) false = box27686_11_gram850_left := by decide +kernel

private def box27686_11_gram850_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram850_run0 0 0 1 10 (147729214248674) true).map Grid.toRows)
private def box27686_11_gram850_right : Option (Grid 12) := box27686_11_gram850_rightRows.map Grid.ofRows
private theorem box27686_11_gram850_right_eq : splitChild? row27686Orientation.signs box27686_11_gram850_run0 0 0 1 10 (147729214248674) true = box27686_11_gram850_right := by decide +kernel

private def box27686_11_gram851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram850_left.bind (run row27686Orientation.signs 32 0x98b69671862176219840974096b882a761a590a38193978398738273807391437692847187414031a621862192a043a761a597a387a392a382a384938193a9839873a2738273a073a6539143635284715371a341a940984084a743a787a3527375a182a1a471a371a051a341))).map Grid.toRows)
private def box27686_11_gram851_run0 : Option (Grid 12) := box27686_11_gram851_run0Rows.map Grid.ofRows
private theorem box27686_11_gram851_run0_eq : (box27686_11_gram850_left.bind (run row27686Orientation.signs 32 0x98b69671862176219840974096b882a761a590a38193978398738273807391437692847187414031a621862192a043a761a597a387a392a382a384938193a9839873a2738273a073a6539143635284715371a341a940984084a743a787a3527375a182a1a471a371a051a341)) = box27686_11_gram851_run0 := by decide +kernel

private def box27686_11_gram851_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram851_run0.bind (run row27686Orientation.signs 22 0x98b69671862176219840974096b882a761a590a38193978398738273807391437692847187414031a6218621))).map Grid.toRows)
private def box27686_11_gram851_run32 : Option (Grid 12) := box27686_11_gram851_run32Rows.map Grid.ofRows
private theorem box27686_11_gram851_run32_eq : (box27686_11_gram851_run0.bind (run row27686Orientation.signs 22 0x98b69671862176219840974096b882a761a590a38193978398738273807391437692847187414031a6218621)) = box27686_11_gram851_run32 := by decide +kernel

private theorem box27686_11_gram851_run : box27686_11_gram850_left.bind (run row27686Orientation.signs 54 0x98b69671862176219840974096b882a761a590a38193978398738273807391437692847187414031a621862192a043a761a597a387a392a382a384938193a9839873a2738273a073a6539143635284715371a341a940984084a743a787a3527375a182a1a471a371a051a341) = box27686_11_gram851_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x98b69671862176219840974096b882a761a590a38193978398738273807391437692847187414031a621862192a043a761a597a387a392a382a384938193a9839873a2738273a073a6539143635284715371a341a940984084a743a787a3527375a182a1a471a371a051a341 box27686_11_gram851_run0_eq (box27686_11_gram851_run32_eq)

def box27686_11_gram851 : Tree 12 := .close 54 0x98b69671862176219840974096b882a761a590a38193978398738273807391437692847187414031a621862192a043a761a597a387a392a382a384938193a9839873a2738273a073a6539143635284715371a341a940984084a743a787a3527375a182a1a471a371a051a341
private theorem box27686_11_gram851_checked : box27686_11_gram851.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram850_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram851_run (by decide +kernel)

private def box27686_11_gram852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram850_right.bind (run row27686Orientation.signs 32 0x706276916091608196719761903186b996b898b661a59671a6519741a621862176219740914061a581939873a2738273217391434031a62132a098409740914084a743a761a587a38493a27321738073a653904376a263525371a341403132a0984043a7a67587a3a2735273a07375a182a1a471a051a341))).map Grid.toRows)
private def box27686_11_gram852_run0 : Option (Grid 12) := box27686_11_gram852_run0Rows.map Grid.ofRows
private theorem box27686_11_gram852_run0_eq : (box27686_11_gram850_right.bind (run row27686Orientation.signs 32 0x706276916091608196719761903186b996b898b661a59671a6519741a621862176219740914061a581939873a2738273217391434031a62132a098409740914084a743a761a587a38493a27321738073a653904376a263525371a341403132a0984043a7a67587a3a2735273a07375a182a1a471a051a341)) = box27686_11_gram852_run0 := by decide +kernel

private def box27686_11_gram852_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram852_run0.bind (run row27686Orientation.signs 28 0x706276916091608196719761903186b996b898b661a59671a6519741a621862176219740914061a581939873a2738273217391434031a621))).map Grid.toRows)
private def box27686_11_gram852_run32 : Option (Grid 12) := box27686_11_gram852_run32Rows.map Grid.ofRows
private theorem box27686_11_gram852_run32_eq : (box27686_11_gram852_run0.bind (run row27686Orientation.signs 28 0x706276916091608196719761903186b996b898b661a59671a6519741a621862176219740914061a581939873a2738273217391434031a621)) = box27686_11_gram852_run32 := by decide +kernel

private theorem box27686_11_gram852_run : box27686_11_gram850_right.bind (run row27686Orientation.signs 60 0x706276916091608196719761903186b996b898b661a59671a6519741a621862176219740914061a581939873a2738273217391434031a62132a098409740914084a743a761a587a38493a27321738073a653904376a263525371a341403132a0984043a7a67587a3a2735273a07375a182a1a471a051a341) = box27686_11_gram852_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x706276916091608196719761903186b996b898b661a59671a6519741a621862176219740914061a581939873a2738273217391434031a62132a098409740914084a743a761a587a38493a27321738073a653904376a263525371a341403132a0984043a7a67587a3a2735273a07375a182a1a471a051a341 box27686_11_gram852_run0_eq (box27686_11_gram852_run32_eq)

def box27686_11_gram852 : Tree 12 := .close 60 0x706276916091608196719761903186b996b898b661a59671a6519741a621862176219740914061a581939873a2738273217391434031a62132a098409740914084a743a761a587a38493a27321738073a653904376a263525371a341403132a0984043a7a67587a3a2735273a07375a182a1a471a051a341
private theorem box27686_11_gram852_checked : box27686_11_gram852.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram850_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram852_run (by decide +kernel)

def box27686_11_gram850 : Tree 12 := .split 19 0x84936372984080739740914084a787a321735371a34140313270507375a1a471437197317031 1 10 (147729214248674) box27686_11_gram851 box27686_11_gram852
private theorem box27686_11_gram850_checked : box27686_11_gram850.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram846_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram850_run box27686_11_gram850_left_eq box27686_11_gram850_right_eq box27686_11_gram851_checked box27686_11_gram852_checked

def box27686_11_gram846 : Tree 12 := .split 2 0x91434371 1 7 (-77798873050952) box27686_11_gram847 box27686_11_gram850
private theorem box27686_11_gram846_checked : box27686_11_gram846.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram838_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram846_run box27686_11_gram846_left_eq box27686_11_gram846_right_eq box27686_11_gram847_checked box27686_11_gram850_checked

def box27686_11_gram838 : Tree 12 := .split 0 0x0 3 7 (49902999851959) box27686_11_gram839 box27686_11_gram846
private theorem box27686_11_gram838_checked : box27686_11_gram838.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram830_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram838_run box27686_11_gram838_left_eq box27686_11_gram838_right_eq box27686_11_gram839_checked box27686_11_gram846_checked

def box27686_11_gram830 : Tree 12 := .split 7 0x9230954143a7a4715471a3717031 1 10 (136074157382387) box27686_11_gram831 box27686_11_gram838
theorem box27686_11_gram830_checked : box27686_11_gram830.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram814_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram830_run box27686_11_gram830_left_eq box27686_11_gram830_right_eq box27686_11_gram831_checked box27686_11_gram838_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
