module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box08.Bounds

/-! # Gram checks for row 27516 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27516_8_gram1_run : box27516_8_gram0_left.bind (run row27516Orientation.signs 0 0x0) = box27516_8_gram0_left :=
  run_from_zero row27516Orientation.signs 0 box27516_8_gram0_left

private def box27516_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram0_left 0 0 1 9 (97457399948752) false).map Grid.toRows)
private def box27516_8_gram1_left : Option (Grid 12) := box27516_8_gram1_leftRows.map Grid.ofRows
private theorem box27516_8_gram1_left_eq : splitChild? row27516Orientation.signs box27516_8_gram0_left 0 0 1 9 (97457399948752) false = box27516_8_gram1_left := by decide +kernel

private def box27516_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram0_left 0 0 1 9 (97457399948752) true).map Grid.toRows)
private def box27516_8_gram1_right : Option (Grid 12) := box27516_8_gram1_rightRows.map Grid.ofRows
private theorem box27516_8_gram1_right_eq : splitChild? row27516Orientation.signs box27516_8_gram0_left 0 0 1 9 (97457399948752) true = box27516_8_gram1_right := by decide +kernel

private def box27516_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram1_left.bind (run row27516Orientation.signs 2 0x60919641))).map Grid.toRows)
private def box27516_8_gram2_run0 : Option (Grid 12) := box27516_8_gram2_run0Rows.map Grid.ofRows
private theorem box27516_8_gram2_run0_eq : (box27516_8_gram1_left.bind (run row27516Orientation.signs 2 0x60919641)) = box27516_8_gram2_run0 := by decide +kernel

private theorem box27516_8_gram2_run : box27516_8_gram1_left.bind (run row27516Orientation.signs 2 0x60919641) = box27516_8_gram2_run0 :=
  box27516_8_gram2_run0_eq

private def box27516_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram2_run0 0 0 5 9 (-144033957277021) false).map Grid.toRows)
private def box27516_8_gram2_left : Option (Grid 12) := box27516_8_gram2_leftRows.map Grid.ofRows
private theorem box27516_8_gram2_left_eq : splitChild? row27516Orientation.signs box27516_8_gram2_run0 0 0 5 9 (-144033957277021) false = box27516_8_gram2_left := by decide +kernel

private def box27516_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram2_run0 0 0 5 9 (-144033957277021) true).map Grid.toRows)
private def box27516_8_gram2_right : Option (Grid 12) := box27516_8_gram2_rightRows.map Grid.ofRows
private theorem box27516_8_gram2_right_eq : splitChild? row27516Orientation.signs box27516_8_gram2_run0 0 0 5 9 (-144033957277021) true = box27516_8_gram2_right := by decide +kernel

private def box27516_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram2_left.bind (run row27516Orientation.signs 32 0xb4a6b496a47696b5ba95a67465747654a6b365b375a3a493a9835491539196417341a470714061209510a39891a5ba95639471946094a493a983a083706280915091a051903176409510a6b9a39891a5ba95a195609491848493a983504140319510a39843959654a95354915091))).map Grid.toRows)
private def box27516_8_gram3_run0 : Option (Grid 12) := box27516_8_gram3_run0Rows.map Grid.ofRows
private theorem box27516_8_gram3_run0_eq : (box27516_8_gram2_left.bind (run row27516Orientation.signs 32 0xb4a6b496a47696b5ba95a67465747654a6b365b375a3a493a9835491539196417341a470714061209510a39891a5ba95639471946094a493a983a083706280915091a051903176409510a6b9a39891a5ba95a195609491848493a983504140319510a39843959654a95354915091)) = box27516_8_gram3_run0 := by decide +kernel

private def box27516_8_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram3_run0.bind (run row27516Orientation.signs 23 0xb4a6b496a47696b5ba95a67465747654a6b365b375a3a493a9835491539196417341a470714061209510a39891a5))).map Grid.toRows)
private def box27516_8_gram3_run32 : Option (Grid 12) := box27516_8_gram3_run32Rows.map Grid.ofRows
private theorem box27516_8_gram3_run32_eq : (box27516_8_gram3_run0.bind (run row27516Orientation.signs 23 0xb4a6b496a47696b5ba95a67465747654a6b365b375a3a493a9835491539196417341a470714061209510a39891a5)) = box27516_8_gram3_run32 := by decide +kernel

private theorem box27516_8_gram3_run : box27516_8_gram2_left.bind (run row27516Orientation.signs 55 0xb4a6b496a47696b5ba95a67465747654a6b365b375a3a493a9835491539196417341a470714061209510a39891a5ba95639471946094a493a983a083706280915091a051903176409510a6b9a39891a5ba95a195609491848493a983504140319510a39843959654a95354915091) = box27516_8_gram3_run32 :=
  run_from_eq row27516Orientation.signs 32 23 0xb4a6b496a47696b5ba95a67465747654a6b365b375a3a493a9835491539196417341a470714061209510a39891a5ba95639471946094a493a983a083706280915091a051903176409510a6b9a39891a5ba95a195609491848493a983504140319510a39843959654a95354915091 box27516_8_gram3_run0_eq (box27516_8_gram3_run32_eq)

def box27516_8_gram3 : Tree 12 := .close 55 0xb4a6b496a47696b5ba95a67465747654a6b365b375a3a493a9835491539196417341a470714061209510a39891a5ba95639471946094a493a983a083706280915091a051903176409510a6b9a39891a5ba95a195609491848493a983504140319510a39843959654a95354915091
private theorem box27516_8_gram3_checked : box27516_8_gram3.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box27516_8_gram3_run (by decide +kernel)

private def box27516_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram2_right.bind (run row27516Orientation.signs 1 0x65b9))).map Grid.toRows)
private def box27516_8_gram4_run0 : Option (Grid 12) := box27516_8_gram4_run0Rows.map Grid.ofRows
private theorem box27516_8_gram4_run0_eq : (box27516_8_gram2_right.bind (run row27516Orientation.signs 1 0x65b9)) = box27516_8_gram4_run0 := by decide +kernel

private theorem box27516_8_gram4_run : box27516_8_gram2_right.bind (run row27516Orientation.signs 1 0x65b9) = box27516_8_gram4_run0 :=
  box27516_8_gram4_run0_eq

private def box27516_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram4_run0 0 0 1 9 (74538316972770) false).map Grid.toRows)
private def box27516_8_gram4_left : Option (Grid 12) := box27516_8_gram4_leftRows.map Grid.ofRows
private theorem box27516_8_gram4_left_eq : splitChild? row27516Orientation.signs box27516_8_gram4_run0 0 0 1 9 (74538316972770) false = box27516_8_gram4_left := by decide +kernel

private def box27516_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram4_run0 0 0 1 9 (74538316972770) true).map Grid.toRows)
private def box27516_8_gram4_right : Option (Grid 12) := box27516_8_gram4_rightRows.map Grid.ofRows
private theorem box27516_8_gram4_right_eq : splitChild? row27516Orientation.signs box27516_8_gram4_run0 0 0 1 9 (74538316972770) true = box27516_8_gram4_right := by decide +kernel

private def box27516_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram4_left.bind (run row27516Orientation.signs 32 0x75a885a787a575b3b763b7538561536187417341862163217190974021306120321075a873a885a76094918465b37563b7627062769185615361b26182613261874196417341862171902190974092306120321073a86394609465b38493706286917691926196414031719021909270827097409230612032106394609470627691439180918741964171902160612081947194609491848493706276914391409196419041))).map Grid.toRows)
private def box27516_8_gram5_run0 : Option (Grid 12) := box27516_8_gram5_run0Rows.map Grid.ofRows
private theorem box27516_8_gram5_run0_eq : (box27516_8_gram4_left.bind (run row27516Orientation.signs 32 0x75a885a787a575b3b763b7538561536187417341862163217190974021306120321075a873a885a76094918465b37563b7627062769185615361b26182613261874196417341862171902190974092306120321073a86394609465b38493706286917691926196414031719021909270827097409230612032106394609470627691439180918741964171902160612081947194609491848493706276914391409196419041)) = box27516_8_gram5_run0 := by decide +kernel

private def box27516_8_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram5_run0.bind (run row27516Orientation.signs 32 0x75a885a787a575b3b763b7538561536187417341862163217190974021306120321075a873a885a76094918465b37563b7627062769185615361b26182613261874196417341862171902190974092306120321073a86394609465b384937062869176919261))).map Grid.toRows)
private def box27516_8_gram5_run32 : Option (Grid 12) := box27516_8_gram5_run32Rows.map Grid.ofRows
private theorem box27516_8_gram5_run32_eq : (box27516_8_gram5_run0.bind (run row27516Orientation.signs 32 0x75a885a787a575b3b763b7538561536187417341862163217190974021306120321075a873a885a76094918465b37563b7627062769185615361b26182613261874196417341862171902190974092306120321073a86394609465b384937062869176919261)) = box27516_8_gram5_run32 := by decide +kernel

private def box27516_8_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram5_run32.bind (run row27516Orientation.signs 19 0x75a885a787a575b3b763b7538561536187417341862163217190974021306120321075a873a8))).map Grid.toRows)
private def box27516_8_gram5_run64 : Option (Grid 12) := box27516_8_gram5_run64Rows.map Grid.ofRows
private theorem box27516_8_gram5_run64_eq : (box27516_8_gram5_run32.bind (run row27516Orientation.signs 19 0x75a885a787a575b3b763b7538561536187417341862163217190974021306120321075a873a8)) = box27516_8_gram5_run64 := by decide +kernel

private theorem box27516_8_gram5_run : box27516_8_gram4_left.bind (run row27516Orientation.signs 83 0x75a885a787a575b3b763b7538561536187417341862163217190974021306120321075a873a885a76094918465b37563b7627062769185615361b26182613261874196417341862171902190974092306120321073a86394609465b38493706286917691926196414031719021909270827097409230612032106394609470627691439180918741964171902160612081947194609491848493706276914391409196419041) = box27516_8_gram5_run64 :=
  run_from_eq row27516Orientation.signs 32 51 0x75a885a787a575b3b763b7538561536187417341862163217190974021306120321075a873a885a76094918465b37563b7627062769185615361b26182613261874196417341862171902190974092306120321073a86394609465b38493706286917691926196414031719021909270827097409230612032106394609470627691439180918741964171902160612081947194609491848493706276914391409196419041 box27516_8_gram5_run0_eq (run_from_eq row27516Orientation.signs 32 19 0x75a885a787a575b3b763b7538561536187417341862163217190974021306120321075a873a885a76094918465b37563b7627062769185615361b26182613261874196417341862171902190974092306120321073a86394609465b384937062869176919261 box27516_8_gram5_run32_eq (box27516_8_gram5_run64_eq))

def box27516_8_gram5 : Tree 12 := .close 83 0x75a885a787a575b3b763b7538561536187417341862163217190974021306120321075a873a885a76094918465b37563b7627062769185615361b26182613261874196417341862171902190974092306120321073a86394609465b38493706286917691926196414031719021909270827097409230612032106394609470627691439180918741964171902160612081947194609491848493706276914391409196419041
private theorem box27516_8_gram5_checked : box27516_8_gram5.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box27516_8_gram5_run (by decide +kernel)

private def box27516_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram4_right.bind (run row27516Orientation.signs 5 0x70627691609496419031))).map Grid.toRows)
private def box27516_8_gram6_run0 : Option (Grid 12) := box27516_8_gram6_run0Rows.map Grid.ofRows
private theorem box27516_8_gram6_run0_eq : (box27516_8_gram4_right.bind (run row27516Orientation.signs 5 0x70627691609496419031)) = box27516_8_gram6_run0 := by decide +kernel

private theorem box27516_8_gram6_run : box27516_8_gram4_right.bind (run row27516Orientation.signs 5 0x70627691609496419031) = box27516_8_gram6_run0 :=
  box27516_8_gram6_run0_eq

private def box27516_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram6_run0 0 0 5 9 (-124156365576631) false).map Grid.toRows)
private def box27516_8_gram6_left : Option (Grid 12) := box27516_8_gram6_leftRows.map Grid.ofRows
private theorem box27516_8_gram6_left_eq : splitChild? row27516Orientation.signs box27516_8_gram6_run0 0 0 5 9 (-124156365576631) false = box27516_8_gram6_left := by decide +kernel

private def box27516_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram6_run0 0 0 5 9 (-124156365576631) true).map Grid.toRows)
private def box27516_8_gram6_right : Option (Grid 12) := box27516_8_gram6_rightRows.map Grid.ofRows
private theorem box27516_8_gram6_right_eq : splitChild? row27516Orientation.signs box27516_8_gram6_run0 0 0 5 9 (-124156365576631) true = box27516_8_gram6_right := by decide +kernel

private def box27516_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram6_left.bind (run row27516Orientation.signs 10 0xa398a983706276917190a39860949654a9535491))).map Grid.toRows)
private def box27516_8_gram7_run0 : Option (Grid 12) := box27516_8_gram7_run0Rows.map Grid.ofRows
private theorem box27516_8_gram7_run0_eq : (box27516_8_gram6_left.bind (run row27516Orientation.signs 10 0xa398a983706276917190a39860949654a9535491)) = box27516_8_gram7_run0 := by decide +kernel

private theorem box27516_8_gram7_run : box27516_8_gram6_left.bind (run row27516Orientation.signs 10 0xa398a983706276917190a39860949654a9535491) = box27516_8_gram7_run0 :=
  box27516_8_gram7_run0_eq

private def box27516_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram7_run0 0 0 1 9 (85997858460761) false).map Grid.toRows)
private def box27516_8_gram7_left : Option (Grid 12) := box27516_8_gram7_leftRows.map Grid.ofRows
private theorem box27516_8_gram7_left_eq : splitChild? row27516Orientation.signs box27516_8_gram7_run0 0 0 1 9 (85997858460761) false = box27516_8_gram7_left := by decide +kernel

private def box27516_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram7_run0 0 0 1 9 (85997858460761) true).map Grid.toRows)
private def box27516_8_gram7_right : Option (Grid 12) := box27516_8_gram7_rightRows.map Grid.ofRows
private theorem box27516_8_gram7_right_eq : splitChild? row27516Orientation.signs box27516_8_gram7_run0 0 0 1 9 (85997858460761) true = box27516_8_gram7_right := by decide +kernel

private def box27516_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram7_left.bind (run row27516Orientation.signs 32 0x93a8a3b7ba95b7a3a983ba73b76373417190a97073a8a398ba956394a98370627691874196417190a970a39860946174b764a0548193a983a083b453706276915491439180915091964190317190))).map Grid.toRows)
private def box27516_8_gram8_run0 : Option (Grid 12) := box27516_8_gram8_run0Rows.map Grid.ofRows
private theorem box27516_8_gram8_run0_eq : (box27516_8_gram7_left.bind (run row27516Orientation.signs 32 0x93a8a3b7ba95b7a3a983ba73b76373417190a97073a8a398ba956394a98370627691874196417190a970a39860946174b764a0548193a983a083b453706276915491439180915091964190317190)) = box27516_8_gram8_run0 := by decide +kernel

private def box27516_8_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram8_run0.bind (run row27516Orientation.signs 7 0x93a8a3b7ba95b7a3a983ba73b763))).map Grid.toRows)
private def box27516_8_gram8_run32 : Option (Grid 12) := box27516_8_gram8_run32Rows.map Grid.ofRows
private theorem box27516_8_gram8_run32_eq : (box27516_8_gram8_run0.bind (run row27516Orientation.signs 7 0x93a8a3b7ba95b7a3a983ba73b763)) = box27516_8_gram8_run32 := by decide +kernel

private theorem box27516_8_gram8_run : box27516_8_gram7_left.bind (run row27516Orientation.signs 39 0x93a8a3b7ba95b7a3a983ba73b76373417190a97073a8a398ba956394a98370627691874196417190a970a39860946174b764a0548193a983a083b453706276915491439180915091964190317190) = box27516_8_gram8_run32 :=
  run_from_eq row27516Orientation.signs 32 7 0x93a8a3b7ba95b7a3a983ba73b76373417190a97073a8a398ba956394a98370627691874196417190a970a39860946174b764a0548193a983a083b453706276915491439180915091964190317190 box27516_8_gram8_run0_eq (box27516_8_gram8_run32_eq)

def box27516_8_gram8 : Tree 12 := .close 39 0x93a8a3b7ba95b7a3a983ba73b76373417190a97073a8a398ba956394a98370627691874196417190a970a39860946174b764a0548193a983a083b453706276915491439180915091964190317190
private theorem box27516_8_gram8_checked : box27516_8_gram8.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box27516_8_gram8_run (by decide +kernel)

private def box27516_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram7_right.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_8_gram9_run0 : Option (Grid 12) := box27516_8_gram9_run0Rows.map Grid.ofRows
private theorem box27516_8_gram9_run0_eq : (box27516_8_gram7_right.bind (run row27516Orientation.signs 1 0x9051)) = box27516_8_gram9_run0 := by decide +kernel

private theorem box27516_8_gram9_run : box27516_8_gram7_right.bind (run row27516Orientation.signs 1 0x9051) = box27516_8_gram9_run0 :=
  box27516_8_gram9_run0_eq

def box27516_8_gram9 : Tree 12 := .close 1 0x9051
private theorem box27516_8_gram9_checked : box27516_8_gram9.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box27516_8_gram9_run (by decide +kernel)

def box27516_8_gram7 : Tree 12 := .split 10 0xa398a983706276917190a39860949654a9535491 1 9 (85997858460761) box27516_8_gram8 box27516_8_gram9
private theorem box27516_8_gram7_checked : box27516_8_gram7.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box27516_8_gram7_run box27516_8_gram7_left_eq box27516_8_gram7_right_eq box27516_8_gram8_checked box27516_8_gram9_checked

private def box27516_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram6_right.bind (run row27516Orientation.signs 3 0x86b9b8958593))).map Grid.toRows)
private def box27516_8_gram10_run0 : Option (Grid 12) := box27516_8_gram10_run0Rows.map Grid.ofRows
private theorem box27516_8_gram10_run0_eq : (box27516_8_gram6_right.bind (run row27516Orientation.signs 3 0x86b9b8958593)) = box27516_8_gram10_run0 := by decide +kernel

private theorem box27516_8_gram10_run : box27516_8_gram6_right.bind (run row27516Orientation.signs 3 0x86b9b8958593) = box27516_8_gram10_run0 :=
  box27516_8_gram10_run0_eq

private def box27516_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram10_run0 0 0 1 9 (85997858460761) false).map Grid.toRows)
private def box27516_8_gram10_left : Option (Grid 12) := box27516_8_gram10_leftRows.map Grid.ofRows
private theorem box27516_8_gram10_left_eq : splitChild? row27516Orientation.signs box27516_8_gram10_run0 0 0 1 9 (85997858460761) false = box27516_8_gram10_left := by decide +kernel

private def box27516_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram10_run0 0 0 1 9 (85997858460761) true).map Grid.toRows)
private def box27516_8_gram10_right : Option (Grid 12) := box27516_8_gram10_rightRows.map Grid.ofRows
private theorem box27516_8_gram10_right_eq : splitChild? row27516Orientation.signs box27516_8_gram10_run0 0 0 1 9 (85997858460761) true = box27516_8_gram10_right := by decide +kernel

private def box27516_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram10_left.bind (run row27516Orientation.signs 32 0x7465657476b375b365b3b7a375a354a3ba73b76376536352b791526173a02190a4705210321073a8a3985097ba9565b375a3a983a073706276919281826187419231862171902190a970974092306120321073a8a39863946094a983a073706276919281826187419641864171902190a97092709740923061203210a3986094a983a0737062869176919641734171902190a9709270974092306120321073a8a398609470627691874196417190a9708270216060946174a054706276918491874196414031a4907190612071946094a0548193a0837062769154914391809150914091964190317190))).map Grid.toRows)
private def box27516_8_gram11_run0 : Option (Grid 12) := box27516_8_gram11_run0Rows.map Grid.ofRows
private theorem box27516_8_gram11_run0_eq : (box27516_8_gram10_left.bind (run row27516Orientation.signs 32 0x7465657476b375b365b3b7a375a354a3ba73b76376536352b791526173a02190a4705210321073a8a3985097ba9565b375a3a983a073706276919281826187419231862171902190a970974092306120321073a8a39863946094a983a073706276919281826187419641864171902190a97092709740923061203210a3986094a983a0737062869176919641734171902190a9709270974092306120321073a8a398609470627691874196417190a9708270216060946174a054706276918491874196414031a4907190612071946094a0548193a0837062769154914391809150914091964190317190)) = box27516_8_gram11_run0 := by decide +kernel

private def box27516_8_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram11_run0.bind (run row27516Orientation.signs 32 0x7465657476b375b365b3b7a375a354a3ba73b76376536352b791526173a02190a4705210321073a8a3985097ba9565b375a3a983a073706276919281826187419231862171902190a970974092306120321073a8a39863946094a983a073706276919281826187419641864171902190a97092709740923061203210a3986094a983a0737062869176919641734171902190a9709270974092306120321073a8a3986094706276918741))).map Grid.toRows)
private def box27516_8_gram11_run32 : Option (Grid 12) := box27516_8_gram11_run32Rows.map Grid.ofRows
private theorem box27516_8_gram11_run32_eq : (box27516_8_gram11_run0.bind (run row27516Orientation.signs 32 0x7465657476b375b365b3b7a375a354a3ba73b76376536352b791526173a02190a4705210321073a8a3985097ba9565b375a3a983a073706276919281826187419231862171902190a970974092306120321073a8a39863946094a983a073706276919281826187419641864171902190a97092709740923061203210a3986094a983a0737062869176919641734171902190a9709270974092306120321073a8a3986094706276918741)) = box27516_8_gram11_run32 := by decide +kernel

private def box27516_8_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram11_run32.bind (run row27516Orientation.signs 32 0x7465657476b375b365b3b7a375a354a3ba73b76376536352b791526173a02190a4705210321073a8a3985097ba9565b375a3a983a073706276919281826187419231862171902190a970974092306120321073a8a39863946094a983a073706276919281826187419641))).map Grid.toRows)
private def box27516_8_gram11_run64 : Option (Grid 12) := box27516_8_gram11_run64Rows.map Grid.ofRows
private theorem box27516_8_gram11_run64_eq : (box27516_8_gram11_run32.bind (run row27516Orientation.signs 32 0x7465657476b375b365b3b7a375a354a3ba73b76376536352b791526173a02190a4705210321073a8a3985097ba9565b375a3a983a073706276919281826187419231862171902190a970974092306120321073a8a39863946094a983a073706276919281826187419641)) = box27516_8_gram11_run64 := by decide +kernel

private def box27516_8_gram11_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram11_run64.bind (run row27516Orientation.signs 21 0x7465657476b375b365b3b7a375a354a3ba73b76376536352b791526173a02190a4705210321073a8a398))).map Grid.toRows)
private def box27516_8_gram11_run96 : Option (Grid 12) := box27516_8_gram11_run96Rows.map Grid.ofRows
private theorem box27516_8_gram11_run96_eq : (box27516_8_gram11_run64.bind (run row27516Orientation.signs 21 0x7465657476b375b365b3b7a375a354a3ba73b76376536352b791526173a02190a4705210321073a8a398)) = box27516_8_gram11_run96 := by decide +kernel

private theorem box27516_8_gram11_run : box27516_8_gram10_left.bind (run row27516Orientation.signs 117 0x7465657476b375b365b3b7a375a354a3ba73b76376536352b791526173a02190a4705210321073a8a3985097ba9565b375a3a983a073706276919281826187419231862171902190a970974092306120321073a8a39863946094a983a073706276919281826187419641864171902190a97092709740923061203210a3986094a983a0737062869176919641734171902190a9709270974092306120321073a8a398609470627691874196417190a9708270216060946174a054706276918491874196414031a4907190612071946094a0548193a0837062769154914391809150914091964190317190) = box27516_8_gram11_run96 :=
  run_from_eq row27516Orientation.signs 32 85 0x7465657476b375b365b3b7a375a354a3ba73b76376536352b791526173a02190a4705210321073a8a3985097ba9565b375a3a983a073706276919281826187419231862171902190a970974092306120321073a8a39863946094a983a073706276919281826187419641864171902190a97092709740923061203210a3986094a983a0737062869176919641734171902190a9709270974092306120321073a8a398609470627691874196417190a9708270216060946174a054706276918491874196414031a4907190612071946094a0548193a0837062769154914391809150914091964190317190 box27516_8_gram11_run0_eq (run_from_eq row27516Orientation.signs 32 53 0x7465657476b375b365b3b7a375a354a3ba73b76376536352b791526173a02190a4705210321073a8a3985097ba9565b375a3a983a073706276919281826187419231862171902190a970974092306120321073a8a39863946094a983a073706276919281826187419641864171902190a97092709740923061203210a3986094a983a0737062869176919641734171902190a9709270974092306120321073a8a3986094706276918741 box27516_8_gram11_run32_eq (run_from_eq row27516Orientation.signs 32 21 0x7465657476b375b365b3b7a375a354a3ba73b76376536352b791526173a02190a4705210321073a8a3985097ba9565b375a3a983a073706276919281826187419231862171902190a970974092306120321073a8a39863946094a983a073706276919281826187419641 box27516_8_gram11_run64_eq (box27516_8_gram11_run96_eq)))

def box27516_8_gram11 : Tree 12 := .close 117 0x7465657476b375b365b3b7a375a354a3ba73b76376536352b791526173a02190a4705210321073a8a3985097ba9565b375a3a983a073706276919281826187419231862171902190a970974092306120321073a8a39863946094a983a073706276919281826187419641864171902190a97092709740923061203210a3986094a983a0737062869176919641734171902190a9709270974092306120321073a8a398609470627691874196417190a9708270216060946174a054706276918491874196414031a4907190612071946094a0548193a0837062769154914391809150914091964190317190
private theorem box27516_8_gram11_checked : box27516_8_gram11.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box27516_8_gram11_run (by decide +kernel)

private def box27516_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram10_right.bind (run row27516Orientation.signs 32 0xa6b3ba73a673b763a6537653b76263526391b261526132617341634171902160974061205210321065b973a8a398509796b5ba956094657465b375a3a983706276918741964173416341602171902190a97092709740754092306120321073a8a39863946094a983706276918741964171902180a9708270216097406120a398a0986094a054a98370627691874196417190a9706120a3986094706276918491809140317190a9706094a0548193a0837062769154914391809150914091964190317190))).map Grid.toRows)
private def box27516_8_gram12_run0 : Option (Grid 12) := box27516_8_gram12_run0Rows.map Grid.ofRows
private theorem box27516_8_gram12_run0_eq : (box27516_8_gram10_right.bind (run row27516Orientation.signs 32 0xa6b3ba73a673b763a6537653b76263526391b261526132617341634171902160974061205210321065b973a8a398509796b5ba956094657465b375a3a983706276918741964173416341602171902190a97092709740754092306120321073a8a39863946094a983706276918741964171902180a9708270216097406120a398a0986094a054a98370627691874196417190a9706120a3986094706276918491809140317190a9706094a0548193a0837062769154914391809150914091964190317190)) = box27516_8_gram12_run0 := by decide +kernel

private def box27516_8_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram12_run0.bind (run row27516Orientation.signs 32 0xa6b3ba73a673b763a6537653b76263526391b261526132617341634171902160974061205210321065b973a8a398509796b5ba956094657465b375a3a983706276918741964173416341602171902190a97092709740754092306120321073a8a39863946094a983706276918741964171902180a9708270216097406120a398a0986094))).map Grid.toRows)
private def box27516_8_gram12_run32 : Option (Grid 12) := box27516_8_gram12_run32Rows.map Grid.ofRows
private theorem box27516_8_gram12_run32_eq : (box27516_8_gram12_run0.bind (run row27516Orientation.signs 32 0xa6b3ba73a673b763a6537653b76263526391b261526132617341634171902160974061205210321065b973a8a398509796b5ba956094657465b375a3a983706276918741964173416341602171902190a97092709740754092306120321073a8a39863946094a983706276918741964171902180a9708270216097406120a398a0986094)) = box27516_8_gram12_run32 := by decide +kernel

private def box27516_8_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram12_run32.bind (run row27516Orientation.signs 32 0xa6b3ba73a673b763a6537653b76263526391b261526132617341634171902160974061205210321065b973a8a398509796b5ba956094657465b375a3a983706276918741))).map Grid.toRows)
private def box27516_8_gram12_run64 : Option (Grid 12) := box27516_8_gram12_run64Rows.map Grid.ofRows
private theorem box27516_8_gram12_run64_eq : (box27516_8_gram12_run32.bind (run row27516Orientation.signs 32 0xa6b3ba73a673b763a6537653b76263526391b261526132617341634171902160974061205210321065b973a8a398509796b5ba956094657465b375a3a983706276918741)) = box27516_8_gram12_run64 := by decide +kernel

private def box27516_8_gram12_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram12_run64.bind (run row27516Orientation.signs 2 0xa6b3ba73))).map Grid.toRows)
private def box27516_8_gram12_run96 : Option (Grid 12) := box27516_8_gram12_run96Rows.map Grid.ofRows
private theorem box27516_8_gram12_run96_eq : (box27516_8_gram12_run64.bind (run row27516Orientation.signs 2 0xa6b3ba73)) = box27516_8_gram12_run96 := by decide +kernel

private theorem box27516_8_gram12_run : box27516_8_gram10_right.bind (run row27516Orientation.signs 98 0xa6b3ba73a673b763a6537653b76263526391b261526132617341634171902160974061205210321065b973a8a398509796b5ba956094657465b375a3a983706276918741964173416341602171902190a97092709740754092306120321073a8a39863946094a983706276918741964171902180a9708270216097406120a398a0986094a054a98370627691874196417190a9706120a3986094706276918491809140317190a9706094a0548193a0837062769154914391809150914091964190317190) = box27516_8_gram12_run96 :=
  run_from_eq row27516Orientation.signs 32 66 0xa6b3ba73a673b763a6537653b76263526391b261526132617341634171902160974061205210321065b973a8a398509796b5ba956094657465b375a3a983706276918741964173416341602171902190a97092709740754092306120321073a8a39863946094a983706276918741964171902180a9708270216097406120a398a0986094a054a98370627691874196417190a9706120a3986094706276918491809140317190a9706094a0548193a0837062769154914391809150914091964190317190 box27516_8_gram12_run0_eq (run_from_eq row27516Orientation.signs 32 34 0xa6b3ba73a673b763a6537653b76263526391b261526132617341634171902160974061205210321065b973a8a398509796b5ba956094657465b375a3a983706276918741964173416341602171902190a97092709740754092306120321073a8a39863946094a983706276918741964171902180a9708270216097406120a398a0986094 box27516_8_gram12_run32_eq (run_from_eq row27516Orientation.signs 32 2 0xa6b3ba73a673b763a6537653b76263526391b261526132617341634171902160974061205210321065b973a8a398509796b5ba956094657465b375a3a983706276918741 box27516_8_gram12_run64_eq (box27516_8_gram12_run96_eq)))

def box27516_8_gram12 : Tree 12 := .close 98 0xa6b3ba73a673b763a6537653b76263526391b261526132617341634171902160974061205210321065b973a8a398509796b5ba956094657465b375a3a983706276918741964173416341602171902190a97092709740754092306120321073a8a39863946094a983706276918741964171902180a9708270216097406120a398a0986094a054a98370627691874196417190a9706120a3986094706276918491809140317190a9706094a0548193a0837062769154914391809150914091964190317190
private theorem box27516_8_gram12_checked : box27516_8_gram12.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box27516_8_gram12_run (by decide +kernel)

def box27516_8_gram10 : Tree 12 := .split 3 0x86b9b8958593 1 9 (85997858460761) box27516_8_gram11 box27516_8_gram12
private theorem box27516_8_gram10_checked : box27516_8_gram10.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box27516_8_gram10_run box27516_8_gram10_left_eq box27516_8_gram10_right_eq box27516_8_gram11_checked box27516_8_gram12_checked

def box27516_8_gram6 : Tree 12 := .split 5 0x70627691609496419031 5 9 (-124156365576631) box27516_8_gram7 box27516_8_gram10
private theorem box27516_8_gram6_checked : box27516_8_gram6.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box27516_8_gram6_run box27516_8_gram6_left_eq box27516_8_gram6_right_eq box27516_8_gram7_checked box27516_8_gram10_checked

def box27516_8_gram4 : Tree 12 := .split 1 0x65b9 1 9 (74538316972770) box27516_8_gram5 box27516_8_gram6
private theorem box27516_8_gram4_checked : box27516_8_gram4.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box27516_8_gram4_run box27516_8_gram4_left_eq box27516_8_gram4_right_eq box27516_8_gram5_checked box27516_8_gram6_checked

def box27516_8_gram2 : Tree 12 := .split 2 0x60919641 5 9 (-144033957277021) box27516_8_gram3 box27516_8_gram4
private theorem box27516_8_gram2_checked : box27516_8_gram2.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box27516_8_gram2_run box27516_8_gram2_left_eq box27516_8_gram2_right_eq box27516_8_gram3_checked box27516_8_gram4_checked

private theorem box27516_8_gram13_run : box27516_8_gram1_right.bind (run row27516Orientation.signs 0 0x0) = box27516_8_gram1_right :=
  run_from_zero row27516Orientation.signs 0 box27516_8_gram1_right

private def box27516_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram1_right 0 0 1 9 (120376482924734) false).map Grid.toRows)
private def box27516_8_gram13_left : Option (Grid 12) := box27516_8_gram13_leftRows.map Grid.ofRows
private theorem box27516_8_gram13_left_eq : splitChild? row27516Orientation.signs box27516_8_gram1_right 0 0 1 9 (120376482924734) false = box27516_8_gram13_left := by decide +kernel

private def box27516_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram1_right 0 0 1 9 (120376482924734) true).map Grid.toRows)
private def box27516_8_gram13_right : Option (Grid 12) := box27516_8_gram13_rightRows.map Grid.ofRows
private theorem box27516_8_gram13_right_eq : splitChild? row27516Orientation.signs box27516_8_gram1_right 0 0 1 9 (120376482924734) true = box27516_8_gram13_right := by decide +kernel

private def box27516_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram13_left.bind (run row27516Orientation.signs 9 0x216040316094965481935491439150919031))).map Grid.toRows)
private def box27516_8_gram14_run0 : Option (Grid 12) := box27516_8_gram14_run0Rows.map Grid.ofRows
private theorem box27516_8_gram14_run0_eq : (box27516_8_gram13_left.bind (run row27516Orientation.signs 9 0x216040316094965481935491439150919031)) = box27516_8_gram14_run0 := by decide +kernel

private theorem box27516_8_gram14_run : box27516_8_gram13_left.bind (run row27516Orientation.signs 9 0x216040316094965481935491439150919031) = box27516_8_gram14_run0 :=
  box27516_8_gram14_run0_eq

private def box27516_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram14_run0 0 0 5 9 (-120816872045169) false).map Grid.toRows)
private def box27516_8_gram14_left : Option (Grid 12) := box27516_8_gram14_leftRows.map Grid.ofRows
private theorem box27516_8_gram14_left_eq : splitChild? row27516Orientation.signs box27516_8_gram14_run0 0 0 5 9 (-120816872045169) false = box27516_8_gram14_left := by decide +kernel

private def box27516_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram14_run0 0 0 5 9 (-120816872045169) true).map Grid.toRows)
private def box27516_8_gram14_right : Option (Grid 12) := box27516_8_gram14_rightRows.map Grid.ofRows
private theorem box27516_8_gram14_right_eq : splitChild? row27516Orientation.signs box27516_8_gram14_run0 0 0 5 9 (-120816872045169) true = box27516_8_gram14_right := by decide +kernel

private def box27516_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram14_left.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_8_gram15_run0 : Option (Grid 12) := box27516_8_gram15_run0Rows.map Grid.ofRows
private theorem box27516_8_gram15_run0_eq : (box27516_8_gram14_left.bind (run row27516Orientation.signs 1 0x9051)) = box27516_8_gram15_run0 := by decide +kernel

private theorem box27516_8_gram15_run : box27516_8_gram14_left.bind (run row27516Orientation.signs 1 0x9051) = box27516_8_gram15_run0 :=
  box27516_8_gram15_run0_eq

def box27516_8_gram15 : Tree 12 := .close 1 0x9051
private theorem box27516_8_gram15_checked : box27516_8_gram15.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram14_left = true :=
  Tree.checkToFrom_close_eq box27516_8_gram15_run (by decide +kernel)

private def box27516_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram14_right.bind (run row27516Orientation.signs 2 0xb095b195))).map Grid.toRows)
private def box27516_8_gram16_run0 : Option (Grid 12) := box27516_8_gram16_run0Rows.map Grid.ofRows
private theorem box27516_8_gram16_run0_eq : (box27516_8_gram14_right.bind (run row27516Orientation.signs 2 0xb095b195)) = box27516_8_gram16_run0 := by decide +kernel

private theorem box27516_8_gram16_run : box27516_8_gram14_right.bind (run row27516Orientation.signs 2 0xb095b195) = box27516_8_gram16_run0 :=
  box27516_8_gram16_run0_eq

private def box27516_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram16_run0 0 0 1 9 (108916941436743) false).map Grid.toRows)
private def box27516_8_gram16_left : Option (Grid 12) := box27516_8_gram16_leftRows.map Grid.ofRows
private theorem box27516_8_gram16_left_eq : splitChild? row27516Orientation.signs box27516_8_gram16_run0 0 0 1 9 (108916941436743) false = box27516_8_gram16_left := by decide +kernel

private def box27516_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram16_run0 0 0 1 9 (108916941436743) true).map Grid.toRows)
private def box27516_8_gram16_right : Option (Grid 12) := box27516_8_gram16_rightRows.map Grid.ofRows
private theorem box27516_8_gram16_right_eq : splitChild? row27516Orientation.signs box27516_8_gram16_run0 0 0 1 9 (108916941436743) true = box27516_8_gram16_right := by decide +kernel

private def box27516_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram16_left.bind (run row27516Orientation.signs 32 0xb0616021219092406120b09792b6b7956094b7539672b76270627642b2619231423121909740754092306120321075a842b66094927470627642b4818741964173417190428021808270b7409740874082306120321042b6b895609470627691859184918091b481403171902160b210b895b0957194b0946094965484938193b4537062b8917691859154914391509190317190))).map Grid.toRows)
private def box27516_8_gram17_run0 : Option (Grid 12) := box27516_8_gram17_run0Rows.map Grid.ofRows
private theorem box27516_8_gram17_run0_eq : (box27516_8_gram16_left.bind (run row27516Orientation.signs 32 0xb0616021219092406120b09792b6b7956094b7539672b76270627642b2619231423121909740754092306120321075a842b66094927470627642b4818741964173417190428021808270b7409740874082306120321042b6b895609470627691859184918091b481403171902160b210b895b0957194b0946094965484938193b4537062b8917691859154914391509190317190)) = box27516_8_gram17_run0 := by decide +kernel

private def box27516_8_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram17_run0.bind (run row27516Orientation.signs 32 0xb0616021219092406120b09792b6b7956094b7539672b76270627642b2619231423121909740754092306120321075a842b66094927470627642b4818741964173417190428021808270b7409740874082306120))).map Grid.toRows)
private def box27516_8_gram17_run32 : Option (Grid 12) := box27516_8_gram17_run32Rows.map Grid.ofRows
private theorem box27516_8_gram17_run32_eq : (box27516_8_gram17_run0.bind (run row27516Orientation.signs 32 0xb0616021219092406120b09792b6b7956094b7539672b76270627642b2619231423121909740754092306120321075a842b66094927470627642b4818741964173417190428021808270b7409740874082306120)) = box27516_8_gram17_run32 := by decide +kernel

private def box27516_8_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram17_run32.bind (run row27516Orientation.signs 10 0xb0616021219092406120b09792b6b7956094b753))).map Grid.toRows)
private def box27516_8_gram17_run64 : Option (Grid 12) := box27516_8_gram17_run64Rows.map Grid.ofRows
private theorem box27516_8_gram17_run64_eq : (box27516_8_gram17_run32.bind (run row27516Orientation.signs 10 0xb0616021219092406120b09792b6b7956094b753)) = box27516_8_gram17_run64 := by decide +kernel

private theorem box27516_8_gram17_run : box27516_8_gram16_left.bind (run row27516Orientation.signs 74 0xb0616021219092406120b09792b6b7956094b7539672b76270627642b2619231423121909740754092306120321075a842b66094927470627642b4818741964173417190428021808270b7409740874082306120321042b6b895609470627691859184918091b481403171902160b210b895b0957194b0946094965484938193b4537062b8917691859154914391509190317190) = box27516_8_gram17_run64 :=
  run_from_eq row27516Orientation.signs 32 42 0xb0616021219092406120b09792b6b7956094b7539672b76270627642b2619231423121909740754092306120321075a842b66094927470627642b4818741964173417190428021808270b7409740874082306120321042b6b895609470627691859184918091b481403171902160b210b895b0957194b0946094965484938193b4537062b8917691859154914391509190317190 box27516_8_gram17_run0_eq (run_from_eq row27516Orientation.signs 32 10 0xb0616021219092406120b09792b6b7956094b7539672b76270627642b2619231423121909740754092306120321075a842b66094927470627642b4818741964173417190428021808270b7409740874082306120 box27516_8_gram17_run32_eq (box27516_8_gram17_run64_eq))

def box27516_8_gram17 : Tree 12 := .close 74 0xb0616021219092406120b09792b6b7956094b7539672b76270627642b2619231423121909740754092306120321075a842b66094927470627642b4818741964173417190428021808270b7409740874082306120321042b6b895609470627691859184918091b481403171902160b210b895b0957194b0946094965484938193b4537062b8917691859154914391509190317190
private theorem box27516_8_gram17_checked : box27516_8_gram17.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram16_left = true :=
  Tree.checkToFrom_close_eq box27516_8_gram17_run (by decide +kernel)

private def box27516_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram16_right.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_8_gram18_run0 : Option (Grid 12) := box27516_8_gram18_run0Rows.map Grid.ofRows
private theorem box27516_8_gram18_run0_eq : (box27516_8_gram16_right.bind (run row27516Orientation.signs 1 0x9051)) = box27516_8_gram18_run0 := by decide +kernel

private theorem box27516_8_gram18_run : box27516_8_gram16_right.bind (run row27516Orientation.signs 1 0x9051) = box27516_8_gram18_run0 :=
  box27516_8_gram18_run0_eq

def box27516_8_gram18 : Tree 12 := .close 1 0x9051
private theorem box27516_8_gram18_checked : box27516_8_gram18.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram16_right = true :=
  Tree.checkToFrom_close_eq box27516_8_gram18_run (by decide +kernel)

def box27516_8_gram16 : Tree 12 := .split 2 0xb095b195 1 9 (108916941436743) box27516_8_gram17 box27516_8_gram18
private theorem box27516_8_gram16_checked : box27516_8_gram16.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram14_right = true :=
  Tree.checkToFrom_split_eq box27516_8_gram16_run box27516_8_gram16_left_eq box27516_8_gram16_right_eq box27516_8_gram17_checked box27516_8_gram18_checked

def box27516_8_gram14 : Tree 12 := .split 9 0x216040316094965481935491439150919031 5 9 (-120816872045169) box27516_8_gram15 box27516_8_gram16
private theorem box27516_8_gram14_checked : box27516_8_gram14.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram13_left = true :=
  Tree.checkToFrom_split_eq box27516_8_gram14_run box27516_8_gram14_left_eq box27516_8_gram14_right_eq box27516_8_gram15_checked box27516_8_gram16_checked

private def box27516_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram13_right.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_8_gram19_run0 : Option (Grid 12) := box27516_8_gram19_run0Rows.map Grid.ofRows
private theorem box27516_8_gram19_run0_eq : (box27516_8_gram13_right.bind (run row27516Orientation.signs 1 0x9051)) = box27516_8_gram19_run0 := by decide +kernel

private theorem box27516_8_gram19_run : box27516_8_gram13_right.bind (run row27516Orientation.signs 1 0x9051) = box27516_8_gram19_run0 :=
  box27516_8_gram19_run0_eq

def box27516_8_gram19 : Tree 12 := .close 1 0x9051
private theorem box27516_8_gram19_checked : box27516_8_gram19.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box27516_8_gram19_run (by decide +kernel)

def box27516_8_gram13 : Tree 12 := .split 0 0x0 1 9 (120376482924734) box27516_8_gram14 box27516_8_gram19
private theorem box27516_8_gram13_checked : box27516_8_gram13.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box27516_8_gram13_run box27516_8_gram13_left_eq box27516_8_gram13_right_eq box27516_8_gram14_checked box27516_8_gram19_checked

def box27516_8_gram1 : Tree 12 := .split 0 0x0 1 9 (97457399948752) box27516_8_gram2 box27516_8_gram13
theorem box27516_8_gram1_checked : box27516_8_gram1.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box27516_8_gram1_run box27516_8_gram1_left_eq box27516_8_gram1_right_eq box27516_8_gram2_checked box27516_8_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
