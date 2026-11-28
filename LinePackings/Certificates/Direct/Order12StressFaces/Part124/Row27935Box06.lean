module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27935Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27935Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27935 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27935_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27935Pattern row27935Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box27935_6_start : Option (Grid 12) := box27935_6_startRows.map Grid.ofRows
private theorem box27935_6_start_eq : (some (angleStart row27935Pattern row27935Cuts (208959985835573, 209329421742506))) = box27935_6_start := by decide +kernel

private def box27935_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_6_start.bind (run row27935Orientation.signs 6 0x75b3739873b992b7b0935481))).map Grid.toRows)
private def box27935_6_gram0_run0 : Option (Grid 12) := box27935_6_gram0_run0Rows.map Grid.ofRows
private theorem box27935_6_gram0_run0_eq : (box27935_6_start.bind (run row27935Orientation.signs 6 0x75b3739873b992b7b0935481)) = box27935_6_gram0_run0 := by decide +kernel

private theorem box27935_6_gram0_run : box27935_6_start.bind (run row27935Orientation.signs 6 0x75b3739873b992b7b0935481) = box27935_6_gram0_run0 :=
  box27935_6_gram0_run0_eq

private def box27935_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27935Orientation.signs box27935_6_gram0_run0 0 0 1 7 (-107156586100006) false).map Grid.toRows)
private def box27935_6_gram0_left : Option (Grid 12) := box27935_6_gram0_leftRows.map Grid.ofRows
private theorem box27935_6_gram0_left_eq : splitChild? row27935Orientation.signs box27935_6_gram0_run0 0 0 1 7 (-107156586100006) false = box27935_6_gram0_left := by decide +kernel

private def box27935_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27935Orientation.signs box27935_6_gram0_run0 0 0 1 7 (-107156586100006) true).map Grid.toRows)
private def box27935_6_gram0_right : Option (Grid 12) := box27935_6_gram0_rightRows.map Grid.ofRows
private theorem box27935_6_gram0_right_eq : splitChild? row27935Orientation.signs box27935_6_gram0_run0 0 0 1 7 (-107156586100006) true = box27935_6_gram0_right := by decide +kernel

private def box27935_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_6_gram0_left.bind (run row27935Orientation.signs 5 0x21979175827332717531))).map Grid.toRows)
private def box27935_6_gram1_run0 : Option (Grid 12) := box27935_6_gram1_run0Rows.map Grid.ofRows
private theorem box27935_6_gram1_run0_eq : (box27935_6_gram0_left.bind (run row27935Orientation.signs 5 0x21979175827332717531)) = box27935_6_gram1_run0 := by decide +kernel

private theorem box27935_6_gram1_run : box27935_6_gram0_left.bind (run row27935Orientation.signs 5 0x21979175827332717531) = box27935_6_gram1_run0 :=
  box27935_6_gram1_run0_eq

private def box27935_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27935Orientation.signs box27935_6_gram1_run0 0 0 1 7 (-131346217433610) false).map Grid.toRows)
private def box27935_6_gram1_left : Option (Grid 12) := box27935_6_gram1_leftRows.map Grid.ofRows
private theorem box27935_6_gram1_left_eq : splitChild? row27935Orientation.signs box27935_6_gram1_run0 0 0 1 7 (-131346217433610) false = box27935_6_gram1_left := by decide +kernel

private def box27935_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27935Orientation.signs box27935_6_gram1_run0 0 0 1 7 (-131346217433610) true).map Grid.toRows)
private def box27935_6_gram1_right : Option (Grid 12) := box27935_6_gram1_rightRows.map Grid.ofRows
private theorem box27935_6_gram1_right_eq : splitChild? row27935Orientation.signs box27935_6_gram1_run0 0 0 1 7 (-131346217433610) true = box27935_6_gram1_right := by decide +kernel

private def box27935_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_6_gram1_left.bind (run row27935Orientation.signs 1 0x7531))).map Grid.toRows)
private def box27935_6_gram2_run0 : Option (Grid 12) := box27935_6_gram2_run0Rows.map Grid.ofRows
private theorem box27935_6_gram2_run0_eq : (box27935_6_gram1_left.bind (run row27935Orientation.signs 1 0x7531)) = box27935_6_gram2_run0 := by decide +kernel

private theorem box27935_6_gram2_run : box27935_6_gram1_left.bind (run row27935Orientation.signs 1 0x7531) = box27935_6_gram2_run0 :=
  box27935_6_gram2_run0_eq

def box27935_6_gram2 : Tree 12 := .close 1 0x7531
private theorem box27935_6_gram2_checked : box27935_6_gram2.checkToFrom row27935Orientation.signs (fun _ => false) box27935_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box27935_6_gram2_run (by decide +kernel)

private def box27935_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_6_gram1_right.bind (run row27935Orientation.signs 32 0x537252a6a2912190a265a584a1749273a7913210528752a68475a584a184a17485b375b3a791a2915471537121908475a18485b375b3927390735481547153717051321082978197847585b375b39273917381735073547153717031))).map Grid.toRows)
private def box27935_6_gram3_run0 : Option (Grid 12) := box27935_6_gram3_run0Rows.map Grid.ofRows
private theorem box27935_6_gram3_run0_eq : (box27935_6_gram1_right.bind (run row27935Orientation.signs 32 0x537252a6a2912190a265a584a1749273a7913210528752a68475a584a184a17485b375b3a791a2915471537121908475a18485b375b3927390735481547153717051321082978197847585b375b39273917381735073547153717031)) = box27935_6_gram3_run0 := by decide +kernel

private def box27935_6_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_6_gram3_run0.bind (run row27935Orientation.signs 14 0x537252a6a2912190a265a584a1749273a7913210528752a68475a584))).map Grid.toRows)
private def box27935_6_gram3_run32 : Option (Grid 12) := box27935_6_gram3_run32Rows.map Grid.ofRows
private theorem box27935_6_gram3_run32_eq : (box27935_6_gram3_run0.bind (run row27935Orientation.signs 14 0x537252a6a2912190a265a584a1749273a7913210528752a68475a584)) = box27935_6_gram3_run32 := by decide +kernel

private theorem box27935_6_gram3_run : box27935_6_gram1_right.bind (run row27935Orientation.signs 46 0x537252a6a2912190a265a584a1749273a7913210528752a68475a584a184a17485b375b3a791a2915471537121908475a18485b375b3927390735481547153717051321082978197847585b375b39273917381735073547153717031) = box27935_6_gram3_run32 :=
  run_from_eq row27935Orientation.signs 32 14 0x537252a6a2912190a265a584a1749273a7913210528752a68475a584a184a17485b375b3a791a2915471537121908475a18485b375b3927390735481547153717051321082978197847585b375b39273917381735073547153717031 box27935_6_gram3_run0_eq (box27935_6_gram3_run32_eq)

def box27935_6_gram3 : Tree 12 := .close 46 0x537252a6a2912190a265a584a1749273a7913210528752a68475a584a184a17485b375b3a791a2915471537121908475a18485b375b3927390735481547153717051321082978197847585b375b39273917381735073547153717031
private theorem box27935_6_gram3_checked : box27935_6_gram3.checkToFrom row27935Orientation.signs (fun _ => false) box27935_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box27935_6_gram3_run (by decide +kernel)

def box27935_6_gram1 : Tree 12 := .split 5 0x21979175827332717531 1 7 (-131346217433610) box27935_6_gram2 box27935_6_gram3
private theorem box27935_6_gram1_checked : box27935_6_gram1.checkToFrom row27935Orientation.signs (fun _ => false) box27935_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box27935_6_gram1_run box27935_6_gram1_left_eq box27935_6_gram1_right_eq box27935_6_gram2_checked box27935_6_gram3_checked

private def box27935_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_6_gram0_right.bind (run row27935Orientation.signs 32 0x82975287927332b08297b287927332b08297b287927332b08297b287927332b08297b287927332b082974375b27392738273b0739073703132b0719891738173b0737031))).map Grid.toRows)
private def box27935_6_gram4_run0 : Option (Grid 12) := box27935_6_gram4_run0Rows.map Grid.ofRows
private theorem box27935_6_gram4_run0_eq : (box27935_6_gram0_right.bind (run row27935Orientation.signs 32 0x82975287927332b08297b287927332b08297b287927332b08297b287927332b08297b287927332b082974375b27392738273b0739073703132b0719891738173b0737031)) = box27935_6_gram4_run0 := by decide +kernel

private def box27935_6_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_6_gram4_run0.bind (run row27935Orientation.signs 2 0x82975287))).map Grid.toRows)
private def box27935_6_gram4_run32 : Option (Grid 12) := box27935_6_gram4_run32Rows.map Grid.ofRows
private theorem box27935_6_gram4_run32_eq : (box27935_6_gram4_run0.bind (run row27935Orientation.signs 2 0x82975287)) = box27935_6_gram4_run32 := by decide +kernel

private theorem box27935_6_gram4_run : box27935_6_gram0_right.bind (run row27935Orientation.signs 34 0x82975287927332b08297b287927332b08297b287927332b08297b287927332b08297b287927332b082974375b27392738273b0739073703132b0719891738173b0737031) = box27935_6_gram4_run32 :=
  run_from_eq row27935Orientation.signs 32 2 0x82975287927332b08297b287927332b08297b287927332b08297b287927332b08297b287927332b082974375b27392738273b0739073703132b0719891738173b0737031 box27935_6_gram4_run0_eq (box27935_6_gram4_run32_eq)

private def box27935_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27935Orientation.signs box27935_6_gram4_run32 0 0 1 7 (-86220740076482) false).map Grid.toRows)
private def box27935_6_gram4_left : Option (Grid 12) := box27935_6_gram4_leftRows.map Grid.ofRows
private theorem box27935_6_gram4_left_eq : splitChild? row27935Orientation.signs box27935_6_gram4_run32 0 0 1 7 (-86220740076482) false = box27935_6_gram4_left := by decide +kernel

private def box27935_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27935Orientation.signs box27935_6_gram4_run32 0 0 1 7 (-86220740076482) true).map Grid.toRows)
private def box27935_6_gram4_right : Option (Grid 12) := box27935_6_gram4_rightRows.map Grid.ofRows
private theorem box27935_6_gram4_right_eq : splitChild? row27935Orientation.signs box27935_6_gram4_run32 0 0 1 7 (-86220740076482) true = box27935_6_gram4_right := by decide +kernel

private def box27935_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_6_gram4_left.bind (run row27935Orientation.signs 32 0x21a661b5a265a574b6527532b621219061a9b287528752a661b5a265a574a1749273a5627532a791a291b621962132b021908297b287528752a6a265a584a1749273a5626152a791a291547132b08297b287528752a6a584a184a17485b375b39273a791a2915471537132b0219084b7b4978297a17475b3a793b2739273a3915481b4719471537132b0b287a1848473b17391738173b073907343717031))).map Grid.toRows)
private def box27935_6_gram5_run0 : Option (Grid 12) := box27935_6_gram5_run0Rows.map Grid.ofRows
private theorem box27935_6_gram5_run0_eq : (box27935_6_gram4_left.bind (run row27935Orientation.signs 32 0x21a661b5a265a574b6527532b621219061a9b287528752a661b5a265a574a1749273a5627532a791a291b621962132b021908297b287528752a6a265a584a1749273a5626152a791a291547132b08297b287528752a6a584a184a17485b375b39273a791a2915471537132b0219084b7b4978297a17475b3a793b2739273a3915481b4719471537132b0b287a1848473b17391738173b073907343717031)) = box27935_6_gram5_run0 := by decide +kernel

private def box27935_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_6_gram5_run0.bind (run row27935Orientation.signs 32 0x21a661b5a265a574b6527532b621219061a9b287528752a661b5a265a574a1749273a5627532a791a291b621962132b021908297b287528752a6a265a584a1749273a5626152a791a291547132b08297b287528752a6a584a184a17485b3))).map Grid.toRows)
private def box27935_6_gram5_run32 : Option (Grid 12) := box27935_6_gram5_run32Rows.map Grid.ofRows
private theorem box27935_6_gram5_run32_eq : (box27935_6_gram5_run0.bind (run row27935Orientation.signs 32 0x21a661b5a265a574b6527532b621219061a9b287528752a661b5a265a574a1749273a5627532a791a291b621962132b021908297b287528752a6a265a584a1749273a5626152a791a291547132b08297b287528752a6a584a184a17485b3)) = box27935_6_gram5_run32 := by decide +kernel

private def box27935_6_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_6_gram5_run32.bind (run row27935Orientation.signs 15 0x21a661b5a265a574b6527532b621219061a9b287528752a661b5a265a574))).map Grid.toRows)
private def box27935_6_gram5_run64 : Option (Grid 12) := box27935_6_gram5_run64Rows.map Grid.ofRows
private theorem box27935_6_gram5_run64_eq : (box27935_6_gram5_run32.bind (run row27935Orientation.signs 15 0x21a661b5a265a574b6527532b621219061a9b287528752a661b5a265a574)) = box27935_6_gram5_run64 := by decide +kernel

private theorem box27935_6_gram5_run : box27935_6_gram4_left.bind (run row27935Orientation.signs 79 0x21a661b5a265a574b6527532b621219061a9b287528752a661b5a265a574a1749273a5627532a791a291b621962132b021908297b287528752a6a265a584a1749273a5626152a791a291547132b08297b287528752a6a584a184a17485b375b39273a791a2915471537132b0219084b7b4978297a17475b3a793b2739273a3915481b4719471537132b0b287a1848473b17391738173b073907343717031) = box27935_6_gram5_run64 :=
  run_from_eq row27935Orientation.signs 32 47 0x21a661b5a265a574b6527532b621219061a9b287528752a661b5a265a574a1749273a5627532a791a291b621962132b021908297b287528752a6a265a584a1749273a5626152a791a291547132b08297b287528752a6a584a184a17485b375b39273a791a2915471537132b0219084b7b4978297a17475b3a793b2739273a3915481b4719471537132b0b287a1848473b17391738173b073907343717031 box27935_6_gram5_run0_eq (run_from_eq row27935Orientation.signs 32 15 0x21a661b5a265a574b6527532b621219061a9b287528752a661b5a265a574a1749273a5627532a791a291b621962132b021908297b287528752a6a265a584a1749273a5626152a791a291547132b08297b287528752a6a584a184a17485b3 box27935_6_gram5_run32_eq (box27935_6_gram5_run64_eq))

def box27935_6_gram5 : Tree 12 := .close 79 0x21a661b5a265a574b6527532b621219061a9b287528752a661b5a265a574a1749273a5627532a791a291b621962132b021908297b287528752a6a265a584a1749273a5626152a791a291547132b08297b287528752a6a584a184a17485b375b39273a791a2915471537132b0219084b7b4978297a17475b3a793b2739273a3915481b4719471537132b0b287a1848473b17391738173b073907343717031
private theorem box27935_6_gram5_checked : box27935_6_gram5.checkToFrom row27935Orientation.signs (fun _ => false) box27935_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box27935_6_gram5_run (by decide +kernel)

private def box27935_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_6_gram4_right.bind (run row27935Orientation.signs 32 0x71a6a18661b5a1746174a764a793b673763286917691a34132b063a964a8a18661b564856375b673b2737632869154719621862132b0219063a9829761b5637585b375b3b673b27392732173635276325371962132b0219063a984b743b7b497528752a66175a58485b375b3b273927321737632a2919481947154715371962132b0219063a984b7b4978297819761b5a17475b3a793b2739273b17391732173b0739073b65376536352a391b4719471537143717031962132b021907198b2875287a18485b375b384739273b173917381732173b07390736372615253714371327170312190))).map Grid.toRows)
private def box27935_6_gram6_run0 : Option (Grid 12) := box27935_6_gram6_run0Rows.map Grid.ofRows
private theorem box27935_6_gram6_run0_eq : (box27935_6_gram4_right.bind (run row27935Orientation.signs 32 0x71a6a18661b5a1746174a764a793b673763286917691a34132b063a964a8a18661b564856375b673b2737632869154719621862132b0219063a9829761b5637585b375b3b673b27392732173635276325371962132b0219063a984b743b7b497528752a66175a58485b375b3b273927321737632a2919481947154715371962132b0219063a984b7b4978297819761b5a17475b3a793b2739273b17391732173b0739073b65376536352a391b4719471537143717031962132b021907198b2875287a18485b375b384739273b173917381732173b07390736372615253714371327170312190)) = box27935_6_gram6_run0 := by decide +kernel

private def box27935_6_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_6_gram6_run0.bind (run row27935Orientation.signs 32 0x71a6a18661b5a1746174a764a793b673763286917691a34132b063a964a8a18661b564856375b673b2737632869154719621862132b0219063a9829761b5637585b375b3b673b27392732173635276325371962132b0219063a984b743b7b497528752a66175a58485b375b3b273927321737632a2919481947154715371962132b0219063a984b7b4978297819761b5a17475b3a793b2739273b17391732173b0739073b653))).map Grid.toRows)
private def box27935_6_gram6_run32 : Option (Grid 12) := box27935_6_gram6_run32Rows.map Grid.ofRows
private theorem box27935_6_gram6_run32_eq : (box27935_6_gram6_run0.bind (run row27935Orientation.signs 32 0x71a6a18661b5a1746174a764a793b673763286917691a34132b063a964a8a18661b564856375b673b2737632869154719621862132b0219063a9829761b5637585b375b3b673b27392732173635276325371962132b0219063a984b743b7b497528752a66175a58485b375b3b273927321737632a2919481947154715371962132b0219063a984b7b4978297819761b5a17475b3a793b2739273b17391732173b0739073b653)) = box27935_6_gram6_run32 := by decide +kernel

private def box27935_6_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_6_gram6_run32.bind (run row27935Orientation.signs 32 0x71a6a18661b5a1746174a764a793b673763286917691a34132b063a964a8a18661b564856375b673b2737632869154719621862132b0219063a9829761b5637585b375b3b673b27392732173635276325371962132b0219063a984b743b7b497528752a66175))).map Grid.toRows)
private def box27935_6_gram6_run64 : Option (Grid 12) := box27935_6_gram6_run64Rows.map Grid.ofRows
private theorem box27935_6_gram6_run64_eq : (box27935_6_gram6_run32.bind (run row27935Orientation.signs 32 0x71a6a18661b5a1746174a764a793b673763286917691a34132b063a964a8a18661b564856375b673b2737632869154719621862132b0219063a9829761b5637585b375b3b673b27392732173635276325371962132b0219063a984b743b7b497528752a66175)) = box27935_6_gram6_run64 := by decide +kernel

private def box27935_6_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_6_gram6_run64.bind (run row27935Orientation.signs 19 0x71a6a18661b5a1746174a764a793b673763286917691a34132b063a964a8a18661b564856375))).map Grid.toRows)
private def box27935_6_gram6_run96 : Option (Grid 12) := box27935_6_gram6_run96Rows.map Grid.ofRows
private theorem box27935_6_gram6_run96_eq : (box27935_6_gram6_run64.bind (run row27935Orientation.signs 19 0x71a6a18661b5a1746174a764a793b673763286917691a34132b063a964a8a18661b564856375)) = box27935_6_gram6_run96 := by decide +kernel

private theorem box27935_6_gram6_run : box27935_6_gram4_right.bind (run row27935Orientation.signs 115 0x71a6a18661b5a1746174a764a793b673763286917691a34132b063a964a8a18661b564856375b673b2737632869154719621862132b0219063a9829761b5637585b375b3b673b27392732173635276325371962132b0219063a984b743b7b497528752a66175a58485b375b3b273927321737632a2919481947154715371962132b0219063a984b7b4978297819761b5a17475b3a793b2739273b17391732173b0739073b65376536352a391b4719471537143717031962132b021907198b2875287a18485b375b384739273b173917381732173b07390736372615253714371327170312190) = box27935_6_gram6_run96 :=
  run_from_eq row27935Orientation.signs 32 83 0x71a6a18661b5a1746174a764a793b673763286917691a34132b063a964a8a18661b564856375b673b2737632869154719621862132b0219063a9829761b5637585b375b3b673b27392732173635276325371962132b0219063a984b743b7b497528752a66175a58485b375b3b273927321737632a2919481947154715371962132b0219063a984b7b4978297819761b5a17475b3a793b2739273b17391732173b0739073b65376536352a391b4719471537143717031962132b021907198b2875287a18485b375b384739273b173917381732173b07390736372615253714371327170312190 box27935_6_gram6_run0_eq (run_from_eq row27935Orientation.signs 32 51 0x71a6a18661b5a1746174a764a793b673763286917691a34132b063a964a8a18661b564856375b673b2737632869154719621862132b0219063a9829761b5637585b375b3b673b27392732173635276325371962132b0219063a984b743b7b497528752a66175a58485b375b3b273927321737632a2919481947154715371962132b0219063a984b7b4978297819761b5a17475b3a793b2739273b17391732173b0739073b653 box27935_6_gram6_run32_eq (run_from_eq row27935Orientation.signs 32 19 0x71a6a18661b5a1746174a764a793b673763286917691a34132b063a964a8a18661b564856375b673b2737632869154719621862132b0219063a9829761b5637585b375b3b673b27392732173635276325371962132b0219063a984b743b7b497528752a66175 box27935_6_gram6_run64_eq (box27935_6_gram6_run96_eq)))

def box27935_6_gram6 : Tree 12 := .close 115 0x71a6a18661b5a1746174a764a793b673763286917691a34132b063a964a8a18661b564856375b673b2737632869154719621862132b0219063a9829761b5637585b375b3b673b27392732173635276325371962132b0219063a984b743b7b497528752a66175a58485b375b3b273927321737632a2919481947154715371962132b0219063a984b7b4978297819761b5a17475b3a793b2739273b17391732173b0739073b65376536352a391b4719471537143717031962132b021907198b2875287a18485b375b384739273b173917381732173b07390736372615253714371327170312190
private theorem box27935_6_gram6_checked : box27935_6_gram6.checkToFrom row27935Orientation.signs (fun _ => false) box27935_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box27935_6_gram6_run (by decide +kernel)

def box27935_6_gram4 : Tree 12 := .split 34 0x82975287927332b08297b287927332b08297b287927332b08297b287927332b08297b287927332b082974375b27392738273b0739073703132b0719891738173b0737031 1 7 (-86220740076482) box27935_6_gram5 box27935_6_gram6
private theorem box27935_6_gram4_checked : box27935_6_gram4.checkToFrom row27935Orientation.signs (fun _ => false) box27935_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27935_6_gram4_run box27935_6_gram4_left_eq box27935_6_gram4_right_eq box27935_6_gram5_checked box27935_6_gram6_checked

def box27935_6_gram0 : Tree 12 := .split 6 0x75b3739873b992b7b0935481 1 7 (-107156586100006) box27935_6_gram1 box27935_6_gram4
private theorem box27935_6_gram0_checked : box27935_6_gram0.checkToFrom row27935Orientation.signs (fun _ => false) box27935_6_start = true :=
  Tree.checkToFrom_split_eq box27935_6_gram0_run box27935_6_gram0_left_eq box27935_6_gram0_right_eq box27935_6_gram1_checked box27935_6_gram4_checked

def box27935_6 : CoherenceTree 12 := .box box27935_6_gram0

theorem box27935_6_checked : box27935_6.withAngles row27935Pattern row27935Orientation.signs row27935Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27935Pattern) (s := row27935Orientation.signs) (cuts := row27935Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27935_6_gram0)
    box27935_6_start_eq box27935_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
