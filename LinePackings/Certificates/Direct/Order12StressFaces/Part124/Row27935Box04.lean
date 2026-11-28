module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27935Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27935Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27935 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27935_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27935Pattern row27935Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box27935_4_start : Option (Grid 12) := box27935_4_startRows.map Grid.ofRows
private theorem box27935_4_start_eq : (some (angleStart row27935Pattern row27935Cuts (208221114021707, 208590549928640))) = box27935_4_start := by decide +kernel

private def box27935_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_4_start.bind (run row27935Orientation.signs 10 0x75b373987183b0838073548173b992b785b3b093))).map Grid.toRows)
private def box27935_4_gram0_run0 : Option (Grid 12) := box27935_4_gram0_run0Rows.map Grid.ofRows
private theorem box27935_4_gram0_run0_eq : (box27935_4_start.bind (run row27935Orientation.signs 10 0x75b373987183b0838073548173b992b785b3b093)) = box27935_4_gram0_run0 := by decide +kernel

private theorem box27935_4_gram0_run : box27935_4_start.bind (run row27935Orientation.signs 10 0x75b373987183b0838073548173b992b785b3b093) = box27935_4_gram0_run0 :=
  box27935_4_gram0_run0_eq

private def box27935_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27935Orientation.signs box27935_4_gram0_run0 0 0 1 7 (-108576484700002) false).map Grid.toRows)
private def box27935_4_gram0_left : Option (Grid 12) := box27935_4_gram0_leftRows.map Grid.ofRows
private theorem box27935_4_gram0_left_eq : splitChild? row27935Orientation.signs box27935_4_gram0_run0 0 0 1 7 (-108576484700002) false = box27935_4_gram0_left := by decide +kernel

private def box27935_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27935Orientation.signs box27935_4_gram0_run0 0 0 1 7 (-108576484700002) true).map Grid.toRows)
private def box27935_4_gram0_right : Option (Grid 12) := box27935_4_gram0_rightRows.map Grid.ofRows
private theorem box27935_4_gram0_right_eq : splitChild? row27935Orientation.signs box27935_4_gram0_run0 0 0 1 7 (-108576484700002) true = box27935_4_gram0_right := by decide +kernel

private def box27935_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_4_gram0_left.bind (run row27935Orientation.signs 32 0x219082978475917595b385b375b3927391739073507371537092547153717031321075b39273715353712190321075b392739173907371535371703121903210917595b375b39573715353719273827390737153327175317031))).map Grid.toRows)
private def box27935_4_gram1_run0 : Option (Grid 12) := box27935_4_gram1_run0Rows.map Grid.ofRows
private theorem box27935_4_gram1_run0_eq : (box27935_4_gram0_left.bind (run row27935Orientation.signs 32 0x219082978475917595b385b375b3927391739073507371537092547153717031321075b39273715353712190321075b392739173907371535371703121903210917595b375b39573715353719273827390737153327175317031)) = box27935_4_gram1_run0 := by decide +kernel

private def box27935_4_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_4_gram1_run0.bind (run row27935Orientation.signs 13 0x219082978475917595b385b375b3927391739073507371537092))).map Grid.toRows)
private def box27935_4_gram1_run32 : Option (Grid 12) := box27935_4_gram1_run32Rows.map Grid.ofRows
private theorem box27935_4_gram1_run32_eq : (box27935_4_gram1_run0.bind (run row27935Orientation.signs 13 0x219082978475917595b385b375b3927391739073507371537092)) = box27935_4_gram1_run32 := by decide +kernel

private theorem box27935_4_gram1_run : box27935_4_gram0_left.bind (run row27935Orientation.signs 45 0x219082978475917595b385b375b3927391739073507371537092547153717031321075b39273715353712190321075b392739173907371535371703121903210917595b375b39573715353719273827390737153327175317031) = box27935_4_gram1_run32 :=
  run_from_eq row27935Orientation.signs 32 13 0x219082978475917595b385b375b3927391739073507371537092547153717031321075b39273715353712190321075b392739173907371535371703121903210917595b375b39573715353719273827390737153327175317031 box27935_4_gram1_run0_eq (box27935_4_gram1_run32_eq)

private def box27935_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27935Orientation.signs box27935_4_gram1_run32 0 0 1 7 (-130852777876147) false).map Grid.toRows)
private def box27935_4_gram1_left : Option (Grid 12) := box27935_4_gram1_leftRows.map Grid.ofRows
private theorem box27935_4_gram1_left_eq : splitChild? row27935Orientation.signs box27935_4_gram1_run32 0 0 1 7 (-130852777876147) false = box27935_4_gram1_left := by decide +kernel

private def box27935_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27935Orientation.signs box27935_4_gram1_run32 0 0 1 7 (-130852777876147) true).map Grid.toRows)
private def box27935_4_gram1_right : Option (Grid 12) := box27935_4_gram1_rightRows.map Grid.ofRows
private theorem box27935_4_gram1_right_eq : splitChild? row27935Orientation.signs box27935_4_gram1_run32 0 0 1 7 (-130852777876147) true = box27935_4_gram1_right := by decide +kernel

private def box27935_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_4_gram1_left.bind (run row27935Orientation.signs 1 0x7531))).map Grid.toRows)
private def box27935_4_gram2_run0 : Option (Grid 12) := box27935_4_gram2_run0Rows.map Grid.ofRows
private theorem box27935_4_gram2_run0_eq : (box27935_4_gram1_left.bind (run row27935Orientation.signs 1 0x7531)) = box27935_4_gram2_run0 := by decide +kernel

private theorem box27935_4_gram2_run : box27935_4_gram1_left.bind (run row27935Orientation.signs 1 0x7531) = box27935_4_gram2_run0 :=
  box27935_4_gram2_run0_eq

def box27935_4_gram2 : Tree 12 := .close 1 0x7531
private theorem box27935_4_gram2_checked : box27935_4_gram2.checkToFrom row27935Orientation.signs (fun _ => false) box27935_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box27935_4_gram2_run (by decide +kernel)

private def box27935_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_4_gram1_right.bind (run row27935Orientation.signs 23 0x52a6a58485b3a2915481547153712190819752878475a18485b375b3927391738173907354715371705170313210))).map Grid.toRows)
private def box27935_4_gram3_run0 : Option (Grid 12) := box27935_4_gram3_run0Rows.map Grid.ofRows
private theorem box27935_4_gram3_run0_eq : (box27935_4_gram1_right.bind (run row27935Orientation.signs 23 0x52a6a58485b3a2915481547153712190819752878475a18485b375b3927391738173907354715371705170313210)) = box27935_4_gram3_run0 := by decide +kernel

private theorem box27935_4_gram3_run : box27935_4_gram1_right.bind (run row27935Orientation.signs 23 0x52a6a58485b3a2915481547153712190819752878475a18485b375b3927391738173907354715371705170313210) = box27935_4_gram3_run0 :=
  box27935_4_gram3_run0_eq

def box27935_4_gram3 : Tree 12 := .close 23 0x52a6a58485b3a2915481547153712190819752878475a18485b375b3927391738173907354715371705170313210
private theorem box27935_4_gram3_checked : box27935_4_gram3.checkToFrom row27935Orientation.signs (fun _ => false) box27935_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box27935_4_gram3_run (by decide +kernel)

def box27935_4_gram1 : Tree 12 := .split 45 0x219082978475917595b385b375b3927391739073507371537092547153717031321075b39273715353712190321075b392739173907371535371703121903210917595b375b39573715353719273827390737153327175317031 1 7 (-130852777876147) box27935_4_gram2 box27935_4_gram3
private theorem box27935_4_gram1_checked : box27935_4_gram1.checkToFrom row27935Orientation.signs (fun _ => false) box27935_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box27935_4_gram1_run box27935_4_gram1_left_eq box27935_4_gram1_right_eq box27935_4_gram2_checked box27935_4_gram3_checked

private def box27935_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_4_gram0_right.bind (run row27935Orientation.signs 32 0x8297b2875287a5866185862161859273862132b021908297b28761859273862132b08297b28761859273862132b021908297b28761859273862132b08297b2879273a562615232b08297b2875287a7939273b073a391a2917091548132b021908297b197b287a1849273867232b08297b287927391738173b073907376536372709132b071988297b2739273827391738173907332b0b273b073703132b07198437591738173b0737031))).map Grid.toRows)
private def box27935_4_gram4_run0 : Option (Grid 12) := box27935_4_gram4_run0Rows.map Grid.ofRows
private theorem box27935_4_gram4_run0_eq : (box27935_4_gram0_right.bind (run row27935Orientation.signs 32 0x8297b2875287a5866185862161859273862132b021908297b28761859273862132b08297b28761859273862132b021908297b28761859273862132b08297b2879273a562615232b08297b2875287a7939273b073a391a2917091548132b021908297b197b287a1849273867232b08297b287927391738173b073907376536372709132b071988297b2739273827391738173907332b0b273b073703132b07198437591738173b0737031)) = box27935_4_gram4_run0 := by decide +kernel

private def box27935_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_4_gram4_run0.bind (run row27935Orientation.signs 32 0x8297b2875287a5866185862161859273862132b021908297b28761859273862132b08297b28761859273862132b021908297b28761859273862132b08297b2879273a562615232b08297b2875287a7939273b073a391a2917091548132b021908297b197b287a1849273))).map Grid.toRows)
private def box27935_4_gram4_run32 : Option (Grid 12) := box27935_4_gram4_run32Rows.map Grid.ofRows
private theorem box27935_4_gram4_run32_eq : (box27935_4_gram4_run0.bind (run row27935Orientation.signs 32 0x8297b2875287a5866185862161859273862132b021908297b28761859273862132b08297b28761859273862132b021908297b28761859273862132b08297b2879273a562615232b08297b2875287a7939273b073a391a2917091548132b021908297b197b287a1849273)) = box27935_4_gram4_run32 := by decide +kernel

private def box27935_4_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_4_gram4_run32.bind (run row27935Orientation.signs 21 0x8297b2875287a5866185862161859273862132b021908297b28761859273862132b08297b28761859273))).map Grid.toRows)
private def box27935_4_gram4_run64 : Option (Grid 12) := box27935_4_gram4_run64Rows.map Grid.ofRows
private theorem box27935_4_gram4_run64_eq : (box27935_4_gram4_run32.bind (run row27935Orientation.signs 21 0x8297b2875287a5866185862161859273862132b021908297b28761859273862132b08297b28761859273)) = box27935_4_gram4_run64 := by decide +kernel

private theorem box27935_4_gram4_run : box27935_4_gram0_right.bind (run row27935Orientation.signs 85 0x8297b2875287a5866185862161859273862132b021908297b28761859273862132b08297b28761859273862132b021908297b28761859273862132b08297b2879273a562615232b08297b2875287a7939273b073a391a2917091548132b021908297b197b287a1849273867232b08297b287927391738173b073907376536372709132b071988297b2739273827391738173907332b0b273b073703132b07198437591738173b0737031) = box27935_4_gram4_run64 :=
  run_from_eq row27935Orientation.signs 32 53 0x8297b2875287a5866185862161859273862132b021908297b28761859273862132b08297b28761859273862132b021908297b28761859273862132b08297b2879273a562615232b08297b2875287a7939273b073a391a2917091548132b021908297b197b287a1849273867232b08297b287927391738173b073907376536372709132b071988297b2739273827391738173907332b0b273b073703132b07198437591738173b0737031 box27935_4_gram4_run0_eq (run_from_eq row27935Orientation.signs 32 21 0x8297b2875287a5866185862161859273862132b021908297b28761859273862132b08297b28761859273862132b021908297b28761859273862132b08297b2879273a562615232b08297b2875287a7939273b073a391a2917091548132b021908297b197b287a1849273 box27935_4_gram4_run32_eq (box27935_4_gram4_run64_eq))

private def box27935_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27935Orientation.signs box27935_4_gram4_run64 0 0 1 7 (-88028288348768) false).map Grid.toRows)
private def box27935_4_gram4_left : Option (Grid 12) := box27935_4_gram4_leftRows.map Grid.ofRows
private theorem box27935_4_gram4_left_eq : splitChild? row27935Orientation.signs box27935_4_gram4_run64 0 0 1 7 (-88028288348768) false = box27935_4_gram4_left := by decide +kernel

private def box27935_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27935Orientation.signs box27935_4_gram4_run64 0 0 1 7 (-88028288348768) true).map Grid.toRows)
private def box27935_4_gram4_right : Option (Grid 12) := box27935_4_gram4_rightRows.map Grid.ofRows
private theorem box27935_4_gram4_right_eq : splitChild? row27935Orientation.signs box27935_4_gram4_run64 0 0 1 7 (-88028288348768) true = box27935_4_gram4_right := by decide +kernel

private def box27935_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_4_gram4_left.bind (run row27935Orientation.signs 32 0x312021a9329792a6a265a584a17485b3a7939273a372a562a791a291548154715371962132b02190b287528752a66185a265a584a184a17485b375b38473927391738173b0739073a2915471537143717031862132b02190))).map Grid.toRows)
private def box27935_4_gram5_run0 : Option (Grid 12) := box27935_4_gram5_run0Rows.map Grid.ofRows
private theorem box27935_4_gram5_run0_eq : (box27935_4_gram4_left.bind (run row27935Orientation.signs 32 0x312021a9329792a6a265a584a17485b3a7939273a372a562a791a291548154715371962132b02190b287528752a66185a265a584a184a17485b375b38473927391738173b0739073a2915471537143717031862132b02190)) = box27935_4_gram5_run0 := by decide +kernel

private def box27935_4_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_4_gram5_run0.bind (run row27935Orientation.signs 12 0x312021a9329792a6a265a584a17485b3a7939273a372a562))).map Grid.toRows)
private def box27935_4_gram5_run32 : Option (Grid 12) := box27935_4_gram5_run32Rows.map Grid.ofRows
private theorem box27935_4_gram5_run32_eq : (box27935_4_gram5_run0.bind (run row27935Orientation.signs 12 0x312021a9329792a6a265a584a17485b3a7939273a372a562)) = box27935_4_gram5_run32 := by decide +kernel

private theorem box27935_4_gram5_run : box27935_4_gram4_left.bind (run row27935Orientation.signs 44 0x312021a9329792a6a265a584a17485b3a7939273a372a562a791a291548154715371962132b02190b287528752a66185a265a584a184a17485b375b38473927391738173b0739073a2915471537143717031862132b02190) = box27935_4_gram5_run32 :=
  run_from_eq row27935Orientation.signs 32 12 0x312021a9329792a6a265a584a17485b3a7939273a372a562a791a291548154715371962132b02190b287528752a66185a265a584a184a17485b375b38473927391738173b0739073a2915471537143717031862132b02190 box27935_4_gram5_run0_eq (box27935_4_gram5_run32_eq)

def box27935_4_gram5 : Tree 12 := .close 44 0x312021a9329792a6a265a584a17485b3a7939273a372a562a791a291548154715371962132b02190b287528752a66185a265a584a184a17485b375b38473927391738173b0739073a2915471537143717031862132b02190
private theorem box27935_4_gram5_checked : box27935_4_gram5.checkToFrom row27935Orientation.signs (fun _ => false) box27935_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box27935_4_gram5_run (by decide +kernel)

private def box27935_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_4_gram4_right.bind (run row27935Orientation.signs 32 0xa265a574a793a372a5627532a791a291528752a6a265a584a17485b375b3a79392738273a562a391a2915471537132b02190719884b7b4975287a18485b375b38473927391738173b0739073b47194715371437132717031))).map Grid.toRows)
private def box27935_4_gram6_run0 : Option (Grid 12) := box27935_4_gram6_run0Rows.map Grid.ofRows
private theorem box27935_4_gram6_run0_eq : (box27935_4_gram4_right.bind (run row27935Orientation.signs 32 0xa265a574a793a372a5627532a791a291528752a6a265a584a17485b375b3a79392738273a562a391a2915471537132b02190719884b7b4975287a18485b375b38473927391738173b0739073b47194715371437132717031)) = box27935_4_gram6_run0 := by decide +kernel

private def box27935_4_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_4_gram6_run0.bind (run row27935Orientation.signs 12 0xa265a574a793a372a5627532a791a291528752a6a265a584))).map Grid.toRows)
private def box27935_4_gram6_run32 : Option (Grid 12) := box27935_4_gram6_run32Rows.map Grid.ofRows
private theorem box27935_4_gram6_run32_eq : (box27935_4_gram6_run0.bind (run row27935Orientation.signs 12 0xa265a574a793a372a5627532a791a291528752a6a265a584)) = box27935_4_gram6_run32 := by decide +kernel

private theorem box27935_4_gram6_run : box27935_4_gram4_right.bind (run row27935Orientation.signs 44 0xa265a574a793a372a5627532a791a291528752a6a265a584a17485b375b3a79392738273a562a391a2915471537132b02190719884b7b4975287a18485b375b38473927391738173b0739073b47194715371437132717031) = box27935_4_gram6_run32 :=
  run_from_eq row27935Orientation.signs 32 12 0xa265a574a793a372a5627532a791a291528752a6a265a584a17485b375b3a79392738273a562a391a2915471537132b02190719884b7b4975287a18485b375b38473927391738173b0739073b47194715371437132717031 box27935_4_gram6_run0_eq (box27935_4_gram6_run32_eq)

def box27935_4_gram6 : Tree 12 := .close 44 0xa265a574a793a372a5627532a791a291528752a6a265a584a17485b375b3a79392738273a562a391a2915471537132b02190719884b7b4975287a18485b375b38473927391738173b0739073b47194715371437132717031
private theorem box27935_4_gram6_checked : box27935_4_gram6.checkToFrom row27935Orientation.signs (fun _ => false) box27935_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box27935_4_gram6_run (by decide +kernel)

def box27935_4_gram4 : Tree 12 := .split 85 0x8297b2875287a5866185862161859273862132b021908297b28761859273862132b08297b28761859273862132b021908297b28761859273862132b08297b2879273a562615232b08297b2875287a7939273b073a391a2917091548132b021908297b197b287a1849273867232b08297b287927391738173b073907376536372709132b071988297b2739273827391738173907332b0b273b073703132b07198437591738173b0737031 1 7 (-88028288348768) box27935_4_gram5 box27935_4_gram6
private theorem box27935_4_gram4_checked : box27935_4_gram4.checkToFrom row27935Orientation.signs (fun _ => false) box27935_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box27935_4_gram4_run box27935_4_gram4_left_eq box27935_4_gram4_right_eq box27935_4_gram5_checked box27935_4_gram6_checked

def box27935_4_gram0 : Tree 12 := .split 10 0x75b373987183b0838073548173b992b785b3b093 1 7 (-108576484700002) box27935_4_gram1 box27935_4_gram4
private theorem box27935_4_gram0_checked : box27935_4_gram0.checkToFrom row27935Orientation.signs (fun _ => false) box27935_4_start = true :=
  Tree.checkToFrom_split_eq box27935_4_gram0_run box27935_4_gram0_left_eq box27935_4_gram0_right_eq box27935_4_gram1_checked box27935_4_gram4_checked

def box27935_4 : CoherenceTree 12 := .box box27935_4_gram0

theorem box27935_4_checked : box27935_4.withAngles row27935Pattern row27935Orientation.signs row27935Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27935Pattern) (s := row27935Orientation.signs) (cuts := row27935Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27935_4_gram0)
    box27935_4_start_eq box27935_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
