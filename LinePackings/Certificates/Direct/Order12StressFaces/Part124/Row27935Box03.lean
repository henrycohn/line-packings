module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27935Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27935Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27935 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27935_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27935Pattern row27935Cuts (207482242207841, 208221114021707)))).map Grid.toRows)
private def box27935_3_start : Option (Grid 12) := box27935_3_startRows.map Grid.ofRows
private theorem box27935_3_start_eq : (some (angleStart row27935Pattern row27935Cuts (207482242207841, 208221114021707))) = box27935_3_start := by decide +kernel

private def box27935_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_3_start.bind (run row27935Orientation.signs 9 0x739875b3b08382738073548173b992b7b093))).map Grid.toRows)
private def box27935_3_gram0_run0 : Option (Grid 12) := box27935_3_gram0_run0Rows.map Grid.ofRows
private theorem box27935_3_gram0_run0_eq : (box27935_3_start.bind (run row27935Orientation.signs 9 0x739875b3b08382738073548173b992b7b093)) = box27935_3_gram0_run0 := by decide +kernel

private theorem box27935_3_gram0_run : box27935_3_start.bind (run row27935Orientation.signs 9 0x739875b3b08382738073548173b992b7b093) = box27935_3_gram0_run0 :=
  box27935_3_gram0_run0_eq

private def box27935_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27935Orientation.signs box27935_3_gram0_run0 0 0 1 7 (-108738073669528) false).map Grid.toRows)
private def box27935_3_gram0_left : Option (Grid 12) := box27935_3_gram0_leftRows.map Grid.ofRows
private theorem box27935_3_gram0_left_eq : splitChild? row27935Orientation.signs box27935_3_gram0_run0 0 0 1 7 (-108738073669528) false = box27935_3_gram0_left := by decide +kernel

private def box27935_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27935Orientation.signs box27935_3_gram0_run0 0 0 1 7 (-108738073669528) true).map Grid.toRows)
private def box27935_3_gram0_right : Option (Grid 12) := box27935_3_gram0_rightRows.map Grid.ofRows
private theorem box27935_3_gram0_right_eq : splitChild? row27935Orientation.signs box27935_3_gram0_run0 0 0 1 7 (-108738073669528) true = box27935_3_gram0_right := by decide +kernel

private def box27935_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_3_gram0_left.bind (run row27935Orientation.signs 32 0x829784759175a18495b385b375b3927354715371219032108475917595b385b375b39273907371535471537170312190321075b3927390737153537170312190321075b39073715353717031917575b39573927371535371715332717531))).map Grid.toRows)
private def box27935_3_gram1_run0 : Option (Grid 12) := box27935_3_gram1_run0Rows.map Grid.ofRows
private theorem box27935_3_gram1_run0_eq : (box27935_3_gram0_left.bind (run row27935Orientation.signs 32 0x829784759175a18495b385b375b3927354715371219032108475917595b385b375b39273907371535471537170312190321075b3927390737153537170312190321075b39073715353717031917575b39573927371535371715332717531)) = box27935_3_gram1_run0 := by decide +kernel

private def box27935_3_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_3_gram1_run0.bind (run row27935Orientation.signs 15 0x829784759175a18495b385b375b3927354715371219032108475917595b3))).map Grid.toRows)
private def box27935_3_gram1_run32 : Option (Grid 12) := box27935_3_gram1_run32Rows.map Grid.ofRows
private theorem box27935_3_gram1_run32_eq : (box27935_3_gram1_run0.bind (run row27935Orientation.signs 15 0x829784759175a18495b385b375b3927354715371219032108475917595b3)) = box27935_3_gram1_run32 := by decide +kernel

private theorem box27935_3_gram1_run : box27935_3_gram0_left.bind (run row27935Orientation.signs 47 0x829784759175a18495b385b375b3927354715371219032108475917595b385b375b39273907371535471537170312190321075b3927390737153537170312190321075b39073715353717031917575b39573927371535371715332717531) = box27935_3_gram1_run32 :=
  run_from_eq row27935Orientation.signs 32 15 0x829784759175a18495b385b375b3927354715371219032108475917595b385b375b39273907371535471537170312190321075b3927390737153537170312190321075b39073715353717031917575b39573927371535371715332717531 box27935_3_gram1_run0_eq (box27935_3_gram1_run32_eq)

private def box27935_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27935Orientation.signs box27935_3_gram1_run32 0 0 1 7 (-133229806461361) false).map Grid.toRows)
private def box27935_3_gram1_left : Option (Grid 12) := box27935_3_gram1_leftRows.map Grid.ofRows
private theorem box27935_3_gram1_left_eq : splitChild? row27935Orientation.signs box27935_3_gram1_run32 0 0 1 7 (-133229806461361) false = box27935_3_gram1_left := by decide +kernel

private def box27935_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27935Orientation.signs box27935_3_gram1_run32 0 0 1 7 (-133229806461361) true).map Grid.toRows)
private def box27935_3_gram1_right : Option (Grid 12) := box27935_3_gram1_rightRows.map Grid.ofRows
private theorem box27935_3_gram1_right_eq : splitChild? row27935Orientation.signs box27935_3_gram1_run32 0 0 1 7 (-133229806461361) true = box27935_3_gram1_right := by decide +kernel

private def box27935_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_3_gram1_left.bind (run row27935Orientation.signs 1 0x7531))).map Grid.toRows)
private def box27935_3_gram2_run0 : Option (Grid 12) := box27935_3_gram2_run0Rows.map Grid.ofRows
private theorem box27935_3_gram2_run0_eq : (box27935_3_gram1_left.bind (run row27935Orientation.signs 1 0x7531)) = box27935_3_gram2_run0 := by decide +kernel

private theorem box27935_3_gram2_run : box27935_3_gram1_left.bind (run row27935Orientation.signs 1 0x7531) = box27935_3_gram2_run0 :=
  box27935_3_gram2_run0_eq

def box27935_3_gram2 : Tree 12 := .close 1 0x7531
private theorem box27935_3_gram2_checked : box27935_3_gram2.checkToFrom row27935Orientation.signs (fun _ => false) box27935_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box27935_3_gram2_run (by decide +kernel)

private def box27935_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_3_gram1_right.bind (run row27935Orientation.signs 32 0xa921213091209210321021a9329792a5a265a584a184a17495b385b39273a562a791a2915471537121903210528752a68475a265a584a18485b375b392739073a2915471537170515031219032108297528752a68475a584a18485b375b39273917390735073a29154715371703121903210))).map Grid.toRows)
private def box27935_3_gram3_run0 : Option (Grid 12) := box27935_3_gram3_run0Rows.map Grid.ofRows
private theorem box27935_3_gram3_run0_eq : (box27935_3_gram1_right.bind (run row27935Orientation.signs 32 0xa921213091209210321021a9329792a5a265a584a184a17495b385b39273a562a791a2915471537121903210528752a68475a265a584a18485b375b392739073a2915471537170515031219032108297528752a68475a584a18485b375b39273917390735073a29154715371703121903210)) = box27935_3_gram3_run0 := by decide +kernel

private def box27935_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_3_gram3_run0.bind (run row27935Orientation.signs 25 0xa921213091209210321021a9329792a5a265a584a184a17495b385b39273a562a791a2915471537121903210528752a68475))).map Grid.toRows)
private def box27935_3_gram3_run32 : Option (Grid 12) := box27935_3_gram3_run32Rows.map Grid.ofRows
private theorem box27935_3_gram3_run32_eq : (box27935_3_gram3_run0.bind (run row27935Orientation.signs 25 0xa921213091209210321021a9329792a5a265a584a184a17495b385b39273a562a791a2915471537121903210528752a68475)) = box27935_3_gram3_run32 := by decide +kernel

private theorem box27935_3_gram3_run : box27935_3_gram1_right.bind (run row27935Orientation.signs 57 0xa921213091209210321021a9329792a5a265a584a184a17495b385b39273a562a791a2915471537121903210528752a68475a265a584a18485b375b392739073a2915471537170515031219032108297528752a68475a584a18485b375b39273917390735073a29154715371703121903210) = box27935_3_gram3_run32 :=
  run_from_eq row27935Orientation.signs 32 25 0xa921213091209210321021a9329792a5a265a584a184a17495b385b39273a562a791a2915471537121903210528752a68475a265a584a18485b375b392739073a2915471537170515031219032108297528752a68475a584a18485b375b39273917390735073a29154715371703121903210 box27935_3_gram3_run0_eq (box27935_3_gram3_run32_eq)

def box27935_3_gram3 : Tree 12 := .close 57 0xa921213091209210321021a9329792a5a265a584a184a17495b385b39273a562a791a2915471537121903210528752a68475a265a584a18485b375b392739073a2915471537170515031219032108297528752a68475a584a18485b375b39273917390735073a29154715371703121903210
private theorem box27935_3_gram3_checked : box27935_3_gram3.checkToFrom row27935Orientation.signs (fun _ => false) box27935_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box27935_3_gram3_run (by decide +kernel)

def box27935_3_gram1 : Tree 12 := .split 47 0x829784759175a18495b385b375b3927354715371219032108475917595b385b375b39273907371535471537170312190321075b3927390737153537170312190321075b39073715353717031917575b39573927371535371715332717531 1 7 (-133229806461361) box27935_3_gram2 box27935_3_gram3
private theorem box27935_3_gram1_checked : box27935_3_gram1.checkToFrom row27935Orientation.signs (fun _ => false) box27935_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27935_3_gram1_run box27935_3_gram1_left_eq box27935_3_gram1_right_eq box27935_3_gram2_checked box27935_3_gram3_checked

private def box27935_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_3_gram0_right.bind (run row27935Orientation.signs 32 0x8297b287927332b08297b287927332b08297b287927332b08297b2879273b073709132b08297b2879273b0739073709132b08297b2879273907332b08297a184b27392739173b0737091548132b071988197b27332b0b2739173b0739073709132b071988197b2739173b0739073709132b0719891738173b0739073709171989173817390737031))).map Grid.toRows)
private def box27935_3_gram4_run0 : Option (Grid 12) := box27935_3_gram4_run0Rows.map Grid.ofRows
private theorem box27935_3_gram4_run0_eq : (box27935_3_gram0_right.bind (run row27935Orientation.signs 32 0x8297b287927332b08297b287927332b08297b287927332b08297b2879273b073709132b08297b2879273b0739073709132b08297b2879273907332b08297a184b27392739173b0737091548132b071988197b27332b0b2739173b0739073709132b071988197b2739173b0739073709132b0719891738173b0739073709171989173817390737031)) = box27935_3_gram4_run0 := by decide +kernel

private def box27935_3_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_3_gram4_run0.bind (run row27935Orientation.signs 32 0x8297b287927332b08297b287927332b08297b287927332b08297b2879273b073709132b08297b2879273b0739073709132b08297b2879273907332b08297a184b27392739173b073))).map Grid.toRows)
private def box27935_3_gram4_run32 : Option (Grid 12) := box27935_3_gram4_run32Rows.map Grid.ofRows
private theorem box27935_3_gram4_run32_eq : (box27935_3_gram4_run0.bind (run row27935Orientation.signs 32 0x8297b287927332b08297b287927332b08297b287927332b08297b2879273b073709132b08297b2879273b0739073709132b08297b2879273907332b08297a184b27392739173b073)) = box27935_3_gram4_run32 := by decide +kernel

private def box27935_3_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_3_gram4_run32.bind (run row27935Orientation.signs 4 0x8297b287927332b0))).map Grid.toRows)
private def box27935_3_gram4_run64 : Option (Grid 12) := box27935_3_gram4_run64Rows.map Grid.ofRows
private theorem box27935_3_gram4_run64_eq : (box27935_3_gram4_run32.bind (run row27935Orientation.signs 4 0x8297b287927332b0)) = box27935_3_gram4_run64 := by decide +kernel

private theorem box27935_3_gram4_run : box27935_3_gram0_right.bind (run row27935Orientation.signs 68 0x8297b287927332b08297b287927332b08297b287927332b08297b2879273b073709132b08297b2879273b0739073709132b08297b2879273907332b08297a184b27392739173b0737091548132b071988197b27332b0b2739173b0739073709132b071988197b2739173b0739073709132b0719891738173b0739073709171989173817390737031) = box27935_3_gram4_run64 :=
  run_from_eq row27935Orientation.signs 32 36 0x8297b287927332b08297b287927332b08297b287927332b08297b2879273b073709132b08297b2879273b0739073709132b08297b2879273907332b08297a184b27392739173b0737091548132b071988197b27332b0b2739173b0739073709132b071988197b2739173b0739073709132b0719891738173b0739073709171989173817390737031 box27935_3_gram4_run0_eq (run_from_eq row27935Orientation.signs 32 4 0x8297b287927332b08297b287927332b08297b287927332b08297b2879273b073709132b08297b2879273b0739073709132b08297b2879273907332b08297a184b27392739173b073 box27935_3_gram4_run32_eq (box27935_3_gram4_run64_eq))

private def box27935_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27935Orientation.signs box27935_3_gram4_run64 0 0 1 7 (-86937669456083) false).map Grid.toRows)
private def box27935_3_gram4_left : Option (Grid 12) := box27935_3_gram4_leftRows.map Grid.ofRows
private theorem box27935_3_gram4_left_eq : splitChild? row27935Orientation.signs box27935_3_gram4_run64 0 0 1 7 (-86937669456083) false = box27935_3_gram4_left := by decide +kernel

private def box27935_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27935Orientation.signs box27935_3_gram4_run64 0 0 1 7 (-86937669456083) true).map Grid.toRows)
private def box27935_3_gram4_right : Option (Grid 12) := box27935_3_gram4_rightRows.map Grid.ofRows
private theorem box27935_3_gram4_right_eq : splitChild? row27935Orientation.signs box27935_3_gram4_run64 0 0 1 7 (-86937669456083) true = box27935_3_gram4_right := by decide +kernel

private def box27935_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_3_gram4_left.bind (run row27935Orientation.signs 32 0x905395725372753292a1219092a652a6a265a584a184a17495b385b375b3a5629652a791a2915471537196212190528752a68475a265a584a184a17495b385b375b39273a5626152a791a291548195715471537132b0219082978197b287528752a68475a584a184a17485b375b3927391738173b0739073a791a29154715371703132b02190))).map Grid.toRows)
private def box27935_3_gram5_run0 : Option (Grid 12) := box27935_3_gram5_run0Rows.map Grid.ofRows
private theorem box27935_3_gram5_run0_eq : (box27935_3_gram4_left.bind (run row27935Orientation.signs 32 0x905395725372753292a1219092a652a6a265a584a184a17495b385b375b3a5629652a791a2915471537196212190528752a68475a265a584a184a17495b385b375b39273a5626152a791a291548195715471537132b0219082978197b287528752a68475a584a184a17485b375b3927391738173b0739073a791a29154715371703132b02190)) = box27935_3_gram5_run0 := by decide +kernel

private def box27935_3_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_3_gram5_run0.bind (run row27935Orientation.signs 32 0x905395725372753292a1219092a652a6a265a584a184a17495b385b375b3a5629652a791a2915471537196212190528752a68475a265a584a184a17495b385b375b39273a562))).map Grid.toRows)
private def box27935_3_gram5_run32 : Option (Grid 12) := box27935_3_gram5_run32Rows.map Grid.ofRows
private theorem box27935_3_gram5_run32_eq : (box27935_3_gram5_run0.bind (run row27935Orientation.signs 32 0x905395725372753292a1219092a652a6a265a584a184a17495b385b375b3a5629652a791a2915471537196212190528752a68475a265a584a184a17495b385b375b39273a562)) = box27935_3_gram5_run32 := by decide +kernel

private def box27935_3_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_3_gram5_run32.bind (run row27935Orientation.signs 3 0x905395725372))).map Grid.toRows)
private def box27935_3_gram5_run64 : Option (Grid 12) := box27935_3_gram5_run64Rows.map Grid.ofRows
private theorem box27935_3_gram5_run64_eq : (box27935_3_gram5_run32.bind (run row27935Orientation.signs 3 0x905395725372)) = box27935_3_gram5_run64 := by decide +kernel

private theorem box27935_3_gram5_run : box27935_3_gram4_left.bind (run row27935Orientation.signs 67 0x905395725372753292a1219092a652a6a265a584a184a17495b385b375b3a5629652a791a2915471537196212190528752a68475a265a584a184a17495b385b375b39273a5626152a791a291548195715471537132b0219082978197b287528752a68475a584a184a17485b375b3927391738173b0739073a791a29154715371703132b02190) = box27935_3_gram5_run64 :=
  run_from_eq row27935Orientation.signs 32 35 0x905395725372753292a1219092a652a6a265a584a184a17495b385b375b3a5629652a791a2915471537196212190528752a68475a265a584a184a17495b385b375b39273a5626152a791a291548195715471537132b0219082978197b287528752a68475a584a184a17485b375b3927391738173b0739073a791a29154715371703132b02190 box27935_3_gram5_run0_eq (run_from_eq row27935Orientation.signs 32 3 0x905395725372753292a1219092a652a6a265a584a184a17495b385b375b3a5629652a791a2915471537196212190528752a68475a265a584a184a17495b385b375b39273a562 box27935_3_gram5_run32_eq (box27935_3_gram5_run64_eq))

def box27935_3_gram5 : Tree 12 := .close 67 0x905395725372753292a1219092a652a6a265a584a184a17495b385b375b3a5629652a791a2915471537196212190528752a68475a265a584a184a17495b385b375b39273a5626152a791a291548195715471537132b0219082978197b287528752a68475a584a184a17485b375b3927391738173b0739073a791a29154715371703132b02190
private theorem box27935_3_gram5_checked : box27935_3_gram5.checkToFrom row27935Orientation.signs (fun _ => false) box27935_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box27935_3_gram5_run (by decide +kernel)

private def box27935_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_3_gram4_right.bind (run row27935Orientation.signs 32 0x52a6a265a58485b35273a562a2915471537132b0219084b7b497a17475b3a793b273927352732173b0739073a391b47194715371703132b0b19871985287a18475b391738173b07353717031))).map Grid.toRows)
private def box27935_3_gram6_run0 : Option (Grid 12) := box27935_3_gram6_run0Rows.map Grid.ofRows
private theorem box27935_3_gram6_run0_eq : (box27935_3_gram4_right.bind (run row27935Orientation.signs 32 0x52a6a265a58485b35273a562a2915471537132b0219084b7b497a17475b3a793b273927352732173b0739073a391b47194715371703132b0b19871985287a18475b391738173b07353717031)) = box27935_3_gram6_run0 := by decide +kernel

private def box27935_3_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_3_gram6_run0.bind (run row27935Orientation.signs 6 0x52a6a265a58485b35273a562))).map Grid.toRows)
private def box27935_3_gram6_run32 : Option (Grid 12) := box27935_3_gram6_run32Rows.map Grid.ofRows
private theorem box27935_3_gram6_run32_eq : (box27935_3_gram6_run0.bind (run row27935Orientation.signs 6 0x52a6a265a58485b35273a562)) = box27935_3_gram6_run32 := by decide +kernel

private theorem box27935_3_gram6_run : box27935_3_gram4_right.bind (run row27935Orientation.signs 38 0x52a6a265a58485b35273a562a2915471537132b0219084b7b497a17475b3a793b273927352732173b0739073a391b47194715371703132b0b19871985287a18475b391738173b07353717031) = box27935_3_gram6_run32 :=
  run_from_eq row27935Orientation.signs 32 6 0x52a6a265a58485b35273a562a2915471537132b0219084b7b497a17475b3a793b273927352732173b0739073a391b47194715371703132b0b19871985287a18475b391738173b07353717031 box27935_3_gram6_run0_eq (box27935_3_gram6_run32_eq)

def box27935_3_gram6 : Tree 12 := .close 38 0x52a6a265a58485b35273a562a2915471537132b0219084b7b497a17475b3a793b273927352732173b0739073a391b47194715371703132b0b19871985287a18475b391738173b07353717031
private theorem box27935_3_gram6_checked : box27935_3_gram6.checkToFrom row27935Orientation.signs (fun _ => false) box27935_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box27935_3_gram6_run (by decide +kernel)

def box27935_3_gram4 : Tree 12 := .split 68 0x8297b287927332b08297b287927332b08297b287927332b08297b2879273b073709132b08297b2879273b0739073709132b08297b2879273907332b08297a184b27392739173b0737091548132b071988197b27332b0b2739173b0739073709132b071988197b2739173b0739073709132b0719891738173b0739073709171989173817390737031 1 7 (-86937669456083) box27935_3_gram5 box27935_3_gram6
private theorem box27935_3_gram4_checked : box27935_3_gram4.checkToFrom row27935Orientation.signs (fun _ => false) box27935_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27935_3_gram4_run box27935_3_gram4_left_eq box27935_3_gram4_right_eq box27935_3_gram5_checked box27935_3_gram6_checked

def box27935_3_gram0 : Tree 12 := .split 9 0x739875b3b08382738073548173b992b7b093 1 7 (-108738073669528) box27935_3_gram1 box27935_3_gram4
private theorem box27935_3_gram0_checked : box27935_3_gram0.checkToFrom row27935Orientation.signs (fun _ => false) box27935_3_start = true :=
  Tree.checkToFrom_split_eq box27935_3_gram0_run box27935_3_gram0_left_eq box27935_3_gram0_right_eq box27935_3_gram1_checked box27935_3_gram4_checked

def box27935_3 : CoherenceTree 12 := .box box27935_3_gram0

theorem box27935_3_checked : box27935_3.withAngles row27935Pattern row27935Orientation.signs row27935Cuts
    (fun _ _ => false) (207482242207841, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27935Pattern) (s := row27935Orientation.signs) (cuts := row27935Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 208221114021707)) (t := box27935_3_gram0)
    box27935_3_start_eq box27935_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
