module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30664 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30664_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30664Pattern row30664Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box30664_3_start : Option (Grid 12) := box30664_3_startRows.map Grid.ofRows
private theorem box30664_3_start_eq : (some (angleStart row30664Pattern row30664Cuts (206004498580110, 206373934487043))) = box30664_3_start := by decide +kernel

private def box30664_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_3_start.bind (run row30664Orientation.signs 12 0xb9a6a6537192974270424290a6b853b82194409240912190))).map Grid.toRows)
private def box30664_3_gram0_run0 : Option (Grid 12) := box30664_3_gram0_run0Rows.map Grid.ofRows
private theorem box30664_3_gram0_run0_eq : (box30664_3_start.bind (run row30664Orientation.signs 12 0xb9a6a6537192974270424290a6b853b82194409240912190)) = box30664_3_gram0_run0 := by decide +kernel

private theorem box30664_3_gram0_run : box30664_3_start.bind (run row30664Orientation.signs 12 0xb9a6a6537192974270424290a6b853b82194409240912190) = box30664_3_gram0_run0 :=
  box30664_3_gram0_run0_eq

private def box30664_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_3_gram0_run0 0 0 6 7 (113219021286510) false).map Grid.toRows)
private def box30664_3_gram0_left : Option (Grid 12) := box30664_3_gram0_leftRows.map Grid.ofRows
private theorem box30664_3_gram0_left_eq : splitChild? row30664Orientation.signs box30664_3_gram0_run0 0 0 6 7 (113219021286510) false = box30664_3_gram0_left := by decide +kernel

private def box30664_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_3_gram0_run0 0 0 6 7 (113219021286510) true).map Grid.toRows)
private def box30664_3_gram0_right : Option (Grid 12) := box30664_3_gram0_rightRows.map Grid.ofRows
private theorem box30664_3_gram0_right_eq : splitChild? row30664Orientation.signs box30664_3_gram0_run0 0 0 6 7 (113219021286510) true = box30664_3_gram0_right := by decide +kernel

private def box30664_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_3_gram0_left.bind (run row30664Orientation.signs 6 0xa193312032b6b27671949762))).map Grid.toRows)
private def box30664_3_gram1_run0 : Option (Grid 12) := box30664_3_gram1_run0Rows.map Grid.ofRows
private theorem box30664_3_gram1_run0_eq : (box30664_3_gram0_left.bind (run row30664Orientation.signs 6 0xa193312032b6b27671949762)) = box30664_3_gram1_run0 := by decide +kernel

private theorem box30664_3_gram1_run : box30664_3_gram0_left.bind (run row30664Orientation.signs 6 0xa193312032b6b27671949762) = box30664_3_gram1_run0 :=
  box30664_3_gram1_run0_eq

private def box30664_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_3_gram1_run0 0 0 9 11 (-157394009894350) false).map Grid.toRows)
private def box30664_3_gram1_left : Option (Grid 12) := box30664_3_gram1_leftRows.map Grid.ofRows
private theorem box30664_3_gram1_left_eq : splitChild? row30664Orientation.signs box30664_3_gram1_run0 0 0 9 11 (-157394009894350) false = box30664_3_gram1_left := by decide +kernel

private def box30664_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_3_gram1_run0 0 0 9 11 (-157394009894350) true).map Grid.toRows)
private def box30664_3_gram1_right : Option (Grid 12) := box30664_3_gram1_rightRows.map Grid.ofRows
private theorem box30664_3_gram1_right_eq : splitChild? row30664Orientation.signs box30664_3_gram1_run0 0 0 9 11 (-157394009894350) true = box30664_3_gram1_right := by decide +kernel

private def box30664_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_3_gram1_left.bind (run row30664Orientation.signs 2 0xa65353a6))).map Grid.toRows)
private def box30664_3_gram2_run0 : Option (Grid 12) := box30664_3_gram2_run0Rows.map Grid.ofRows
private theorem box30664_3_gram2_run0_eq : (box30664_3_gram1_left.bind (run row30664Orientation.signs 2 0xa65353a6)) = box30664_3_gram2_run0 := by decide +kernel

private theorem box30664_3_gram2_run : box30664_3_gram1_left.bind (run row30664Orientation.signs 2 0xa65353a6) = box30664_3_gram2_run0 :=
  box30664_3_gram2_run0_eq

private def box30664_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_3_gram2_run0 0 0 6 7 (66641564686244) false).map Grid.toRows)
private def box30664_3_gram2_left : Option (Grid 12) := box30664_3_gram2_leftRows.map Grid.ofRows
private theorem box30664_3_gram2_left_eq : splitChild? row30664Orientation.signs box30664_3_gram2_run0 0 0 6 7 (66641564686244) false = box30664_3_gram2_left := by decide +kernel

private def box30664_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_3_gram2_run0 0 0 6 7 (66641564686244) true).map Grid.toRows)
private def box30664_3_gram2_right : Option (Grid 12) := box30664_3_gram2_rightRows.map Grid.ofRows
private theorem box30664_3_gram2_right_eq : splitChild? row30664Orientation.signs box30664_3_gram2_run0 0 0 6 7 (66641564686244) true = box30664_3_gram2_right := by decide +kernel

private def box30664_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_3_gram2_left.bind (run row30664Orientation.signs 28 0x9742943243914291924197319421213031204310321032b7319773b67386b37671a42194a193a76376b29731312032b792b67386b2769762))).map Grid.toRows)
private def box30664_3_gram3_run0 : Option (Grid 12) := box30664_3_gram3_run0Rows.map Grid.ofRows
private theorem box30664_3_gram3_run0_eq : (box30664_3_gram2_left.bind (run row30664Orientation.signs 28 0x9742943243914291924197319421213031204310321032b7319773b67386b37671a42194a193a76376b29731312032b792b67386b2769762)) = box30664_3_gram3_run0 := by decide +kernel

private theorem box30664_3_gram3_run : box30664_3_gram2_left.bind (run row30664Orientation.signs 28 0x9742943243914291924197319421213031204310321032b7319773b67386b37671a42194a193a76376b29731312032b792b67386b2769762) = box30664_3_gram3_run0 :=
  box30664_3_gram3_run0_eq

def box30664_3_gram3 : Tree 12 := .close 28 0x9742943243914291924197319421213031204310321032b7319773b67386b37671a42194a193a76376b29731312032b792b67386b2769762
private theorem box30664_3_gram3_checked : box30664_3_gram3.checkToFrom row30664Orientation.signs (fun _ => false) box30664_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box30664_3_gram3_run (by decide +kernel)

private def box30664_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_3_gram2_right.bind (run row30664Orientation.signs 3 0xb07282b6b276))).map Grid.toRows)
private def box30664_3_gram4_run0 : Option (Grid 12) := box30664_3_gram4_run0Rows.map Grid.ofRows
private theorem box30664_3_gram4_run0_eq : (box30664_3_gram2_right.bind (run row30664Orientation.signs 3 0xb07282b6b276)) = box30664_3_gram4_run0 := by decide +kernel

private theorem box30664_3_gram4_run : box30664_3_gram2_right.bind (run row30664Orientation.signs 3 0xb07282b6b276) = box30664_3_gram4_run0 :=
  box30664_3_gram4_run0_eq

private def box30664_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_3_gram4_run0 0 0 9 11 (-181883972190697) false).map Grid.toRows)
private def box30664_3_gram4_left : Option (Grid 12) := box30664_3_gram4_leftRows.map Grid.ofRows
private theorem box30664_3_gram4_left_eq : splitChild? row30664Orientation.signs box30664_3_gram4_run0 0 0 9 11 (-181883972190697) false = box30664_3_gram4_left := by decide +kernel

private def box30664_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_3_gram4_run0 0 0 9 11 (-181883972190697) true).map Grid.toRows)
private def box30664_3_gram4_right : Option (Grid 12) := box30664_3_gram4_rightRows.map Grid.ofRows
private theorem box30664_3_gram4_right_eq : splitChild? row30664Orientation.signs box30664_3_gram4_run0 0 0 9 11 (-181883972190697) true = box30664_3_gram4_right := by decide +kernel

private def box30664_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_3_gram4_left.bind (run row30664Orientation.signs 32 0xb18781b5b8a5719481b371b3a893a593b1739853b153b152973152905320312053b832b67386b27631b5b8a5869563957194219476b350b3a893a593b1739853b043b152b05250419731b43152904230532031204310321054ba32b6738631b586a563957194219476b3b173a86350419731b431529054ba53b873b6738631b5b8a586a56395719450b3a593b173a8634092b05250419731b43142303120431054ba53b832b6738631b5b8a586a5639571942194b173a8639731b4313120431053b832b67386b8a586a56395b17486b3a593b473b152312053b873b653b652b632b65286b8a56395719486b3a5937192a6b9b3a997b653b6b596b195b093))).map Grid.toRows)
private def box30664_3_gram5_run0 : Option (Grid 12) := box30664_3_gram5_run0Rows.map Grid.ofRows
private theorem box30664_3_gram5_run0_eq : (box30664_3_gram4_left.bind (run row30664Orientation.signs 32 0xb18781b5b8a5719481b371b3a893a593b1739853b153b152973152905320312053b832b67386b27631b5b8a5869563957194219476b350b3a893a593b1739853b043b152b05250419731b43152904230532031204310321054ba32b6738631b586a563957194219476b3b173a86350419731b431529054ba53b873b6738631b5b8a586a56395719450b3a593b173a8634092b05250419731b43142303120431054ba53b832b6738631b5b8a586a5639571942194b173a8639731b4313120431053b832b67386b8a586a56395b17486b3a593b473b152312053b873b653b652b632b65286b8a56395719486b3a5937192a6b9b3a997b653b6b596b195b093)) = box30664_3_gram5_run0 := by decide +kernel

private def box30664_3_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_3_gram5_run0.bind (run row30664Orientation.signs 32 0xb18781b5b8a5719481b371b3a893a593b1739853b153b152973152905320312053b832b67386b27631b5b8a5869563957194219476b350b3a893a593b1739853b043b152b05250419731b43152904230532031204310321054ba32b6738631b586a563957194219476b3b173a86350419731b431529054ba53b873b6738631b5b8a586a56395719450b3a593b173a8634092b05250419731b43142303120431054ba53b832b6738631b5b8a586a5639571942194b173a8639731b4313120))).map Grid.toRows)
private def box30664_3_gram5_run32 : Option (Grid 12) := box30664_3_gram5_run32Rows.map Grid.ofRows
private theorem box30664_3_gram5_run32_eq : (box30664_3_gram5_run0.bind (run row30664Orientation.signs 32 0xb18781b5b8a5719481b371b3a893a593b1739853b153b152973152905320312053b832b67386b27631b5b8a5869563957194219476b350b3a893a593b1739853b043b152b05250419731b43152904230532031204310321054ba32b6738631b586a563957194219476b3b173a86350419731b431529054ba53b873b6738631b5b8a586a56395719450b3a593b173a8634092b05250419731b43142303120431054ba53b832b6738631b5b8a586a5639571942194b173a8639731b4313120)) = box30664_3_gram5_run32 := by decide +kernel

private def box30664_3_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_3_gram5_run32.bind (run row30664Orientation.signs 32 0xb18781b5b8a5719481b371b3a893a593b1739853b153b152973152905320312053b832b67386b27631b5b8a5869563957194219476b350b3a893a593b1739853b043b152b05250419731b43152904230532031204310321054ba32b6738631b586a563957194219476b3b173a86350419731b431529054ba53b873b67386))).map Grid.toRows)
private def box30664_3_gram5_run64 : Option (Grid 12) := box30664_3_gram5_run64Rows.map Grid.ofRows
private theorem box30664_3_gram5_run64_eq : (box30664_3_gram5_run32.bind (run row30664Orientation.signs 32 0xb18781b5b8a5719481b371b3a893a593b1739853b153b152973152905320312053b832b67386b27631b5b8a5869563957194219476b350b3a893a593b1739853b043b152b05250419731b43152904230532031204310321054ba32b6738631b586a563957194219476b3b173a86350419731b431529054ba53b873b67386)) = box30664_3_gram5_run64 := by decide +kernel

private def box30664_3_gram5_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_3_gram5_run64.bind (run row30664Orientation.signs 31 0xb18781b5b8a5719481b371b3a893a593b1739853b153b152973152905320312053b832b67386b27631b5b8a5869563957194219476b350b3a893a593b173))).map Grid.toRows)
private def box30664_3_gram5_run96 : Option (Grid 12) := box30664_3_gram5_run96Rows.map Grid.ofRows
private theorem box30664_3_gram5_run96_eq : (box30664_3_gram5_run64.bind (run row30664Orientation.signs 31 0xb18781b5b8a5719481b371b3a893a593b1739853b153b152973152905320312053b832b67386b27631b5b8a5869563957194219476b350b3a893a593b173)) = box30664_3_gram5_run96 := by decide +kernel

private theorem box30664_3_gram5_run : box30664_3_gram4_left.bind (run row30664Orientation.signs 127 0xb18781b5b8a5719481b371b3a893a593b1739853b153b152973152905320312053b832b67386b27631b5b8a5869563957194219476b350b3a893a593b1739853b043b152b05250419731b43152904230532031204310321054ba32b6738631b586a563957194219476b3b173a86350419731b431529054ba53b873b6738631b5b8a586a56395719450b3a593b173a8634092b05250419731b43142303120431054ba53b832b6738631b5b8a586a5639571942194b173a8639731b4313120431053b832b67386b8a586a56395b17486b3a593b473b152312053b873b653b652b632b65286b8a56395719486b3a5937192a6b9b3a997b653b6b596b195b093) = box30664_3_gram5_run96 :=
  run_from_eq row30664Orientation.signs 32 95 0xb18781b5b8a5719481b371b3a893a593b1739853b153b152973152905320312053b832b67386b27631b5b8a5869563957194219476b350b3a893a593b1739853b043b152b05250419731b43152904230532031204310321054ba32b6738631b586a563957194219476b3b173a86350419731b431529054ba53b873b6738631b5b8a586a56395719450b3a593b173a8634092b05250419731b43142303120431054ba53b832b6738631b5b8a586a5639571942194b173a8639731b4313120431053b832b67386b8a586a56395b17486b3a593b473b152312053b873b653b652b632b65286b8a56395719486b3a5937192a6b9b3a997b653b6b596b195b093 box30664_3_gram5_run0_eq (run_from_eq row30664Orientation.signs 32 63 0xb18781b5b8a5719481b371b3a893a593b1739853b153b152973152905320312053b832b67386b27631b5b8a5869563957194219476b350b3a893a593b1739853b043b152b05250419731b43152904230532031204310321054ba32b6738631b586a563957194219476b3b173a86350419731b431529054ba53b873b6738631b5b8a586a56395719450b3a593b173a8634092b05250419731b43142303120431054ba53b832b6738631b5b8a586a5639571942194b173a8639731b4313120 box30664_3_gram5_run32_eq (run_from_eq row30664Orientation.signs 32 31 0xb18781b5b8a5719481b371b3a893a593b1739853b153b152973152905320312053b832b67386b27631b5b8a5869563957194219476b350b3a893a593b1739853b043b152b05250419731b43152904230532031204310321054ba32b6738631b586a563957194219476b3b173a86350419731b431529054ba53b873b67386 box30664_3_gram5_run64_eq (box30664_3_gram5_run96_eq)))

def box30664_3_gram5 : Tree 12 := .close 127 0xb18781b5b8a5719481b371b3a893a593b1739853b153b152973152905320312053b832b67386b27631b5b8a5869563957194219476b350b3a893a593b1739853b043b152b05250419731b43152904230532031204310321054ba32b6738631b586a563957194219476b3b173a86350419731b431529054ba53b873b6738631b5b8a586a56395719450b3a593b173a8634092b05250419731b43142303120431054ba53b832b6738631b5b8a586a5639571942194b173a8639731b4313120431053b832b67386b8a586a56395b17486b3a593b473b152312053b873b653b652b632b65286b8a56395719486b3a5937192a6b9b3a997b653b6b596b195b093
private theorem box30664_3_gram5_checked : box30664_3_gram5.checkToFrom row30664Orientation.signs (fun _ => false) box30664_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box30664_3_gram5_run (by decide +kernel)

private def box30664_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_3_gram4_right.bind (run row30664Orientation.signs 21 0xb095b08580b3b0a350a3b093a09390424091a041504194214021219094ba54bab3a9a5b892b6b596b492))).map Grid.toRows)
private def box30664_3_gram6_run0 : Option (Grid 12) := box30664_3_gram6_run0Rows.map Grid.ofRows
private theorem box30664_3_gram6_run0_eq : (box30664_3_gram4_right.bind (run row30664Orientation.signs 21 0xb095b08580b3b0a350a3b093a09390424091a041504194214021219094ba54bab3a9a5b892b6b596b492)) = box30664_3_gram6_run0 := by decide +kernel

private theorem box30664_3_gram6_run : box30664_3_gram4_right.bind (run row30664Orientation.signs 21 0xb095b08580b3b0a350a3b093a09390424091a041504194214021219094ba54bab3a9a5b892b6b596b492) = box30664_3_gram6_run0 :=
  box30664_3_gram6_run0_eq

def box30664_3_gram6 : Tree 12 := .close 21 0xb095b08580b3b0a350a3b093a09390424091a041504194214021219094ba54bab3a9a5b892b6b596b492
private theorem box30664_3_gram6_checked : box30664_3_gram6.checkToFrom row30664Orientation.signs (fun _ => false) box30664_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box30664_3_gram6_run (by decide +kernel)

def box30664_3_gram4 : Tree 12 := .split 3 0xb07282b6b276 9 11 (-181883972190697) box30664_3_gram5 box30664_3_gram6
private theorem box30664_3_gram4_checked : box30664_3_gram4.checkToFrom row30664Orientation.signs (fun _ => false) box30664_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box30664_3_gram4_run box30664_3_gram4_left_eq box30664_3_gram4_right_eq box30664_3_gram5_checked box30664_3_gram6_checked

def box30664_3_gram2 : Tree 12 := .split 2 0xa65353a6 6 7 (66641564686244) box30664_3_gram3 box30664_3_gram4
private theorem box30664_3_gram2_checked : box30664_3_gram2.checkToFrom row30664Orientation.signs (fun _ => false) box30664_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box30664_3_gram2_run box30664_3_gram2_left_eq box30664_3_gram2_right_eq box30664_3_gram3_checked box30664_3_gram4_checked

private def box30664_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_3_gram1_right.bind (run row30664Orientation.signs 9 0x205152415041219054baa5b892b6b596b492))).map Grid.toRows)
private def box30664_3_gram7_run0 : Option (Grid 12) := box30664_3_gram7_run0Rows.map Grid.ofRows
private theorem box30664_3_gram7_run0_eq : (box30664_3_gram1_right.bind (run row30664Orientation.signs 9 0x205152415041219054baa5b892b6b596b492)) = box30664_3_gram7_run0 := by decide +kernel

private theorem box30664_3_gram7_run : box30664_3_gram1_right.bind (run row30664Orientation.signs 9 0x205152415041219054baa5b892b6b596b492) = box30664_3_gram7_run0 :=
  box30664_3_gram7_run0_eq

def box30664_3_gram7 : Tree 12 := .close 9 0x205152415041219054baa5b892b6b596b492
private theorem box30664_3_gram7_checked : box30664_3_gram7.checkToFrom row30664Orientation.signs (fun _ => false) box30664_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box30664_3_gram7_run (by decide +kernel)

def box30664_3_gram1 : Tree 12 := .split 6 0xa193312032b6b27671949762 9 11 (-157394009894350) box30664_3_gram2 box30664_3_gram7
private theorem box30664_3_gram1_checked : box30664_3_gram1.checkToFrom row30664Orientation.signs (fun _ => false) box30664_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box30664_3_gram1_run box30664_3_gram1_left_eq box30664_3_gram1_right_eq box30664_3_gram2_checked box30664_3_gram7_checked

private def box30664_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_3_gram0_right.bind (run row30664Orientation.signs 2 0xb47373b6))).map Grid.toRows)
private def box30664_3_gram8_run0 : Option (Grid 12) := box30664_3_gram8_run0Rows.map Grid.ofRows
private theorem box30664_3_gram8_run0_eq : (box30664_3_gram0_right.bind (run row30664Orientation.signs 2 0xb47373b6)) = box30664_3_gram8_run0 := by decide +kernel

private theorem box30664_3_gram8_run : box30664_3_gram0_right.bind (run row30664Orientation.signs 2 0xb47373b6) = box30664_3_gram8_run0 :=
  box30664_3_gram8_run0_eq

private def box30664_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_3_gram8_run0 0 0 9 11 (-157394009894350) false).map Grid.toRows)
private def box30664_3_gram8_left : Option (Grid 12) := box30664_3_gram8_leftRows.map Grid.ofRows
private theorem box30664_3_gram8_left_eq : splitChild? row30664Orientation.signs box30664_3_gram8_run0 0 0 9 11 (-157394009894350) false = box30664_3_gram8_left := by decide +kernel

private def box30664_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_3_gram8_run0 0 0 9 11 (-157394009894350) true).map Grid.toRows)
private def box30664_3_gram8_right : Option (Grid 12) := box30664_3_gram8_rightRows.map Grid.ofRows
private theorem box30664_3_gram8_right_eq : splitChild? row30664Orientation.signs box30664_3_gram8_run0 0 0 9 11 (-157394009894350) true = box30664_3_gram8_right := by decide +kernel

private def box30664_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_3_gram8_left.bind (run row30664Orientation.signs 8 0x64ba53a6709497b675b6b596b195b093))).map Grid.toRows)
private def box30664_3_gram9_run0 : Option (Grid 12) := box30664_3_gram9_run0Rows.map Grid.ofRows
private theorem box30664_3_gram9_run0_eq : (box30664_3_gram8_left.bind (run row30664Orientation.signs 8 0x64ba53a6709497b675b6b596b195b093)) = box30664_3_gram9_run0 := by decide +kernel

private theorem box30664_3_gram9_run : box30664_3_gram8_left.bind (run row30664Orientation.signs 8 0x64ba53a6709497b675b6b596b195b093) = box30664_3_gram9_run0 :=
  box30664_3_gram9_run0_eq

private def box30664_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_3_gram9_run0 0 0 6 7 (159796477886776) false).map Grid.toRows)
private def box30664_3_gram9_left : Option (Grid 12) := box30664_3_gram9_leftRows.map Grid.ofRows
private theorem box30664_3_gram9_left_eq : splitChild? row30664Orientation.signs box30664_3_gram9_run0 0 0 6 7 (159796477886776) false = box30664_3_gram9_left := by decide +kernel

private def box30664_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_3_gram9_run0 0 0 6 7 (159796477886776) true).map Grid.toRows)
private def box30664_3_gram9_right : Option (Grid 12) := box30664_3_gram9_rightRows.map Grid.ofRows
private theorem box30664_3_gram9_right_eq : splitChild? row30664Orientation.signs box30664_3_gram9_run0 0 0 6 7 (159796477886776) true = box30664_3_gram9_right := by decide +kernel

private def box30664_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_3_gram9_left.bind (run row30664Orientation.signs 32 0x9470974094209710941042b7409792b690657194709450a37062b2519741504153b07190219052609750b430409792b660959065b17450a3a093b0627062b291504153b071902190b0a840974376b07660959065b17480b350a3a09370625041719054ba6095906550b34092b0627062b490b0a8609580b350b3b062504154bab0a864b7b0a560955041b49054baa08680b38073b0627062b4906095b0726072504154ba739471947094b492709297b673b6b276))).map Grid.toRows)
private def box30664_3_gram10_run0 : Option (Grid 12) := box30664_3_gram10_run0Rows.map Grid.ofRows
private theorem box30664_3_gram10_run0_eq : (box30664_3_gram9_left.bind (run row30664Orientation.signs 32 0x9470974094209710941042b7409792b690657194709450a37062b2519741504153b07190219052609750b430409792b660959065b17450a3a093b0627062b291504153b071902190b0a840974376b07660959065b17480b350a3a09370625041719054ba6095906550b34092b0627062b490b0a8609580b350b3b062504154bab0a864b7b0a560955041b49054baa08680b38073b0627062b4906095b0726072504154ba739471947094b492709297b673b6b276)) = box30664_3_gram10_run0 := by decide +kernel

private def box30664_3_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_3_gram10_run0.bind (run row30664Orientation.signs 32 0x9470974094209710941042b7409792b690657194709450a37062b2519741504153b07190219052609750b430409792b660959065b17450a3a093b0627062b291504153b071902190b0a840974376b07660959065b17480b350a3a09370625041719054ba6095906550b34092b0627062b490b0a8))).map Grid.toRows)
private def box30664_3_gram10_run32 : Option (Grid 12) := box30664_3_gram10_run32Rows.map Grid.ofRows
private theorem box30664_3_gram10_run32_eq : (box30664_3_gram10_run0.bind (run row30664Orientation.signs 32 0x9470974094209710941042b7409792b690657194709450a37062b2519741504153b07190219052609750b430409792b660959065b17450a3a093b0627062b291504153b071902190b0a840974376b07660959065b17480b350a3a09370625041719054ba6095906550b34092b0627062b490b0a8)) = box30664_3_gram10_run32 := by decide +kernel

private def box30664_3_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_3_gram10_run32.bind (run row30664Orientation.signs 26 0x9470974094209710941042b7409792b690657194709450a37062b2519741504153b07190219052609750b430409792b660959065))).map Grid.toRows)
private def box30664_3_gram10_run64 : Option (Grid 12) := box30664_3_gram10_run64Rows.map Grid.ofRows
private theorem box30664_3_gram10_run64_eq : (box30664_3_gram10_run32.bind (run row30664Orientation.signs 26 0x9470974094209710941042b7409792b690657194709450a37062b2519741504153b07190219052609750b430409792b660959065)) = box30664_3_gram10_run64 := by decide +kernel

private theorem box30664_3_gram10_run : box30664_3_gram9_left.bind (run row30664Orientation.signs 90 0x9470974094209710941042b7409792b690657194709450a37062b2519741504153b07190219052609750b430409792b660959065b17450a3a093b0627062b291504153b071902190b0a840974376b07660959065b17480b350a3a09370625041719054ba6095906550b34092b0627062b490b0a8609580b350b3b062504154bab0a864b7b0a560955041b49054baa08680b38073b0627062b4906095b0726072504154ba739471947094b492709297b673b6b276) = box30664_3_gram10_run64 :=
  run_from_eq row30664Orientation.signs 32 58 0x9470974094209710941042b7409792b690657194709450a37062b2519741504153b07190219052609750b430409792b660959065b17450a3a093b0627062b291504153b071902190b0a840974376b07660959065b17480b350a3a09370625041719054ba6095906550b34092b0627062b490b0a8609580b350b3b062504154bab0a864b7b0a560955041b49054baa08680b38073b0627062b4906095b0726072504154ba739471947094b492709297b673b6b276 box30664_3_gram10_run0_eq (run_from_eq row30664Orientation.signs 32 26 0x9470974094209710941042b7409792b690657194709450a37062b2519741504153b07190219052609750b430409792b660959065b17450a3a093b0627062b291504153b071902190b0a840974376b07660959065b17480b350a3a09370625041719054ba6095906550b34092b0627062b490b0a8 box30664_3_gram10_run32_eq (box30664_3_gram10_run64_eq))

def box30664_3_gram10 : Tree 12 := .close 90 0x9470974094209710941042b7409792b690657194709450a37062b2519741504153b07190219052609750b430409792b660959065b17450a3a093b0627062b291504153b071902190b0a840974376b07660959065b17480b350a3a09370625041719054ba6095906550b34092b0627062b490b0a8609580b350b3b062504154bab0a864b7b0a560955041b49054baa08680b38073b0627062b4906095b0726072504154ba739471947094b492709297b673b6b276
private theorem box30664_3_gram10_checked : box30664_3_gram10.checkToFrom row30664Orientation.signs (fun _ => false) box30664_3_gram9_left = true :=
  Tree.checkToFrom_close_eq box30664_3_gram10_run (by decide +kernel)

private def box30664_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_3_gram9_right.bind (run row30664Orientation.signs 25 0x607270627642425152905260762064a75096a7b56095709460727062504164b754b797b675b652b6b496b276609464736072))).map Grid.toRows)
private def box30664_3_gram11_run0 : Option (Grid 12) := box30664_3_gram11_run0Rows.map Grid.ofRows
private theorem box30664_3_gram11_run0_eq : (box30664_3_gram9_right.bind (run row30664Orientation.signs 25 0x607270627642425152905260762064a75096a7b56095709460727062504164b754b797b675b652b6b496b276609464736072)) = box30664_3_gram11_run0 := by decide +kernel

private theorem box30664_3_gram11_run : box30664_3_gram9_right.bind (run row30664Orientation.signs 25 0x607270627642425152905260762064a75096a7b56095709460727062504164b754b797b675b652b6b496b276609464736072) = box30664_3_gram11_run0 :=
  box30664_3_gram11_run0_eq

def box30664_3_gram11 : Tree 12 := .close 25 0x607270627642425152905260762064a75096a7b56095709460727062504164b754b797b675b652b6b496b276609464736072
private theorem box30664_3_gram11_checked : box30664_3_gram11.checkToFrom row30664Orientation.signs (fun _ => false) box30664_3_gram9_right = true :=
  Tree.checkToFrom_close_eq box30664_3_gram11_run (by decide +kernel)

def box30664_3_gram9 : Tree 12 := .split 8 0x64ba53a6709497b675b6b596b195b093 6 7 (159796477886776) box30664_3_gram10 box30664_3_gram11
private theorem box30664_3_gram9_checked : box30664_3_gram9.checkToFrom row30664Orientation.signs (fun _ => false) box30664_3_gram8_left = true :=
  Tree.checkToFrom_split_eq box30664_3_gram9_run box30664_3_gram9_left_eq box30664_3_gram9_right_eq box30664_3_gram10_checked box30664_3_gram11_checked

private def box30664_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_3_gram8_right.bind (run row30664Orientation.signs 18 0x10a3a193a093a0539041504140212190312094ba54baa5b853b892b632b6b596b294b492))).map Grid.toRows)
private def box30664_3_gram12_run0 : Option (Grid 12) := box30664_3_gram12_run0Rows.map Grid.ofRows
private theorem box30664_3_gram12_run0_eq : (box30664_3_gram8_right.bind (run row30664Orientation.signs 18 0x10a3a193a093a0539041504140212190312094ba54baa5b853b892b632b6b596b294b492)) = box30664_3_gram12_run0 := by decide +kernel

private theorem box30664_3_gram12_run : box30664_3_gram8_right.bind (run row30664Orientation.signs 18 0x10a3a193a093a0539041504140212190312094ba54baa5b853b892b632b6b596b294b492) = box30664_3_gram12_run0 :=
  box30664_3_gram12_run0_eq

def box30664_3_gram12 : Tree 12 := .close 18 0x10a3a193a093a0539041504140212190312094ba54baa5b853b892b632b6b596b294b492
private theorem box30664_3_gram12_checked : box30664_3_gram12.checkToFrom row30664Orientation.signs (fun _ => false) box30664_3_gram8_right = true :=
  Tree.checkToFrom_close_eq box30664_3_gram12_run (by decide +kernel)

def box30664_3_gram8 : Tree 12 := .split 2 0xb47373b6 9 11 (-157394009894350) box30664_3_gram9 box30664_3_gram12
private theorem box30664_3_gram8_checked : box30664_3_gram8.checkToFrom row30664Orientation.signs (fun _ => false) box30664_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box30664_3_gram8_run box30664_3_gram8_left_eq box30664_3_gram8_right_eq box30664_3_gram9_checked box30664_3_gram12_checked

def box30664_3_gram0 : Tree 12 := .split 12 0xb9a6a6537192974270424290a6b853b82194409240912190 6 7 (113219021286510) box30664_3_gram1 box30664_3_gram8
private theorem box30664_3_gram0_checked : box30664_3_gram0.checkToFrom row30664Orientation.signs (fun _ => false) box30664_3_start = true :=
  Tree.checkToFrom_split_eq box30664_3_gram0_run box30664_3_gram0_left_eq box30664_3_gram0_right_eq box30664_3_gram1_checked box30664_3_gram8_checked

def box30664_3 : CoherenceTree 12 := .box box30664_3_gram0

theorem box30664_3_checked : box30664_3.withAngles row30664Pattern row30664Orientation.signs row30664Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30664Pattern) (s := row30664Orientation.signs) (cuts := row30664Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box30664_3_gram0)
    box30664_3_start_eq box30664_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
