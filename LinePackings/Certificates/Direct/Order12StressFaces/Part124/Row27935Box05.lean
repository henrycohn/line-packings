module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27935Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27935Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27935 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27935_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27935Pattern row27935Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box27935_5_start : Option (Grid 12) := box27935_5_startRows.map Grid.ofRows
private theorem box27935_5_start_eq : (some (angleStart row27935Pattern row27935Cuts (208590549928640, 208959985835573))) = box27935_5_start := by decide +kernel

private def box27935_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_5_start.bind (run row27935Orientation.signs 6 0x739875b3718373b992b7b093))).map Grid.toRows)
private def box27935_5_gram0_run0 : Option (Grid 12) := box27935_5_gram0_run0Rows.map Grid.ofRows
private theorem box27935_5_gram0_run0_eq : (box27935_5_start.bind (run row27935Orientation.signs 6 0x739875b3718373b992b7b093)) = box27935_5_gram0_run0 := by decide +kernel

private theorem box27935_5_gram0_run : box27935_5_start.bind (run row27935Orientation.signs 6 0x739875b3718373b992b7b093) = box27935_5_gram0_run0 :=
  box27935_5_gram0_run0_eq

private def box27935_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27935Orientation.signs box27935_5_gram0_run0 0 0 1 7 (-107941911950034) false).map Grid.toRows)
private def box27935_5_gram0_left : Option (Grid 12) := box27935_5_gram0_leftRows.map Grid.ofRows
private theorem box27935_5_gram0_left_eq : splitChild? row27935Orientation.signs box27935_5_gram0_run0 0 0 1 7 (-107941911950034) false = box27935_5_gram0_left := by decide +kernel

private def box27935_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27935Orientation.signs box27935_5_gram0_run0 0 0 1 7 (-107941911950034) true).map Grid.toRows)
private def box27935_5_gram0_right : Option (Grid 12) := box27935_5_gram0_rightRows.map Grid.ofRows
private theorem box27935_5_gram0_right_eq : splitChild? row27935Orientation.signs box27935_5_gram0_run0 0 0 1 7 (-107941911950034) true = box27935_5_gram0_right := by decide +kernel

private def box27935_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_5_gram0_left.bind (run row27935Orientation.signs 10 0x9273321021909175957392738273907332717031))).map Grid.toRows)
private def box27935_5_gram1_run0 : Option (Grid 12) := box27935_5_gram1_run0Rows.map Grid.ofRows
private theorem box27935_5_gram1_run0_eq : (box27935_5_gram0_left.bind (run row27935Orientation.signs 10 0x9273321021909175957392738273907332717031)) = box27935_5_gram1_run0 := by decide +kernel

private theorem box27935_5_gram1_run : box27935_5_gram0_left.bind (run row27935Orientation.signs 10 0x9273321021909175957392738273907332717031) = box27935_5_gram1_run0 :=
  box27935_5_gram1_run0_eq

private def box27935_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27935Orientation.signs box27935_5_gram1_run0 0 0 1 7 (-132477166587851) false).map Grid.toRows)
private def box27935_5_gram1_left : Option (Grid 12) := box27935_5_gram1_leftRows.map Grid.ofRows
private theorem box27935_5_gram1_left_eq : splitChild? row27935Orientation.signs box27935_5_gram1_run0 0 0 1 7 (-132477166587851) false = box27935_5_gram1_left := by decide +kernel

private def box27935_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27935Orientation.signs box27935_5_gram1_run0 0 0 1 7 (-132477166587851) true).map Grid.toRows)
private def box27935_5_gram1_right : Option (Grid 12) := box27935_5_gram1_rightRows.map Grid.ofRows
private theorem box27935_5_gram1_right_eq : splitChild? row27935Orientation.signs box27935_5_gram1_run0 0 0 1 7 (-132477166587851) true = box27935_5_gram1_right := by decide +kernel

private def box27935_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_5_gram1_left.bind (run row27935Orientation.signs 1 0x7531))).map Grid.toRows)
private def box27935_5_gram2_run0 : Option (Grid 12) := box27935_5_gram2_run0Rows.map Grid.ofRows
private theorem box27935_5_gram2_run0_eq : (box27935_5_gram1_left.bind (run row27935Orientation.signs 1 0x7531)) = box27935_5_gram2_run0 := by decide +kernel

private theorem box27935_5_gram2_run : box27935_5_gram1_left.bind (run row27935Orientation.signs 1 0x7531) = box27935_5_gram2_run0 :=
  box27935_5_gram2_run0_eq

def box27935_5_gram2 : Tree 12 := .close 1 0x7531
private theorem box27935_5_gram2_checked : box27935_5_gram2.checkToFrom row27935Orientation.signs (fun _ => false) box27935_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box27935_5_gram2_run (by decide +kernel)

private def box27935_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_5_gram1_right.bind (run row27935Orientation.signs 23 0x735275323210528752a6a58485b3a2918475a18454815471537121908197847585b375b391739073547153717031))).map Grid.toRows)
private def box27935_5_gram3_run0 : Option (Grid 12) := box27935_5_gram3_run0Rows.map Grid.ofRows
private theorem box27935_5_gram3_run0_eq : (box27935_5_gram1_right.bind (run row27935Orientation.signs 23 0x735275323210528752a6a58485b3a2918475a18454815471537121908197847585b375b391739073547153717031)) = box27935_5_gram3_run0 := by decide +kernel

private theorem box27935_5_gram3_run : box27935_5_gram1_right.bind (run row27935Orientation.signs 23 0x735275323210528752a6a58485b3a2918475a18454815471537121908197847585b375b391739073547153717031) = box27935_5_gram3_run0 :=
  box27935_5_gram3_run0_eq

def box27935_5_gram3 : Tree 12 := .close 23 0x735275323210528752a6a58485b3a2918475a18454815471537121908197847585b375b391739073547153717031
private theorem box27935_5_gram3_checked : box27935_5_gram3.checkToFrom row27935Orientation.signs (fun _ => false) box27935_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box27935_5_gram3_run (by decide +kernel)

def box27935_5_gram1 : Tree 12 := .split 10 0x9273321021909175957392738273907332717031 1 7 (-132477166587851) box27935_5_gram2 box27935_5_gram3
private theorem box27935_5_gram1_checked : box27935_5_gram1.checkToFrom row27935Orientation.signs (fun _ => false) box27935_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box27935_5_gram1_run box27935_5_gram1_left_eq box27935_5_gram1_right_eq box27935_5_gram2_checked box27935_5_gram3_checked

private def box27935_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_5_gram0_right.bind (run row27935Orientation.signs 32 0x8297b287927332b08297b287a7939273b073a391709132b08297b287a184927391738173b0739073709132b071988297b2739273827391738173b0739073703132b07198437591738173b07354717031))).map Grid.toRows)
private def box27935_5_gram4_run0 : Option (Grid 12) := box27935_5_gram4_run0Rows.map Grid.ofRows
private theorem box27935_5_gram4_run0_eq : (box27935_5_gram0_right.bind (run row27935Orientation.signs 32 0x8297b287927332b08297b287a7939273b073a391709132b08297b287a184927391738173b0739073709132b071988297b2739273827391738173b0739073703132b07198437591738173b07354717031)) = box27935_5_gram4_run0 := by decide +kernel

private def box27935_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_5_gram4_run0.bind (run row27935Orientation.signs 8 0x8297b287927332b08297b287a7939273))).map Grid.toRows)
private def box27935_5_gram4_run32 : Option (Grid 12) := box27935_5_gram4_run32Rows.map Grid.ofRows
private theorem box27935_5_gram4_run32_eq : (box27935_5_gram4_run0.bind (run row27935Orientation.signs 8 0x8297b287927332b08297b287a7939273)) = box27935_5_gram4_run32 := by decide +kernel

private theorem box27935_5_gram4_run : box27935_5_gram0_right.bind (run row27935Orientation.signs 40 0x8297b287927332b08297b287a7939273b073a391709132b08297b287a184927391738173b0739073709132b071988297b2739273827391738173b0739073703132b07198437591738173b07354717031) = box27935_5_gram4_run32 :=
  run_from_eq row27935Orientation.signs 32 8 0x8297b287927332b08297b287a7939273b073a391709132b08297b287a184927391738173b0739073709132b071988297b2739273827391738173b0739073703132b07198437591738173b07354717031 box27935_5_gram4_run0_eq (box27935_5_gram4_run32_eq)

private def box27935_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27935Orientation.signs box27935_5_gram4_run32 0 0 1 7 (-87160126683952) false).map Grid.toRows)
private def box27935_5_gram4_left : Option (Grid 12) := box27935_5_gram4_leftRows.map Grid.ofRows
private theorem box27935_5_gram4_left_eq : splitChild? row27935Orientation.signs box27935_5_gram4_run32 0 0 1 7 (-87160126683952) false = box27935_5_gram4_left := by decide +kernel

private def box27935_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27935Orientation.signs box27935_5_gram4_run32 0 0 1 7 (-87160126683952) true).map Grid.toRows)
private def box27935_5_gram4_right : Option (Grid 12) := box27935_5_gram4_rightRows.map Grid.ofRows
private theorem box27935_5_gram4_right_eq : splitChild? row27935Orientation.signs box27935_5_gram4_run32 0 0 1 7 (-87160126683952) true = box27935_5_gram4_right := by decide +kernel

private def box27935_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_5_gram4_left.bind (run row27935Orientation.signs 32 0x715353727352753232b0b287528752a6a265a58485b3a562a29154715371219084b7b4978297528752a6a584a17485b375b3a7939273a391a2915481b47194715471537132b021908297b287a184a17475b384739273b17391738173b073907353714371703132b0))).map Grid.toRows)
private def box27935_5_gram5_run0 : Option (Grid 12) := box27935_5_gram5_run0Rows.map Grid.ofRows
private theorem box27935_5_gram5_run0_eq : (box27935_5_gram4_left.bind (run row27935Orientation.signs 32 0x715353727352753232b0b287528752a6a265a58485b3a562a29154715371219084b7b4978297528752a6a584a17485b375b3a7939273a391a2915481b47194715471537132b021908297b287a184a17475b384739273b17391738173b073907353714371703132b0)) = box27935_5_gram5_run0 := by decide +kernel

private def box27935_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_5_gram5_run0.bind (run row27935Orientation.signs 20 0x715353727352753232b0b287528752a6a265a58485b3a562a29154715371219084b7b49782975287))).map Grid.toRows)
private def box27935_5_gram5_run32 : Option (Grid 12) := box27935_5_gram5_run32Rows.map Grid.ofRows
private theorem box27935_5_gram5_run32_eq : (box27935_5_gram5_run0.bind (run row27935Orientation.signs 20 0x715353727352753232b0b287528752a6a265a58485b3a562a29154715371219084b7b49782975287)) = box27935_5_gram5_run32 := by decide +kernel

private theorem box27935_5_gram5_run : box27935_5_gram4_left.bind (run row27935Orientation.signs 52 0x715353727352753232b0b287528752a6a265a58485b3a562a29154715371219084b7b4978297528752a6a584a17485b375b3a7939273a391a2915481b47194715471537132b021908297b287a184a17475b384739273b17391738173b073907353714371703132b0) = box27935_5_gram5_run32 :=
  run_from_eq row27935Orientation.signs 32 20 0x715353727352753232b0b287528752a6a265a58485b3a562a29154715371219084b7b4978297528752a6a584a17485b375b3a7939273a391a2915481b47194715471537132b021908297b287a184a17475b384739273b17391738173b073907353714371703132b0 box27935_5_gram5_run0_eq (box27935_5_gram5_run32_eq)

def box27935_5_gram5 : Tree 12 := .close 52 0x715353727352753232b0b287528752a6a265a58485b3a562a29154715371219084b7b4978297528752a6a584a17485b375b3a7939273a391a2915481b47194715471537132b021908297b287a184a17475b384739273b17391738173b073907353714371703132b0
private theorem box27935_5_gram5_checked : box27935_5_gram5.checkToFrom row27935Orientation.signs (fun _ => false) box27935_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box27935_5_gram5_run (by decide +kernel)

private def box27935_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_5_gram4_right.bind (run row27935Orientation.signs 32 0x735232b052a6a265a584b273a562a2915471219084b7b4975287a17485b375b3a79392738273a3919481b4719471537132b0b19871988197b287a18475b3847391738173b0739073537143717031))).map Grid.toRows)
private def box27935_5_gram6_run0 : Option (Grid 12) := box27935_5_gram6_run0Rows.map Grid.ofRows
private theorem box27935_5_gram6_run0_eq : (box27935_5_gram4_right.bind (run row27935Orientation.signs 32 0x735232b052a6a265a584b273a562a2915471219084b7b4975287a17485b375b3a79392738273a3919481b4719471537132b0b19871988197b287a18475b3847391738173b0739073537143717031)) = box27935_5_gram6_run0 := by decide +kernel

private def box27935_5_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_5_gram6_run0.bind (run row27935Orientation.signs 7 0x735232b052a6a265a584b273a562))).map Grid.toRows)
private def box27935_5_gram6_run32 : Option (Grid 12) := box27935_5_gram6_run32Rows.map Grid.ofRows
private theorem box27935_5_gram6_run32_eq : (box27935_5_gram6_run0.bind (run row27935Orientation.signs 7 0x735232b052a6a265a584b273a562)) = box27935_5_gram6_run32 := by decide +kernel

private theorem box27935_5_gram6_run : box27935_5_gram4_right.bind (run row27935Orientation.signs 39 0x735232b052a6a265a584b273a562a2915471219084b7b4975287a17485b375b3a79392738273a3919481b4719471537132b0b19871988197b287a18475b3847391738173b0739073537143717031) = box27935_5_gram6_run32 :=
  run_from_eq row27935Orientation.signs 32 7 0x735232b052a6a265a584b273a562a2915471219084b7b4975287a17485b375b3a79392738273a3919481b4719471537132b0b19871988197b287a18475b3847391738173b0739073537143717031 box27935_5_gram6_run0_eq (box27935_5_gram6_run32_eq)

def box27935_5_gram6 : Tree 12 := .close 39 0x735232b052a6a265a584b273a562a2915471219084b7b4975287a17485b375b3a79392738273a3919481b4719471537132b0b19871988197b287a18475b3847391738173b0739073537143717031
private theorem box27935_5_gram6_checked : box27935_5_gram6.checkToFrom row27935Orientation.signs (fun _ => false) box27935_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box27935_5_gram6_run (by decide +kernel)

def box27935_5_gram4 : Tree 12 := .split 40 0x8297b287927332b08297b287a7939273b073a391709132b08297b287a184927391738173b0739073709132b071988297b2739273827391738173b0739073703132b07198437591738173b07354717031 1 7 (-87160126683952) box27935_5_gram5 box27935_5_gram6
private theorem box27935_5_gram4_checked : box27935_5_gram4.checkToFrom row27935Orientation.signs (fun _ => false) box27935_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27935_5_gram4_run box27935_5_gram4_left_eq box27935_5_gram4_right_eq box27935_5_gram5_checked box27935_5_gram6_checked

def box27935_5_gram0 : Tree 12 := .split 6 0x739875b3718373b992b7b093 1 7 (-107941911950034) box27935_5_gram1 box27935_5_gram4
private theorem box27935_5_gram0_checked : box27935_5_gram0.checkToFrom row27935Orientation.signs (fun _ => false) box27935_5_start = true :=
  Tree.checkToFrom_split_eq box27935_5_gram0_run box27935_5_gram0_left_eq box27935_5_gram0_right_eq box27935_5_gram1_checked box27935_5_gram4_checked

def box27935_5 : CoherenceTree 12 := .box box27935_5_gram0

theorem box27935_5_checked : box27935_5.withAngles row27935Pattern row27935Orientation.signs row27935Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27935Pattern) (s := row27935Orientation.signs) (cuts := row27935Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27935_5_gram0)
    box27935_5_start_eq box27935_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
