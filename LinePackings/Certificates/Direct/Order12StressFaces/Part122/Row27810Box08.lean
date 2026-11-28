module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27810Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27810Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27810 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27810_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27810Pattern row27810Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box27810_8_start : Option (Grid 12) := box27810_8_startRows.map Grid.ofRows
private theorem box27810_8_start_eq : (some (angleStart row27810Pattern row27810Cuts (208590549928640, 208959985835573))) = box27810_8_start := by decide +kernel

private def box27810_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_8_start.bind (run row27810Orientation.signs 6 0x87a170317395715484a173a1))).map Grid.toRows)
private def box27810_8_gram0_run0 : Option (Grid 12) := box27810_8_gram0_run0Rows.map Grid.ofRows
private theorem box27810_8_gram0_run0_eq : (box27810_8_start.bind (run row27810Orientation.signs 6 0x87a170317395715484a173a1)) = box27810_8_gram0_run0 := by decide +kernel

private theorem box27810_8_gram0_run : box27810_8_start.bind (run row27810Orientation.signs 6 0x87a170317395715484a173a1) = box27810_8_gram0_run0 :=
  box27810_8_gram0_run0_eq

private def box27810_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_8_gram0_run0 0 0 0 7 (136390466445508) false).map Grid.toRows)
private def box27810_8_gram0_left : Option (Grid 12) := box27810_8_gram0_leftRows.map Grid.ofRows
private theorem box27810_8_gram0_left_eq : splitChild? row27810Orientation.signs box27810_8_gram0_run0 0 0 0 7 (136390466445508) false = box27810_8_gram0_left := by decide +kernel

private def box27810_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_8_gram0_run0 0 0 0 7 (136390466445508) true).map Grid.toRows)
private def box27810_8_gram0_right : Option (Grid 12) := box27810_8_gram0_rightRows.map Grid.ofRows
private theorem box27810_8_gram0_right_eq : splitChild? row27810Orientation.signs box27810_8_gram0_run0 0 0 0 7 (136390466445508) true = box27810_8_gram0_right := by decide +kernel

private def box27810_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_8_gram0_left.bind (run row27810Orientation.signs 4 0x7320731070317310))).map Grid.toRows)
private def box27810_8_gram1_run0 : Option (Grid 12) := box27810_8_gram1_run0Rows.map Grid.ofRows
private theorem box27810_8_gram1_run0_eq : (box27810_8_gram0_left.bind (run row27810Orientation.signs 4 0x7320731070317310)) = box27810_8_gram1_run0 := by decide +kernel

private theorem box27810_8_gram1_run : box27810_8_gram0_left.bind (run row27810Orientation.signs 4 0x7320731070317310) = box27810_8_gram1_run0 :=
  box27810_8_gram1_run0_eq

def box27810_8_gram1 : Tree 12 := .close 4 0x7320731070317310
private theorem box27810_8_gram1_checked : box27810_8_gram1.checkToFrom row27810Orientation.signs (fun _ => false) box27810_8_gram0_left = true :=
  Tree.checkToFrom_close_eq box27810_8_gram1_run (by decide +kernel)

private def box27810_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_8_gram0_right.bind (run row27810Orientation.signs 3 0x739553717320))).map Grid.toRows)
private def box27810_8_gram2_run0 : Option (Grid 12) := box27810_8_gram2_run0Rows.map Grid.ofRows
private theorem box27810_8_gram2_run0_eq : (box27810_8_gram0_right.bind (run row27810Orientation.signs 3 0x739553717320)) = box27810_8_gram2_run0 := by decide +kernel

private theorem box27810_8_gram2_run : box27810_8_gram0_right.bind (run row27810Orientation.signs 3 0x739553717320) = box27810_8_gram2_run0 :=
  box27810_8_gram2_run0_eq

private def box27810_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_8_gram2_run0 0 0 0 7 (157579022416797) false).map Grid.toRows)
private def box27810_8_gram2_left : Option (Grid 12) := box27810_8_gram2_leftRows.map Grid.ofRows
private theorem box27810_8_gram2_left_eq : splitChild? row27810Orientation.signs box27810_8_gram2_run0 0 0 0 7 (157579022416797) false = box27810_8_gram2_left := by decide +kernel

private def box27810_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_8_gram2_run0 0 0 0 7 (157579022416797) true).map Grid.toRows)
private def box27810_8_gram2_right : Option (Grid 12) := box27810_8_gram2_rightRows.map Grid.ofRows
private theorem box27810_8_gram2_right_eq : splitChild? row27810Orientation.signs box27810_8_gram2_run0 0 0 0 7 (157579022416797) true = box27810_8_gram2_right := by decide +kernel

private theorem box27810_8_gram3_run : box27810_8_gram2_left.bind (run row27810Orientation.signs 0 0x0) = box27810_8_gram2_left :=
  run_from_zero row27810Orientation.signs 0 box27810_8_gram2_left

private def box27810_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_8_gram2_left 0 0 0 7 (146984744431152) false).map Grid.toRows)
private def box27810_8_gram3_left : Option (Grid 12) := box27810_8_gram3_leftRows.map Grid.ofRows
private theorem box27810_8_gram3_left_eq : splitChild? row27810Orientation.signs box27810_8_gram2_left 0 0 0 7 (146984744431152) false = box27810_8_gram3_left := by decide +kernel

private def box27810_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_8_gram2_left 0 0 0 7 (146984744431152) true).map Grid.toRows)
private def box27810_8_gram3_right : Option (Grid 12) := box27810_8_gram3_rightRows.map Grid.ofRows
private theorem box27810_8_gram3_right_eq : splitChild? row27810Orientation.signs box27810_8_gram2_left 0 0 0 7 (146984744431152) true = box27810_8_gram3_right := by decide +kernel

private def box27810_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_8_gram3_left.bind (run row27810Orientation.signs 1 0x7310))).map Grid.toRows)
private def box27810_8_gram4_run0 : Option (Grid 12) := box27810_8_gram4_run0Rows.map Grid.ofRows
private theorem box27810_8_gram4_run0_eq : (box27810_8_gram3_left.bind (run row27810Orientation.signs 1 0x7310)) = box27810_8_gram4_run0 := by decide +kernel

private theorem box27810_8_gram4_run : box27810_8_gram3_left.bind (run row27810Orientation.signs 1 0x7310) = box27810_8_gram4_run0 :=
  box27810_8_gram4_run0_eq

def box27810_8_gram4 : Tree 12 := .close 1 0x7310
private theorem box27810_8_gram4_checked : box27810_8_gram4.checkToFrom row27810Orientation.signs (fun _ => false) box27810_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box27810_8_gram4_run (by decide +kernel)

private def box27810_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_8_gram3_right.bind (run row27810Orientation.signs 25 0x8193987487a184a18193987487a184a18193987487a184a18193987487a184a18193987487a1819391a4a974987497317320))).map Grid.toRows)
private def box27810_8_gram5_run0 : Option (Grid 12) := box27810_8_gram5_run0Rows.map Grid.ofRows
private theorem box27810_8_gram5_run0_eq : (box27810_8_gram3_right.bind (run row27810Orientation.signs 25 0x8193987487a184a18193987487a184a18193987487a184a18193987487a184a18193987487a1819391a4a974987497317320)) = box27810_8_gram5_run0 := by decide +kernel

private theorem box27810_8_gram5_run : box27810_8_gram3_right.bind (run row27810Orientation.signs 25 0x8193987487a184a18193987487a184a18193987487a184a18193987487a184a18193987487a1819391a4a974987497317320) = box27810_8_gram5_run0 :=
  box27810_8_gram5_run0_eq

private def box27810_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_8_gram5_run0 0 0 0 7 (152281883423974) false).map Grid.toRows)
private def box27810_8_gram5_left : Option (Grid 12) := box27810_8_gram5_leftRows.map Grid.ofRows
private theorem box27810_8_gram5_left_eq : splitChild? row27810Orientation.signs box27810_8_gram5_run0 0 0 0 7 (152281883423974) false = box27810_8_gram5_left := by decide +kernel

private def box27810_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_8_gram5_run0 0 0 0 7 (152281883423974) true).map Grid.toRows)
private def box27810_8_gram5_right : Option (Grid 12) := box27810_8_gram5_rightRows.map Grid.ofRows
private theorem box27810_8_gram5_right_eq : splitChild? row27810Orientation.signs box27810_8_gram5_run0 0 0 0 7 (152281883423974) true = box27810_8_gram5_right := by decide +kernel

private def box27810_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_8_gram5_left.bind (run row27810Orientation.signs 1 0x7310))).map Grid.toRows)
private def box27810_8_gram6_run0 : Option (Grid 12) := box27810_8_gram6_run0Rows.map Grid.ofRows
private theorem box27810_8_gram6_run0_eq : (box27810_8_gram5_left.bind (run row27810Orientation.signs 1 0x7310)) = box27810_8_gram6_run0 := by decide +kernel

private theorem box27810_8_gram6_run : box27810_8_gram5_left.bind (run row27810Orientation.signs 1 0x7310) = box27810_8_gram6_run0 :=
  box27810_8_gram6_run0_eq

def box27810_8_gram6 : Tree 12 := .close 1 0x7310
private theorem box27810_8_gram6_checked : box27810_8_gram6.checkToFrom row27810Orientation.signs (fun _ => false) box27810_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box27810_8_gram6_run (by decide +kernel)

private def box27810_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_8_gram5_right.bind (run row27810Orientation.signs 32 0x2186617521656184819382718640762086b996b898b68265608498748073607287a184a19640864086b996b876856084987480648193607287a185a184a19640864086b996b87685608498748193807387a185a184a19640864086b996b8608498748193807387a184a196408640213086b996b860849874819352738073975387a184a18571537132709640864086b996b86084987481938073975387a184a1964086407395608498748193807387a184a19874819397535371864073956084987480739753607287a184a1537140717320))).map Grid.toRows)
private def box27810_8_gram7_run0 : Option (Grid 12) := box27810_8_gram7_run0Rows.map Grid.ofRows
private theorem box27810_8_gram7_run0_eq : (box27810_8_gram5_right.bind (run row27810Orientation.signs 32 0x2186617521656184819382718640762086b996b898b68265608498748073607287a184a19640864086b996b876856084987480648193607287a185a184a19640864086b996b87685608498748193807387a185a184a19640864086b996b8608498748193807387a184a196408640213086b996b860849874819352738073975387a184a18571537132709640864086b996b86084987481938073975387a184a1964086407395608498748193807387a184a19874819397535371864073956084987480739753607287a184a1537140717320)) = box27810_8_gram7_run0 := by decide +kernel

private def box27810_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_8_gram7_run0.bind (run row27810Orientation.signs 32 0x2186617521656184819382718640762086b996b898b68265608498748073607287a184a19640864086b996b876856084987480648193607287a185a184a19640864086b996b87685608498748193807387a185a184a19640864086b996b8608498748193807387a184a196408640213086b996b860849874819352738073975387a184a18571537132709640864086b996b8))).map Grid.toRows)
private def box27810_8_gram7_run32 : Option (Grid 12) := box27810_8_gram7_run32Rows.map Grid.ofRows
private theorem box27810_8_gram7_run32_eq : (box27810_8_gram7_run0.bind (run row27810Orientation.signs 32 0x2186617521656184819382718640762086b996b898b68265608498748073607287a184a19640864086b996b876856084987480648193607287a185a184a19640864086b996b87685608498748193807387a185a184a19640864086b996b8608498748193807387a184a196408640213086b996b860849874819352738073975387a184a18571537132709640864086b996b8)) = box27810_8_gram7_run32 := by decide +kernel

private def box27810_8_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_8_gram7_run32.bind (run row27810Orientation.signs 32 0x2186617521656184819382718640762086b996b898b68265608498748073607287a184a19640864086b996b876856084987480648193607287a185a184a19640864086b996b87685608498748193807387a1))).map Grid.toRows)
private def box27810_8_gram7_run64 : Option (Grid 12) := box27810_8_gram7_run64Rows.map Grid.ofRows
private theorem box27810_8_gram7_run64_eq : (box27810_8_gram7_run32.bind (run row27810Orientation.signs 32 0x2186617521656184819382718640762086b996b898b68265608498748073607287a184a19640864086b996b876856084987480648193607287a185a184a19640864086b996b87685608498748193807387a1)) = box27810_8_gram7_run64 := by decide +kernel

private def box27810_8_gram7_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_8_gram7_run64.bind (run row27810Orientation.signs 9 0x2186617521656184819382718640762086b9))).map Grid.toRows)
private def box27810_8_gram7_run96 : Option (Grid 12) := box27810_8_gram7_run96Rows.map Grid.ofRows
private theorem box27810_8_gram7_run96_eq : (box27810_8_gram7_run64.bind (run row27810Orientation.signs 9 0x2186617521656184819382718640762086b9)) = box27810_8_gram7_run96 := by decide +kernel

private theorem box27810_8_gram7_run : box27810_8_gram5_right.bind (run row27810Orientation.signs 105 0x2186617521656184819382718640762086b996b898b68265608498748073607287a184a19640864086b996b876856084987480648193607287a185a184a19640864086b996b87685608498748193807387a185a184a19640864086b996b8608498748193807387a184a196408640213086b996b860849874819352738073975387a184a18571537132709640864086b996b86084987481938073975387a184a1964086407395608498748193807387a184a19874819397535371864073956084987480739753607287a184a1537140717320) = box27810_8_gram7_run96 :=
  run_from_eq row27810Orientation.signs 32 73 0x2186617521656184819382718640762086b996b898b68265608498748073607287a184a19640864086b996b876856084987480648193607287a185a184a19640864086b996b87685608498748193807387a185a184a19640864086b996b8608498748193807387a184a196408640213086b996b860849874819352738073975387a184a18571537132709640864086b996b86084987481938073975387a184a1964086407395608498748193807387a184a19874819397535371864073956084987480739753607287a184a1537140717320 box27810_8_gram7_run0_eq (run_from_eq row27810Orientation.signs 32 41 0x2186617521656184819382718640762086b996b898b68265608498748073607287a184a19640864086b996b876856084987480648193607287a185a184a19640864086b996b87685608498748193807387a185a184a19640864086b996b8608498748193807387a184a196408640213086b996b860849874819352738073975387a184a18571537132709640864086b996b8 box27810_8_gram7_run32_eq (run_from_eq row27810Orientation.signs 32 9 0x2186617521656184819382718640762086b996b898b68265608498748073607287a184a19640864086b996b876856084987480648193607287a185a184a19640864086b996b87685608498748193807387a1 box27810_8_gram7_run64_eq (box27810_8_gram7_run96_eq)))

def box27810_8_gram7 : Tree 12 := .close 105 0x2186617521656184819382718640762086b996b898b68265608498748073607287a184a19640864086b996b876856084987480648193607287a185a184a19640864086b996b87685608498748193807387a185a184a19640864086b996b8608498748193807387a184a196408640213086b996b860849874819352738073975387a184a18571537132709640864086b996b86084987481938073975387a184a1964086407395608498748193807387a184a19874819397535371864073956084987480739753607287a184a1537140717320
private theorem box27810_8_gram7_checked : box27810_8_gram7.checkToFrom row27810Orientation.signs (fun _ => false) box27810_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box27810_8_gram7_run (by decide +kernel)

def box27810_8_gram5 : Tree 12 := .split 25 0x8193987487a184a18193987487a184a18193987487a184a18193987487a184a18193987487a1819391a4a974987497317320 0 7 (152281883423974) box27810_8_gram6 box27810_8_gram7
private theorem box27810_8_gram5_checked : box27810_8_gram5.checkToFrom row27810Orientation.signs (fun _ => false) box27810_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box27810_8_gram5_run box27810_8_gram5_left_eq box27810_8_gram5_right_eq box27810_8_gram6_checked box27810_8_gram7_checked

def box27810_8_gram3 : Tree 12 := .split 0 0x0 0 7 (146984744431152) box27810_8_gram4 box27810_8_gram5
private theorem box27810_8_gram3_checked : box27810_8_gram3.checkToFrom row27810Orientation.signs (fun _ => false) box27810_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box27810_8_gram3_run box27810_8_gram3_left_eq box27810_8_gram3_right_eq box27810_8_gram4_checked box27810_8_gram5_checked

private def box27810_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_8_gram2_right.bind (run row27810Orientation.signs 32 0xa098a08798b6a9749874806497838073607287a184a196408640762086b996b87685608498748064819397838073607287a185a184a19640864086b996b87685608498748193807387a185a184a185719640864086b996b860849874819380739753905387a184a15371964086406084987481938073607287a184a17395709498749574a054819397537653905387a184a153718640634063207395987495745074817397536072764243a1a371537180715071407132707320))).map Grid.toRows)
private def box27810_8_gram8_run0 : Option (Grid 12) := box27810_8_gram8_run0Rows.map Grid.ofRows
private theorem box27810_8_gram8_run0_eq : (box27810_8_gram2_right.bind (run row27810Orientation.signs 32 0xa098a08798b6a9749874806497838073607287a184a196408640762086b996b87685608498748064819397838073607287a185a184a19640864086b996b87685608498748193807387a185a184a185719640864086b996b860849874819380739753905387a184a15371964086406084987481938073607287a184a17395709498749574a054819397537653905387a184a153718640634063207395987495745074817397536072764243a1a371537180715071407132707320)) = box27810_8_gram8_run0 := by decide +kernel

private def box27810_8_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_8_gram8_run0.bind (run row27810Orientation.signs 32 0xa098a08798b6a9749874806497838073607287a184a196408640762086b996b87685608498748064819397838073607287a185a184a19640864086b996b87685608498748193807387a185a184a185719640864086b996b860849874819380739753905387a184a15371964086406084987481938073607287a1))).map Grid.toRows)
private def box27810_8_gram8_run32 : Option (Grid 12) := box27810_8_gram8_run32Rows.map Grid.ofRows
private theorem box27810_8_gram8_run32_eq : (box27810_8_gram8_run0.bind (run row27810Orientation.signs 32 0xa098a08798b6a9749874806497838073607287a184a196408640762086b996b87685608498748064819397838073607287a185a184a19640864086b996b87685608498748193807387a185a184a185719640864086b996b860849874819380739753905387a184a15371964086406084987481938073607287a1)) = box27810_8_gram8_run32 := by decide +kernel

private def box27810_8_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_8_gram8_run32.bind (run row27810Orientation.signs 29 0xa098a08798b6a9749874806497838073607287a184a196408640762086b996b87685608498748064819397838073607287a185a184a196408640))).map Grid.toRows)
private def box27810_8_gram8_run64 : Option (Grid 12) := box27810_8_gram8_run64Rows.map Grid.ofRows
private theorem box27810_8_gram8_run64_eq : (box27810_8_gram8_run32.bind (run row27810Orientation.signs 29 0xa098a08798b6a9749874806497838073607287a184a196408640762086b996b87685608498748064819397838073607287a185a184a196408640)) = box27810_8_gram8_run64 := by decide +kernel

private theorem box27810_8_gram8_run : box27810_8_gram2_right.bind (run row27810Orientation.signs 93 0xa098a08798b6a9749874806497838073607287a184a196408640762086b996b87685608498748064819397838073607287a185a184a19640864086b996b87685608498748193807387a185a184a185719640864086b996b860849874819380739753905387a184a15371964086406084987481938073607287a184a17395709498749574a054819397537653905387a184a153718640634063207395987495745074817397536072764243a1a371537180715071407132707320) = box27810_8_gram8_run64 :=
  run_from_eq row27810Orientation.signs 32 61 0xa098a08798b6a9749874806497838073607287a184a196408640762086b996b87685608498748064819397838073607287a185a184a19640864086b996b87685608498748193807387a185a184a185719640864086b996b860849874819380739753905387a184a15371964086406084987481938073607287a184a17395709498749574a054819397537653905387a184a153718640634063207395987495745074817397536072764243a1a371537180715071407132707320 box27810_8_gram8_run0_eq (run_from_eq row27810Orientation.signs 32 29 0xa098a08798b6a9749874806497838073607287a184a196408640762086b996b87685608498748064819397838073607287a185a184a19640864086b996b87685608498748193807387a185a184a185719640864086b996b860849874819380739753905387a184a15371964086406084987481938073607287a1 box27810_8_gram8_run32_eq (box27810_8_gram8_run64_eq))

def box27810_8_gram8 : Tree 12 := .close 93 0xa098a08798b6a9749874806497838073607287a184a196408640762086b996b87685608498748064819397838073607287a185a184a19640864086b996b87685608498748193807387a185a184a185719640864086b996b860849874819380739753905387a184a15371964086406084987481938073607287a184a17395709498749574a054819397537653905387a184a153718640634063207395987495745074817397536072764243a1a371537180715071407132707320
private theorem box27810_8_gram8_checked : box27810_8_gram8.checkToFrom row27810Orientation.signs (fun _ => false) box27810_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box27810_8_gram8_run (by decide +kernel)

def box27810_8_gram2 : Tree 12 := .split 3 0x739553717320 0 7 (157579022416797) box27810_8_gram3 box27810_8_gram8
private theorem box27810_8_gram2_checked : box27810_8_gram2.checkToFrom row27810Orientation.signs (fun _ => false) box27810_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box27810_8_gram2_run box27810_8_gram2_left_eq box27810_8_gram2_right_eq box27810_8_gram3_checked box27810_8_gram8_checked

def box27810_8_gram0 : Tree 12 := .split 6 0x87a170317395715484a173a1 0 7 (136390466445508) box27810_8_gram1 box27810_8_gram2
private theorem box27810_8_gram0_checked : box27810_8_gram0.checkToFrom row27810Orientation.signs (fun _ => false) box27810_8_start = true :=
  Tree.checkToFrom_split_eq box27810_8_gram0_run box27810_8_gram0_left_eq box27810_8_gram0_right_eq box27810_8_gram1_checked box27810_8_gram2_checked

def box27810_8 : CoherenceTree 12 := .box box27810_8_gram0

theorem box27810_8_checked : box27810_8.withAngles row27810Pattern row27810Orientation.signs row27810Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27810Pattern) (s := row27810Orientation.signs) (cuts := row27810Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27810_8_gram0)
    box27810_8_start_eq box27810_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
