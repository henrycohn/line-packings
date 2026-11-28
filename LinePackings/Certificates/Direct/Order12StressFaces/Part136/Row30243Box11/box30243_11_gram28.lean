module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box11.Bounds

/-! # Gram checks for row 30243 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30243_11_gram28_run : box30243_11_gram0_right.bind (run row30243Orientation.signs 0 0x0) = box30243_11_gram0_right :=
  run_from_zero row30243Orientation.signs 0 box30243_11_gram0_right

private def box30243_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_11_gram0_right 0 0 3 4 (137605077452749) false).map Grid.toRows)
private def box30243_11_gram28_left : Option (Grid 12) := box30243_11_gram28_leftRows.map Grid.ofRows
private theorem box30243_11_gram28_left_eq : splitChild? row30243Orientation.signs box30243_11_gram0_right 0 0 3 4 (137605077452749) false = box30243_11_gram28_left := by decide +kernel

private def box30243_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_11_gram0_right 0 0 3 4 (137605077452749) true).map Grid.toRows)
private def box30243_11_gram28_right : Option (Grid 12) := box30243_11_gram28_rightRows.map Grid.ofRows
private theorem box30243_11_gram28_right_eq : splitChild? row30243Orientation.signs box30243_11_gram0_right 0 0 3 4 (137605077452749) true = box30243_11_gram28_right := by decide +kernel

private theorem box30243_11_gram29_run : box30243_11_gram28_left.bind (run row30243Orientation.signs 0 0x0) = box30243_11_gram28_left :=
  run_from_zero row30243Orientation.signs 0 box30243_11_gram28_left

private def box30243_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_11_gram28_left 0 0 1 3 (82842560680352) false).map Grid.toRows)
private def box30243_11_gram29_left : Option (Grid 12) := box30243_11_gram29_leftRows.map Grid.ofRows
private theorem box30243_11_gram29_left_eq : splitChild? row30243Orientation.signs box30243_11_gram28_left 0 0 1 3 (82842560680352) false = box30243_11_gram29_left := by decide +kernel

private def box30243_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_11_gram28_left 0 0 1 3 (82842560680352) true).map Grid.toRows)
private def box30243_11_gram29_right : Option (Grid 12) := box30243_11_gram29_rightRows.map Grid.ofRows
private theorem box30243_11_gram29_right_eq : splitChild? row30243Orientation.signs box30243_11_gram28_left 0 0 1 3 (82842560680352) true = box30243_11_gram29_right := by decide +kernel

private def box30243_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_11_gram29_left.bind (run row30243Orientation.signs 1 0x7183))).map Grid.toRows)
private def box30243_11_gram30_run0 : Option (Grid 12) := box30243_11_gram30_run0Rows.map Grid.ofRows
private theorem box30243_11_gram30_run0_eq : (box30243_11_gram29_left.bind (run row30243Orientation.signs 1 0x7183)) = box30243_11_gram30_run0 := by decide +kernel

private theorem box30243_11_gram30_run : box30243_11_gram29_left.bind (run row30243Orientation.signs 1 0x7183) = box30243_11_gram30_run0 :=
  box30243_11_gram30_run0_eq

private def box30243_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_11_gram30_run0 0 0 3 4 (102297059168270) false).map Grid.toRows)
private def box30243_11_gram30_left : Option (Grid 12) := box30243_11_gram30_leftRows.map Grid.ofRows
private theorem box30243_11_gram30_left_eq : splitChild? row30243Orientation.signs box30243_11_gram30_run0 0 0 3 4 (102297059168270) false = box30243_11_gram30_left := by decide +kernel

private def box30243_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_11_gram30_run0 0 0 3 4 (102297059168270) true).map Grid.toRows)
private def box30243_11_gram30_right : Option (Grid 12) := box30243_11_gram30_rightRows.map Grid.ofRows
private theorem box30243_11_gram30_right_eq : splitChild? row30243Orientation.signs box30243_11_gram30_run0 0 0 3 4 (102297059168270) true = box30243_11_gram30_right := by decide +kernel

private def box30243_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_11_gram30_left.bind (run row30243Orientation.signs 1 0x5483))).map Grid.toRows)
private def box30243_11_gram31_run0 : Option (Grid 12) := box30243_11_gram31_run0Rows.map Grid.ofRows
private theorem box30243_11_gram31_run0_eq : (box30243_11_gram30_left.bind (run row30243Orientation.signs 1 0x5483)) = box30243_11_gram31_run0 := by decide +kernel

private theorem box30243_11_gram31_run : box30243_11_gram30_left.bind (run row30243Orientation.signs 1 0x5483) = box30243_11_gram31_run0 :=
  box30243_11_gram31_run0_eq

private def box30243_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_11_gram31_run0 0 0 1 3 (54169265542725) false).map Grid.toRows)
private def box30243_11_gram31_left : Option (Grid 12) := box30243_11_gram31_leftRows.map Grid.ofRows
private theorem box30243_11_gram31_left_eq : splitChild? row30243Orientation.signs box30243_11_gram31_run0 0 0 1 3 (54169265542725) false = box30243_11_gram31_left := by decide +kernel

private def box30243_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_11_gram31_run0 0 0 1 3 (54169265542725) true).map Grid.toRows)
private def box30243_11_gram31_right : Option (Grid 12) := box30243_11_gram31_rightRows.map Grid.ofRows
private theorem box30243_11_gram31_right_eq : splitChild? row30243Orientation.signs box30243_11_gram31_run0 0 0 1 3 (54169265542725) true = box30243_11_gram31_right := by decide +kernel

private def box30243_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_11_gram31_left.bind (run row30243Orientation.signs 10 0x9143938191439381914381759384845371535431))).map Grid.toRows)
private def box30243_11_gram32_run0 : Option (Grid 12) := box30243_11_gram32_run0Rows.map Grid.ofRows
private theorem box30243_11_gram32_run0_eq : (box30243_11_gram31_left.bind (run row30243Orientation.signs 10 0x9143938191439381914381759384845371535431)) = box30243_11_gram32_run0 := by decide +kernel

private theorem box30243_11_gram32_run : box30243_11_gram31_left.bind (run row30243Orientation.signs 10 0x9143938191439381914381759384845371535431) = box30243_11_gram32_run0 :=
  box30243_11_gram32_run0_eq

private def box30243_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_11_gram32_run0 0 0 3 4 (84643050026030) false).map Grid.toRows)
private def box30243_11_gram32_left : Option (Grid 12) := box30243_11_gram32_leftRows.map Grid.ofRows
private theorem box30243_11_gram32_left_eq : splitChild? row30243Orientation.signs box30243_11_gram32_run0 0 0 3 4 (84643050026030) false = box30243_11_gram32_left := by decide +kernel

private def box30243_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_11_gram32_run0 0 0 3 4 (84643050026030) true).map Grid.toRows)
private def box30243_11_gram32_right : Option (Grid 12) := box30243_11_gram32_rightRows.map Grid.ofRows
private theorem box30243_11_gram32_right_eq : splitChild? row30243Orientation.signs box30243_11_gram32_run0 0 0 3 4 (84643050026030) true = box30243_11_gram32_right := by decide +kernel

private def box30243_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_11_gram32_left.bind (run row30243Orientation.signs 10 0x9143a98193819143938191439381a17474539143))).map Grid.toRows)
private def box30243_11_gram33_run0 : Option (Grid 12) := box30243_11_gram33_run0Rows.map Grid.ofRows
private theorem box30243_11_gram33_run0_eq : (box30243_11_gram32_left.bind (run row30243Orientation.signs 10 0x9143a98193819143938191439381a17474539143)) = box30243_11_gram33_run0 := by decide +kernel

private theorem box30243_11_gram33_run : box30243_11_gram32_left.bind (run row30243Orientation.signs 10 0x9143a98193819143938191439381a17474539143) = box30243_11_gram33_run0 :=
  box30243_11_gram33_run0_eq

private def box30243_11_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_11_gram33_run0 0 0 1 3 (39832617973911) false).map Grid.toRows)
private def box30243_11_gram33_left : Option (Grid 12) := box30243_11_gram33_leftRows.map Grid.ofRows
private theorem box30243_11_gram33_left_eq : splitChild? row30243Orientation.signs box30243_11_gram33_run0 0 0 1 3 (39832617973911) false = box30243_11_gram33_left := by decide +kernel

private def box30243_11_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_11_gram33_run0 0 0 1 3 (39832617973911) true).map Grid.toRows)
private def box30243_11_gram33_right : Option (Grid 12) := box30243_11_gram33_rightRows.map Grid.ofRows
private theorem box30243_11_gram33_right_eq : splitChild? row30243Orientation.signs box30243_11_gram33_run0 0 0 1 3 (39832617973911) true = box30243_11_gram33_right := by decide +kernel

private def box30243_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_11_gram33_left.bind (run row30243Orientation.signs 32 0x93a7a9b6a394a97497837483a97374538491a681938193419631863154316130a6b9a3943194a984a1747483a973605391438491a381938193419631508797858175a394a1747093978395838453745371539543914390439381934190415431803140316130))).map Grid.toRows)
private def box30243_11_gram34_run0 : Option (Grid 12) := box30243_11_gram34_run0Rows.map Grid.ofRows
private theorem box30243_11_gram34_run0_eq : (box30243_11_gram33_left.bind (run row30243Orientation.signs 32 0x93a7a9b6a394a97497837483a97374538491a681938193419631863154316130a6b9a3943194a984a1747483a973605391438491a381938193419631508797858175a394a1747093978395838453745371539543914390439381934190415431803140316130)) = box30243_11_gram34_run0 := by decide +kernel

private def box30243_11_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_11_gram34_run0.bind (run row30243Orientation.signs 19 0x93a7a9b6a394a97497837483a97374538491a681938193419631863154316130a6b9a3943194))).map Grid.toRows)
private def box30243_11_gram34_run32 : Option (Grid 12) := box30243_11_gram34_run32Rows.map Grid.ofRows
private theorem box30243_11_gram34_run32_eq : (box30243_11_gram34_run0.bind (run row30243Orientation.signs 19 0x93a7a9b6a394a97497837483a97374538491a681938193419631863154316130a6b9a3943194)) = box30243_11_gram34_run32 := by decide +kernel

private theorem box30243_11_gram34_run : box30243_11_gram33_left.bind (run row30243Orientation.signs 51 0x93a7a9b6a394a97497837483a97374538491a681938193419631863154316130a6b9a3943194a984a1747483a973605391438491a381938193419631508797858175a394a1747093978395838453745371539543914390439381934190415431803140316130) = box30243_11_gram34_run32 :=
  run_from_eq row30243Orientation.signs 32 19 0x93a7a9b6a394a97497837483a97374538491a681938193419631863154316130a6b9a3943194a984a1747483a973605391438491a381938193419631508797858175a394a1747093978395838453745371539543914390439381934190415431803140316130 box30243_11_gram34_run0_eq (box30243_11_gram34_run32_eq)

def box30243_11_gram34 : Tree 12 := .close 51 0x93a7a9b6a394a97497837483a97374538491a681938193419631863154316130a6b9a3943194a984a1747483a973605391438491a381938193419631508797858175a394a1747093978395838453745371539543914390439381934190415431803140316130
private theorem box30243_11_gram34_checked : box30243_11_gram34.checkToFrom row30243Orientation.signs (fun _ => false) box30243_11_gram33_left = true :=
  Tree.checkToFrom_close_eq box30243_11_gram34_run (by decide +kernel)

private def box30243_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_11_gram33_right.bind (run row30243Orientation.signs 30 0x91a7a197a9b6a17474839673765384919781a681938165316130a6b9a9b68175a174608396737653745371539143a681768193816531543180316130))).map Grid.toRows)
private def box30243_11_gram35_run0 : Option (Grid 12) := box30243_11_gram35_run0Rows.map Grid.ofRows
private theorem box30243_11_gram35_run0_eq : (box30243_11_gram33_right.bind (run row30243Orientation.signs 30 0x91a7a197a9b6a17474839673765384919781a681938165316130a6b9a9b68175a174608396737653745371539143a681768193816531543180316130)) = box30243_11_gram35_run0 := by decide +kernel

private theorem box30243_11_gram35_run : box30243_11_gram33_right.bind (run row30243Orientation.signs 30 0x91a7a197a9b6a17474839673765384919781a681938165316130a6b9a9b68175a174608396737653745371539143a681768193816531543180316130) = box30243_11_gram35_run0 :=
  box30243_11_gram35_run0_eq

def box30243_11_gram35 : Tree 12 := .close 30 0x91a7a197a9b6a17474839673765384919781a681938165316130a6b9a9b68175a174608396737653745371539143a681768193816531543180316130
private theorem box30243_11_gram35_checked : box30243_11_gram35.checkToFrom row30243Orientation.signs (fun _ => false) box30243_11_gram33_right = true :=
  Tree.checkToFrom_close_eq box30243_11_gram35_run (by decide +kernel)

def box30243_11_gram33 : Tree 12 := .split 10 0x9143a98193819143938191439381a17474539143 1 3 (39832617973911) box30243_11_gram34 box30243_11_gram35
private theorem box30243_11_gram33_checked : box30243_11_gram33.checkToFrom row30243Orientation.signs (fun _ => false) box30243_11_gram32_left = true :=
  Tree.checkToFrom_split_eq box30243_11_gram33_run box30243_11_gram33_left_eq box30243_11_gram33_right_eq box30243_11_gram34_checked box30243_11_gram35_checked

private def box30243_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_11_gram32_right.bind (run row30243Orientation.signs 32 0xa097a9b6978595839673706376536053954390436052a68193819341a041904165315431503140316130a6b9a9b681753194a1746083967376537453715391435043a981a681768193819341963186315431803140316130978581753194a1749583745371536153954391439381934154313194914393819341))).map Grid.toRows)
private def box30243_11_gram36_run0 : Option (Grid 12) := box30243_11_gram36_run0Rows.map Grid.ofRows
private theorem box30243_11_gram36_run0_eq : (box30243_11_gram32_right.bind (run row30243Orientation.signs 32 0xa097a9b6978595839673706376536053954390436052a68193819341a041904165315431503140316130a6b9a9b681753194a1746083967376537453715391435043a981a681768193819341963186315431803140316130978581753194a1749583745371536153954391439381934154313194914393819341)) = box30243_11_gram36_run0 := by decide +kernel

private def box30243_11_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_11_gram36_run0.bind (run row30243Orientation.signs 29 0xa097a9b6978595839673706376536053954390436052a68193819341a041904165315431503140316130a6b9a9b681753194a174608396737653))).map Grid.toRows)
private def box30243_11_gram36_run32 : Option (Grid 12) := box30243_11_gram36_run32Rows.map Grid.ofRows
private theorem box30243_11_gram36_run32_eq : (box30243_11_gram36_run0.bind (run row30243Orientation.signs 29 0xa097a9b6978595839673706376536053954390436052a68193819341a041904165315431503140316130a6b9a9b681753194a174608396737653)) = box30243_11_gram36_run32 := by decide +kernel

private theorem box30243_11_gram36_run : box30243_11_gram32_right.bind (run row30243Orientation.signs 61 0xa097a9b6978595839673706376536053954390436052a68193819341a041904165315431503140316130a6b9a9b681753194a1746083967376537453715391435043a981a681768193819341963186315431803140316130978581753194a1749583745371536153954391439381934154313194914393819341) = box30243_11_gram36_run32 :=
  run_from_eq row30243Orientation.signs 32 29 0xa097a9b6978595839673706376536053954390436052a68193819341a041904165315431503140316130a6b9a9b681753194a1746083967376537453715391435043a981a681768193819341963186315431803140316130978581753194a1749583745371536153954391439381934154313194914393819341 box30243_11_gram36_run0_eq (box30243_11_gram36_run32_eq)

def box30243_11_gram36 : Tree 12 := .close 61 0xa097a9b6978595839673706376536053954390436052a68193819341a041904165315431503140316130a6b9a9b681753194a1746083967376537453715391435043a981a681768193819341963186315431803140316130978581753194a1749583745371536153954391439381934154313194914393819341
private theorem box30243_11_gram36_checked : box30243_11_gram36.checkToFrom row30243Orientation.signs (fun _ => false) box30243_11_gram32_right = true :=
  Tree.checkToFrom_close_eq box30243_11_gram36_run (by decide +kernel)

def box30243_11_gram32 : Tree 12 := .split 10 0x9143938191439381914381759384845371535431 3 4 (84643050026030) box30243_11_gram33 box30243_11_gram36
private theorem box30243_11_gram32_checked : box30243_11_gram32.checkToFrom row30243Orientation.signs (fun _ => false) box30243_11_gram31_left = true :=
  Tree.checkToFrom_split_eq box30243_11_gram32_run box30243_11_gram32_left_eq box30243_11_gram32_right_eq box30243_11_gram33_checked box30243_11_gram36_checked

private def box30243_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_11_gram31_right.bind (run row30243Orientation.signs 32 0x80a7a087a8b6b896a6819681a04196baa6b9a9b6a186408691a4a6819681a97096ba64baa6b9b4a9a9b6a186914390728491a68196819381a970927096baa6b9a9b6a186a0867285967391439072a681968193819031a97092708270a6b9a9b6a186a0867285967391439072968193819031a97092708270a6b9a9b67285967391439043907296819381a97092708270914390439072938172859143a68193818270a186a08672859143a68193819270827092857285914390439381603182708265867380737063765395439143938190816081a041653180316130a1867685817591846083865384537153615365315431803140316130))).map Grid.toRows)
private def box30243_11_gram37_run0 : Option (Grid 12) := box30243_11_gram37_run0Rows.map Grid.ofRows
private theorem box30243_11_gram37_run0_eq : (box30243_11_gram31_right.bind (run row30243Orientation.signs 32 0x80a7a087a8b6b896a6819681a04196baa6b9a9b6a186408691a4a6819681a97096ba64baa6b9b4a9a9b6a186914390728491a68196819381a970927096baa6b9a9b6a186a0867285967391439072a681968193819031a97092708270a6b9a9b6a186a0867285967391439072968193819031a97092708270a6b9a9b67285967391439043907296819381a97092708270914390439072938172859143a68193818270a186a08672859143a68193819270827092857285914390439381603182708265867380737063765395439143938190816081a041653180316130a1867685817591846083865384537153615365315431803140316130)) = box30243_11_gram37_run0 := by decide +kernel

private def box30243_11_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_11_gram37_run0.bind (run row30243Orientation.signs 32 0x80a7a087a8b6b896a6819681a04196baa6b9a9b6a186408691a4a6819681a97096ba64baa6b9b4a9a9b6a186914390728491a68196819381a970927096baa6b9a9b6a186a0867285967391439072a681968193819031a97092708270a6b9a9b6a186a0867285967391439072968193819031a97092708270a6b9a9b67285967391439043907296819381a97092708270914390439072938172859143a68193818270a186a08672859143a681938192708270928572859143))).map Grid.toRows)
private def box30243_11_gram37_run32 : Option (Grid 12) := box30243_11_gram37_run32Rows.map Grid.ofRows
private theorem box30243_11_gram37_run32_eq : (box30243_11_gram37_run0.bind (run row30243Orientation.signs 32 0x80a7a087a8b6b896a6819681a04196baa6b9a9b6a186408691a4a6819681a97096ba64baa6b9b4a9a9b6a186914390728491a68196819381a970927096baa6b9a9b6a186a0867285967391439072a681968193819031a97092708270a6b9a9b6a186a0867285967391439072968193819031a97092708270a6b9a9b67285967391439043907296819381a97092708270914390439072938172859143a68193818270a186a08672859143a681938192708270928572859143)) = box30243_11_gram37_run32 := by decide +kernel

private def box30243_11_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_11_gram37_run32.bind (run row30243Orientation.signs 32 0x80a7a087a8b6b896a6819681a04196baa6b9a9b6a186408691a4a6819681a97096ba64baa6b9b4a9a9b6a186914390728491a68196819381a970927096baa6b9a9b6a186a0867285967391439072a681968193819031a97092708270a6b9a9b6a186a0867285967391439072968193819031a97092708270))).map Grid.toRows)
private def box30243_11_gram37_run64 : Option (Grid 12) := box30243_11_gram37_run64Rows.map Grid.ofRows
private theorem box30243_11_gram37_run64_eq : (box30243_11_gram37_run32.bind (run row30243Orientation.signs 32 0x80a7a087a8b6b896a6819681a04196baa6b9a9b6a186408691a4a6819681a97096ba64baa6b9b4a9a9b6a186914390728491a68196819381a970927096baa6b9a9b6a186a0867285967391439072a681968193819031a97092708270a6b9a9b6a186a0867285967391439072968193819031a97092708270)) = box30243_11_gram37_run64 := by decide +kernel

private def box30243_11_gram37_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_11_gram37_run64.bind (run row30243Orientation.signs 28 0x80a7a087a8b6b896a6819681a04196baa6b9a9b6a186408691a4a6819681a97096ba64baa6b9b4a9a9b6a186914390728491a68196819381))).map Grid.toRows)
private def box30243_11_gram37_run96 : Option (Grid 12) := box30243_11_gram37_run96Rows.map Grid.ofRows
private theorem box30243_11_gram37_run96_eq : (box30243_11_gram37_run64.bind (run row30243Orientation.signs 28 0x80a7a087a8b6b896a6819681a04196baa6b9a9b6a186408691a4a6819681a97096ba64baa6b9b4a9a9b6a186914390728491a68196819381)) = box30243_11_gram37_run96 := by decide +kernel

private theorem box30243_11_gram37_run : box30243_11_gram31_right.bind (run row30243Orientation.signs 124 0x80a7a087a8b6b896a6819681a04196baa6b9a9b6a186408691a4a6819681a97096ba64baa6b9b4a9a9b6a186914390728491a68196819381a970927096baa6b9a9b6a186a0867285967391439072a681968193819031a97092708270a6b9a9b6a186a0867285967391439072968193819031a97092708270a6b9a9b67285967391439043907296819381a97092708270914390439072938172859143a68193818270a186a08672859143a68193819270827092857285914390439381603182708265867380737063765395439143938190816081a041653180316130a1867685817591846083865384537153615365315431803140316130) = box30243_11_gram37_run96 :=
  run_from_eq row30243Orientation.signs 32 92 0x80a7a087a8b6b896a6819681a04196baa6b9a9b6a186408691a4a6819681a97096ba64baa6b9b4a9a9b6a186914390728491a68196819381a970927096baa6b9a9b6a186a0867285967391439072a681968193819031a97092708270a6b9a9b6a186a0867285967391439072968193819031a97092708270a6b9a9b67285967391439043907296819381a97092708270914390439072938172859143a68193818270a186a08672859143a68193819270827092857285914390439381603182708265867380737063765395439143938190816081a041653180316130a1867685817591846083865384537153615365315431803140316130 box30243_11_gram37_run0_eq (run_from_eq row30243Orientation.signs 32 60 0x80a7a087a8b6b896a6819681a04196baa6b9a9b6a186408691a4a6819681a97096ba64baa6b9b4a9a9b6a186914390728491a68196819381a970927096baa6b9a9b6a186a0867285967391439072a681968193819031a97092708270a6b9a9b6a186a0867285967391439072968193819031a97092708270a6b9a9b67285967391439043907296819381a97092708270914390439072938172859143a68193818270a186a08672859143a681938192708270928572859143 box30243_11_gram37_run32_eq (run_from_eq row30243Orientation.signs 32 28 0x80a7a087a8b6b896a6819681a04196baa6b9a9b6a186408691a4a6819681a97096ba64baa6b9b4a9a9b6a186914390728491a68196819381a970927096baa6b9a9b6a186a0867285967391439072a681968193819031a97092708270a6b9a9b6a186a0867285967391439072968193819031a97092708270 box30243_11_gram37_run64_eq (box30243_11_gram37_run96_eq)))

def box30243_11_gram37 : Tree 12 := .close 124 0x80a7a087a8b6b896a6819681a04196baa6b9a9b6a186408691a4a6819681a97096ba64baa6b9b4a9a9b6a186914390728491a68196819381a970927096baa6b9a9b6a186a0867285967391439072a681968193819031a97092708270a6b9a9b6a186a0867285967391439072968193819031a97092708270a6b9a9b67285967391439043907296819381a97092708270914390439072938172859143a68193818270a186a08672859143a68193819270827092857285914390439381603182708265867380737063765395439143938190816081a041653180316130a1867685817591846083865384537153615365315431803140316130
private theorem box30243_11_gram37_checked : box30243_11_gram37.checkToFrom row30243Orientation.signs (fun _ => false) box30243_11_gram31_right = true :=
  Tree.checkToFrom_close_eq box30243_11_gram37_run (by decide +kernel)

def box30243_11_gram31 : Tree 12 := .split 1 0x5483 1 3 (54169265542725) box30243_11_gram32 box30243_11_gram37
private theorem box30243_11_gram31_checked : box30243_11_gram31.checkToFrom row30243Orientation.signs (fun _ => false) box30243_11_gram30_left = true :=
  Tree.checkToFrom_split_eq box30243_11_gram31_run box30243_11_gram31_left_eq box30243_11_gram31_right_eq box30243_11_gram32_checked box30243_11_gram37_checked

private def box30243_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_11_gram30_right.bind (run row30243Orientation.signs 1 0x6453))).map Grid.toRows)
private def box30243_11_gram38_run0 : Option (Grid 12) := box30243_11_gram38_run0Rows.map Grid.ofRows
private theorem box30243_11_gram38_run0_eq : (box30243_11_gram30_right.bind (run row30243Orientation.signs 1 0x6453)) = box30243_11_gram38_run0 := by decide +kernel

private theorem box30243_11_gram38_run : box30243_11_gram30_right.bind (run row30243Orientation.signs 1 0x6453) = box30243_11_gram38_run0 :=
  box30243_11_gram38_run0_eq

private def box30243_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_11_gram38_run0 0 0 1 3 (54169265542725) false).map Grid.toRows)
private def box30243_11_gram38_left : Option (Grid 12) := box30243_11_gram38_leftRows.map Grid.ofRows
private theorem box30243_11_gram38_left_eq : splitChild? row30243Orientation.signs box30243_11_gram38_run0 0 0 1 3 (54169265542725) false = box30243_11_gram38_left := by decide +kernel

private def box30243_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_11_gram38_run0 0 0 1 3 (54169265542725) true).map Grid.toRows)
private def box30243_11_gram38_right : Option (Grid 12) := box30243_11_gram38_rightRows.map Grid.ofRows
private theorem box30243_11_gram38_right_eq : splitChild? row30243Orientation.signs box30243_11_gram38_run0 0 0 1 3 (54169265542725) true = box30243_11_gram38_right := by decide +kernel

private def box30243_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_11_gram38_left.bind (run row30243Orientation.signs 26 0x91839143938193419175817531949583715391439381934131949143938193419174745391439381543181759184715354818431))).map Grid.toRows)
private def box30243_11_gram39_run0 : Option (Grid 12) := box30243_11_gram39_run0Rows.map Grid.ofRows
private theorem box30243_11_gram39_run0_eq : (box30243_11_gram38_left.bind (run row30243Orientation.signs 26 0x91839143938193419175817531949583715391439381934131949143938193419174745391439381543181759184715354818431)) = box30243_11_gram39_run0 := by decide +kernel

private theorem box30243_11_gram39_run : box30243_11_gram38_left.bind (run row30243Orientation.signs 26 0x91839143938193419175817531949583715391439381934131949143938193419174745391439381543181759184715354818431) = box30243_11_gram39_run0 :=
  box30243_11_gram39_run0_eq

def box30243_11_gram39 : Tree 12 := .close 26 0x91839143938193419175817531949583715391439381934131949143938193419174745391439381543181759184715354818431
private theorem box30243_11_gram39_checked : box30243_11_gram39.checkToFrom row30243Orientation.signs (fun _ => false) box30243_11_gram38_left = true :=
  Tree.checkToFrom_close_eq box30243_11_gram39_run (by decide +kernel)

private def box30243_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_11_gram38_right.bind (run row30243Orientation.signs 32 0x7285a6818270a18672858491a6819381908193416031827091748673807370637653745360815461653164318031643061309286768581758265918460838653715361536531803140316130))).map Grid.toRows)
private def box30243_11_gram40_run0 : Option (Grid 12) := box30243_11_gram40_run0Rows.map Grid.ofRows
private theorem box30243_11_gram40_run0_eq : (box30243_11_gram38_right.bind (run row30243Orientation.signs 32 0x7285a6818270a18672858491a6819381908193416031827091748673807370637653745360815461653164318031643061309286768581758265918460838653715361536531803140316130)) = box30243_11_gram40_run0 := by decide +kernel

private def box30243_11_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_11_gram40_run0.bind (run row30243Orientation.signs 6 0x7285a6818270a18672858491))).map Grid.toRows)
private def box30243_11_gram40_run32 : Option (Grid 12) := box30243_11_gram40_run32Rows.map Grid.ofRows
private theorem box30243_11_gram40_run32_eq : (box30243_11_gram40_run0.bind (run row30243Orientation.signs 6 0x7285a6818270a18672858491)) = box30243_11_gram40_run32 := by decide +kernel

private theorem box30243_11_gram40_run : box30243_11_gram38_right.bind (run row30243Orientation.signs 38 0x7285a6818270a18672858491a6819381908193416031827091748673807370637653745360815461653164318031643061309286768581758265918460838653715361536531803140316130) = box30243_11_gram40_run32 :=
  run_from_eq row30243Orientation.signs 32 6 0x7285a6818270a18672858491a6819381908193416031827091748673807370637653745360815461653164318031643061309286768581758265918460838653715361536531803140316130 box30243_11_gram40_run0_eq (box30243_11_gram40_run32_eq)

private def box30243_11_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_11_gram40_run32 0 0 3 4 (119951068310509) false).map Grid.toRows)
private def box30243_11_gram40_left : Option (Grid 12) := box30243_11_gram40_leftRows.map Grid.ofRows
private theorem box30243_11_gram40_left_eq : splitChild? row30243Orientation.signs box30243_11_gram40_run32 0 0 3 4 (119951068310509) false = box30243_11_gram40_left := by decide +kernel

private def box30243_11_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_11_gram40_run32 0 0 3 4 (119951068310509) true).map Grid.toRows)
private def box30243_11_gram40_right : Option (Grid 12) := box30243_11_gram40_rightRows.map Grid.ofRows
private theorem box30243_11_gram40_right_eq : splitChild? row30243Orientation.signs box30243_11_gram40_run32 0 0 3 4 (119951068310509) true = box30243_11_gram40_right := by decide +kernel

private def box30243_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_11_gram40_left.bind (run row30243Orientation.signs 30 0x968196baa6b991a8a9b6a186914396819381a97096baa6b9a9b69673914390439072968193819341a9709270a0867285914390438043a04140318270))).map Grid.toRows)
private def box30243_11_gram41_run0 : Option (Grid 12) := box30243_11_gram41_run0Rows.map Grid.ofRows
private theorem box30243_11_gram41_run0_eq : (box30243_11_gram40_left.bind (run row30243Orientation.signs 30 0x968196baa6b991a8a9b6a186914396819381a97096baa6b9a9b69673914390439072968193819341a9709270a0867285914390438043a04140318270)) = box30243_11_gram41_run0 := by decide +kernel

private theorem box30243_11_gram41_run : box30243_11_gram40_left.bind (run row30243Orientation.signs 30 0x968196baa6b991a8a9b6a186914396819381a97096baa6b9a9b69673914390439072968193819341a9709270a0867285914390438043a04140318270) = box30243_11_gram41_run0 :=
  box30243_11_gram41_run0_eq

def box30243_11_gram41 : Tree 12 := .close 30 0x968196baa6b991a8a9b6a186914396819381a97096baa6b9a9b69673914390439072968193819341a9709270a0867285914390438043a04140318270
private theorem box30243_11_gram41_checked : box30243_11_gram41.checkToFrom row30243Orientation.signs (fun _ => false) box30243_11_gram40_left = true :=
  Tree.checkToFrom_close_eq box30243_11_gram41_run (by decide +kernel)

private def box30243_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_11_gram40_right.bind (run row30243Orientation.signs 17 0x31949354958354619341653161303194938484539143849193815461645391439341))).map Grid.toRows)
private def box30243_11_gram42_run0 : Option (Grid 12) := box30243_11_gram42_run0Rows.map Grid.ofRows
private theorem box30243_11_gram42_run0_eq : (box30243_11_gram40_right.bind (run row30243Orientation.signs 17 0x31949354958354619341653161303194938484539143849193815461645391439341)) = box30243_11_gram42_run0 := by decide +kernel

private theorem box30243_11_gram42_run : box30243_11_gram40_right.bind (run row30243Orientation.signs 17 0x31949354958354619341653161303194938484539143849193815461645391439341) = box30243_11_gram42_run0 :=
  box30243_11_gram42_run0_eq

def box30243_11_gram42 : Tree 12 := .close 17 0x31949354958354619341653161303194938484539143849193815461645391439341
private theorem box30243_11_gram42_checked : box30243_11_gram42.checkToFrom row30243Orientation.signs (fun _ => false) box30243_11_gram40_right = true :=
  Tree.checkToFrom_close_eq box30243_11_gram42_run (by decide +kernel)

def box30243_11_gram40 : Tree 12 := .split 38 0x7285a6818270a18672858491a6819381908193416031827091748673807370637653745360815461653164318031643061309286768581758265918460838653715361536531803140316130 3 4 (119951068310509) box30243_11_gram41 box30243_11_gram42
private theorem box30243_11_gram40_checked : box30243_11_gram40.checkToFrom row30243Orientation.signs (fun _ => false) box30243_11_gram38_right = true :=
  Tree.checkToFrom_split_eq box30243_11_gram40_run box30243_11_gram40_left_eq box30243_11_gram40_right_eq box30243_11_gram41_checked box30243_11_gram42_checked

def box30243_11_gram38 : Tree 12 := .split 1 0x6453 1 3 (54169265542725) box30243_11_gram39 box30243_11_gram40
private theorem box30243_11_gram38_checked : box30243_11_gram38.checkToFrom row30243Orientation.signs (fun _ => false) box30243_11_gram30_right = true :=
  Tree.checkToFrom_split_eq box30243_11_gram38_run box30243_11_gram38_left_eq box30243_11_gram38_right_eq box30243_11_gram39_checked box30243_11_gram40_checked

def box30243_11_gram30 : Tree 12 := .split 1 0x7183 3 4 (102297059168270) box30243_11_gram31 box30243_11_gram38
private theorem box30243_11_gram30_checked : box30243_11_gram30.checkToFrom row30243Orientation.signs (fun _ => false) box30243_11_gram29_left = true :=
  Tree.checkToFrom_split_eq box30243_11_gram30_run box30243_11_gram30_left_eq box30243_11_gram30_right_eq box30243_11_gram31_checked box30243_11_gram38_checked

private def box30243_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_11_gram29_right.bind (run row30243Orientation.signs 7 0x6130316561536032653161303210))).map Grid.toRows)
private def box30243_11_gram43_run0 : Option (Grid 12) := box30243_11_gram43_run0Rows.map Grid.ofRows
private theorem box30243_11_gram43_run0_eq : (box30243_11_gram29_right.bind (run row30243Orientation.signs 7 0x6130316561536032653161303210)) = box30243_11_gram43_run0 := by decide +kernel

private theorem box30243_11_gram43_run : box30243_11_gram29_right.bind (run row30243Orientation.signs 7 0x6130316561536032653161303210) = box30243_11_gram43_run0 :=
  box30243_11_gram43_run0_eq

def box30243_11_gram43 : Tree 12 := .close 7 0x6130316561536032653161303210
private theorem box30243_11_gram43_checked : box30243_11_gram43.checkToFrom row30243Orientation.signs (fun _ => false) box30243_11_gram29_right = true :=
  Tree.checkToFrom_close_eq box30243_11_gram43_run (by decide +kernel)

def box30243_11_gram29 : Tree 12 := .split 0 0x0 1 3 (82842560680352) box30243_11_gram30 box30243_11_gram43
private theorem box30243_11_gram29_checked : box30243_11_gram29.checkToFrom row30243Orientation.signs (fun _ => false) box30243_11_gram28_left = true :=
  Tree.checkToFrom_split_eq box30243_11_gram29_run box30243_11_gram29_left_eq box30243_11_gram29_right_eq box30243_11_gram30_checked box30243_11_gram43_checked

private theorem box30243_11_gram44_run : box30243_11_gram28_right.bind (run row30243Orientation.signs 0 0x0) = box30243_11_gram28_right :=
  run_from_zero row30243Orientation.signs 0 box30243_11_gram28_right

private def box30243_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_11_gram28_right 0 0 1 3 (82842560680352) false).map Grid.toRows)
private def box30243_11_gram44_left : Option (Grid 12) := box30243_11_gram44_leftRows.map Grid.ofRows
private theorem box30243_11_gram44_left_eq : splitChild? row30243Orientation.signs box30243_11_gram28_right 0 0 1 3 (82842560680352) false = box30243_11_gram44_left := by decide +kernel

private def box30243_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_11_gram28_right 0 0 1 3 (82842560680352) true).map Grid.toRows)
private def box30243_11_gram44_right : Option (Grid 12) := box30243_11_gram44_rightRows.map Grid.ofRows
private theorem box30243_11_gram44_right_eq : splitChild? row30243Orientation.signs box30243_11_gram28_right 0 0 1 3 (82842560680352) true = box30243_11_gram44_right := by decide +kernel

private def box30243_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_11_gram44_left.bind (run row30243Orientation.signs 1 0x7183))).map Grid.toRows)
private def box30243_11_gram45_run0 : Option (Grid 12) := box30243_11_gram45_run0Rows.map Grid.ofRows
private theorem box30243_11_gram45_run0_eq : (box30243_11_gram44_left.bind (run row30243Orientation.signs 1 0x7183)) = box30243_11_gram45_run0 := by decide +kernel

private theorem box30243_11_gram45_run : box30243_11_gram44_left.bind (run row30243Orientation.signs 1 0x7183) = box30243_11_gram45_run0 :=
  box30243_11_gram45_run0_eq

private def box30243_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_11_gram45_run0 0 0 3 4 (172913095737228) false).map Grid.toRows)
private def box30243_11_gram45_left : Option (Grid 12) := box30243_11_gram45_leftRows.map Grid.ofRows
private theorem box30243_11_gram45_left_eq : splitChild? row30243Orientation.signs box30243_11_gram45_run0 0 0 3 4 (172913095737228) false = box30243_11_gram45_left := by decide +kernel

private def box30243_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_11_gram45_run0 0 0 3 4 (172913095737228) true).map Grid.toRows)
private def box30243_11_gram45_right : Option (Grid 12) := box30243_11_gram45_rightRows.map Grid.ofRows
private theorem box30243_11_gram45_right_eq : splitChild? row30243Orientation.signs box30243_11_gram45_run0 0 0 3 4 (172913095737228) true = box30243_11_gram45_right := by decide +kernel

private def box30243_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_11_gram45_left.bind (run row30243Orientation.signs 1 0x9184))).map Grid.toRows)
private def box30243_11_gram46_run0 : Option (Grid 12) := box30243_11_gram46_run0Rows.map Grid.ofRows
private theorem box30243_11_gram46_run0_eq : (box30243_11_gram45_left.bind (run row30243Orientation.signs 1 0x9184)) = box30243_11_gram46_run0 := by decide +kernel

private theorem box30243_11_gram46_run : box30243_11_gram45_left.bind (run row30243Orientation.signs 1 0x9184) = box30243_11_gram46_run0 :=
  box30243_11_gram46_run0_eq

private def box30243_11_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_11_gram46_run0 0 0 1 3 (54169265542725) false).map Grid.toRows)
private def box30243_11_gram46_left : Option (Grid 12) := box30243_11_gram46_leftRows.map Grid.ofRows
private theorem box30243_11_gram46_left_eq : splitChild? row30243Orientation.signs box30243_11_gram46_run0 0 0 1 3 (54169265542725) false = box30243_11_gram46_left := by decide +kernel

private def box30243_11_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_11_gram46_run0 0 0 1 3 (54169265542725) true).map Grid.toRows)
private def box30243_11_gram46_right : Option (Grid 12) := box30243_11_gram46_rightRows.map Grid.ofRows
private theorem box30243_11_gram46_right_eq : splitChild? row30243Orientation.signs box30243_11_gram46_run0 0 0 1 3 (54169265542725) true = box30243_11_gram46_right := by decide +kernel

private def box30243_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_11_gram46_left.bind (run row30243Orientation.signs 8 0x31949183938181759184715393418431))).map Grid.toRows)
private def box30243_11_gram47_run0 : Option (Grid 12) := box30243_11_gram47_run0Rows.map Grid.ofRows
private theorem box30243_11_gram47_run0_eq : (box30243_11_gram46_left.bind (run row30243Orientation.signs 8 0x31949183938181759184715393418431)) = box30243_11_gram47_run0 := by decide +kernel

private theorem box30243_11_gram47_run : box30243_11_gram46_left.bind (run row30243Orientation.signs 8 0x31949183938181759184715393418431) = box30243_11_gram47_run0 :=
  box30243_11_gram47_run0_eq

def box30243_11_gram47 : Tree 12 := .close 8 0x31949183938181759184715393418431
private theorem box30243_11_gram47_checked : box30243_11_gram47.checkToFrom row30243Orientation.signs (fun _ => false) box30243_11_gram46_left = true :=
  Tree.checkToFrom_close_eq box30243_11_gram47_run (by decide +kernel)

private def box30243_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_11_gram46_right.bind (run row30243Orientation.signs 12 0x653161303194938160818175917474837153843180316130))).map Grid.toRows)
private def box30243_11_gram48_run0 : Option (Grid 12) := box30243_11_gram48_run0Rows.map Grid.ofRows
private theorem box30243_11_gram48_run0_eq : (box30243_11_gram46_right.bind (run row30243Orientation.signs 12 0x653161303194938160818175917474837153843180316130)) = box30243_11_gram48_run0 := by decide +kernel

private theorem box30243_11_gram48_run : box30243_11_gram46_right.bind (run row30243Orientation.signs 12 0x653161303194938160818175917474837153843180316130) = box30243_11_gram48_run0 :=
  box30243_11_gram48_run0_eq

def box30243_11_gram48 : Tree 12 := .close 12 0x653161303194938160818175917474837153843180316130
private theorem box30243_11_gram48_checked : box30243_11_gram48.checkToFrom row30243Orientation.signs (fun _ => false) box30243_11_gram46_right = true :=
  Tree.checkToFrom_close_eq box30243_11_gram48_run (by decide +kernel)

def box30243_11_gram46 : Tree 12 := .split 1 0x9184 1 3 (54169265542725) box30243_11_gram47 box30243_11_gram48
private theorem box30243_11_gram46_checked : box30243_11_gram46.checkToFrom row30243Orientation.signs (fun _ => false) box30243_11_gram45_left = true :=
  Tree.checkToFrom_split_eq box30243_11_gram46_run box30243_11_gram46_left_eq box30243_11_gram46_right_eq box30243_11_gram47_checked box30243_11_gram48_checked

private def box30243_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_11_gram45_right.bind (run row30243Orientation.signs 1 0x7043))).map Grid.toRows)
private def box30243_11_gram49_run0 : Option (Grid 12) := box30243_11_gram49_run0Rows.map Grid.ofRows
private theorem box30243_11_gram49_run0_eq : (box30243_11_gram45_right.bind (run row30243Orientation.signs 1 0x7043)) = box30243_11_gram49_run0 := by decide +kernel

private theorem box30243_11_gram49_run : box30243_11_gram45_right.bind (run row30243Orientation.signs 1 0x7043) = box30243_11_gram49_run0 :=
  box30243_11_gram49_run0_eq

def box30243_11_gram49 : Tree 12 := .close 1 0x7043
private theorem box30243_11_gram49_checked : box30243_11_gram49.checkToFrom row30243Orientation.signs (fun _ => false) box30243_11_gram45_right = true :=
  Tree.checkToFrom_close_eq box30243_11_gram49_run (by decide +kernel)

def box30243_11_gram45 : Tree 12 := .split 1 0x7183 3 4 (172913095737228) box30243_11_gram46 box30243_11_gram49
private theorem box30243_11_gram45_checked : box30243_11_gram45.checkToFrom row30243Orientation.signs (fun _ => false) box30243_11_gram44_left = true :=
  Tree.checkToFrom_split_eq box30243_11_gram45_run box30243_11_gram45_left_eq box30243_11_gram45_right_eq box30243_11_gram46_checked box30243_11_gram49_checked

private def box30243_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_11_gram44_right.bind (run row30243Orientation.signs 7 0x6130316561536032653161303210))).map Grid.toRows)
private def box30243_11_gram50_run0 : Option (Grid 12) := box30243_11_gram50_run0Rows.map Grid.ofRows
private theorem box30243_11_gram50_run0_eq : (box30243_11_gram44_right.bind (run row30243Orientation.signs 7 0x6130316561536032653161303210)) = box30243_11_gram50_run0 := by decide +kernel

private theorem box30243_11_gram50_run : box30243_11_gram44_right.bind (run row30243Orientation.signs 7 0x6130316561536032653161303210) = box30243_11_gram50_run0 :=
  box30243_11_gram50_run0_eq

def box30243_11_gram50 : Tree 12 := .close 7 0x6130316561536032653161303210
private theorem box30243_11_gram50_checked : box30243_11_gram50.checkToFrom row30243Orientation.signs (fun _ => false) box30243_11_gram44_right = true :=
  Tree.checkToFrom_close_eq box30243_11_gram50_run (by decide +kernel)

def box30243_11_gram44 : Tree 12 := .split 0 0x0 1 3 (82842560680352) box30243_11_gram45 box30243_11_gram50
private theorem box30243_11_gram44_checked : box30243_11_gram44.checkToFrom row30243Orientation.signs (fun _ => false) box30243_11_gram28_right = true :=
  Tree.checkToFrom_split_eq box30243_11_gram44_run box30243_11_gram44_left_eq box30243_11_gram44_right_eq box30243_11_gram45_checked box30243_11_gram50_checked

def box30243_11_gram28 : Tree 12 := .split 0 0x0 3 4 (137605077452749) box30243_11_gram29 box30243_11_gram44
theorem box30243_11_gram28_checked : box30243_11_gram28.checkToFrom row30243Orientation.signs (fun _ => false) box30243_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box30243_11_gram28_run box30243_11_gram28_left_eq box30243_11_gram28_right_eq box30243_11_gram29_checked box30243_11_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
