module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box12.Bounds

/-! # Gram checks for row 30243 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30243_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram0_right.bind (run row30243Orientation.signs 1 0x6453))).map Grid.toRows)
private def box30243_12_gram28_run0 : Option (Grid 12) := box30243_12_gram28_run0Rows.map Grid.ofRows
private theorem box30243_12_gram28_run0_eq : (box30243_12_gram0_right.bind (run row30243Orientation.signs 1 0x6453)) = box30243_12_gram28_run0 := by decide +kernel

private theorem box30243_12_gram28_run : box30243_12_gram0_right.bind (run row30243Orientation.signs 1 0x6453) = box30243_12_gram28_run0 :=
  box30243_12_gram28_run0_eq

private def box30243_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_12_gram28_run0 0 0 3 4 (138796424582922) false).map Grid.toRows)
private def box30243_12_gram28_left : Option (Grid 12) := box30243_12_gram28_leftRows.map Grid.ofRows
private theorem box30243_12_gram28_left_eq : splitChild? row30243Orientation.signs box30243_12_gram28_run0 0 0 3 4 (138796424582922) false = box30243_12_gram28_left := by decide +kernel

private def box30243_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_12_gram28_run0 0 0 3 4 (138796424582922) true).map Grid.toRows)
private def box30243_12_gram28_right : Option (Grid 12) := box30243_12_gram28_rightRows.map Grid.ofRows
private theorem box30243_12_gram28_right_eq : splitChild? row30243Orientation.signs box30243_12_gram28_run0 0 0 3 4 (138796424582922) true = box30243_12_gram28_right := by decide +kernel

private theorem box30243_12_gram29_run : box30243_12_gram28_left.bind (run row30243Orientation.signs 0 0x0) = box30243_12_gram28_left :=
  run_from_zero row30243Orientation.signs 0 box30243_12_gram28_left

private def box30243_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_12_gram28_left 0 0 1 3 (83287986291818) false).map Grid.toRows)
private def box30243_12_gram29_left : Option (Grid 12) := box30243_12_gram29_leftRows.map Grid.ofRows
private theorem box30243_12_gram29_left_eq : splitChild? row30243Orientation.signs box30243_12_gram28_left 0 0 1 3 (83287986291818) false = box30243_12_gram29_left := by decide +kernel

private def box30243_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_12_gram28_left 0 0 1 3 (83287986291818) true).map Grid.toRows)
private def box30243_12_gram29_right : Option (Grid 12) := box30243_12_gram29_rightRows.map Grid.ofRows
private theorem box30243_12_gram29_right_eq : splitChild? row30243Orientation.signs box30243_12_gram28_left 0 0 1 3 (83287986291818) true = box30243_12_gram29_right := by decide +kernel

private def box30243_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram29_left.bind (run row30243Orientation.signs 2 0x71834031))).map Grid.toRows)
private def box30243_12_gram30_run0 : Option (Grid 12) := box30243_12_gram30_run0Rows.map Grid.ofRows
private theorem box30243_12_gram30_run0_eq : (box30243_12_gram29_left.bind (run row30243Orientation.signs 2 0x71834031)) = box30243_12_gram30_run0 := by decide +kernel

private theorem box30243_12_gram30_run : box30243_12_gram29_left.bind (run row30243Orientation.signs 2 0x71834031) = box30243_12_gram30_run0 :=
  box30243_12_gram30_run0_eq

private def box30243_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_12_gram30_run0 0 0 3 4 (103899361910063) false).map Grid.toRows)
private def box30243_12_gram30_left : Option (Grid 12) := box30243_12_gram30_leftRows.map Grid.ofRows
private theorem box30243_12_gram30_left_eq : splitChild? row30243Orientation.signs box30243_12_gram30_run0 0 0 3 4 (103899361910063) false = box30243_12_gram30_left := by decide +kernel

private def box30243_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_12_gram30_run0 0 0 3 4 (103899361910063) true).map Grid.toRows)
private def box30243_12_gram30_right : Option (Grid 12) := box30243_12_gram30_rightRows.map Grid.ofRows
private theorem box30243_12_gram30_right_eq : splitChild? row30243Orientation.signs box30243_12_gram30_run0 0 0 3 4 (103899361910063) true = box30243_12_gram30_right := by decide +kernel

private def box30243_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram30_left.bind (run row30243Orientation.signs 2 0x54836430))).map Grid.toRows)
private def box30243_12_gram31_run0 : Option (Grid 12) := box30243_12_gram31_run0Rows.map Grid.ofRows
private theorem box30243_12_gram31_run0_eq : (box30243_12_gram30_left.bind (run row30243Orientation.signs 2 0x54836430)) = box30243_12_gram31_run0 := by decide +kernel

private theorem box30243_12_gram31_run : box30243_12_gram30_left.bind (run row30243Orientation.signs 2 0x54836430) = box30243_12_gram31_run0 :=
  box30243_12_gram31_run0_eq

private def box30243_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_12_gram31_run0 0 0 1 3 (54938073888138) false).map Grid.toRows)
private def box30243_12_gram31_left : Option (Grid 12) := box30243_12_gram31_leftRows.map Grid.ofRows
private theorem box30243_12_gram31_left_eq : splitChild? row30243Orientation.signs box30243_12_gram31_run0 0 0 1 3 (54938073888138) false = box30243_12_gram31_left := by decide +kernel

private def box30243_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_12_gram31_run0 0 0 1 3 (54938073888138) true).map Grid.toRows)
private def box30243_12_gram31_right : Option (Grid 12) := box30243_12_gram31_rightRows.map Grid.ofRows
private theorem box30243_12_gram31_right_eq : splitChild? row30243Orientation.signs box30243_12_gram31_run0 0 0 1 3 (54938073888138) true = box30243_12_gram31_right := by decide +kernel

private def box30243_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram31_left.bind (run row30243Orientation.signs 13 0x9143938191439381914393819143817593848453715354314031))).map Grid.toRows)
private def box30243_12_gram32_run0 : Option (Grid 12) := box30243_12_gram32_run0Rows.map Grid.ofRows
private theorem box30243_12_gram32_run0_eq : (box30243_12_gram31_left.bind (run row30243Orientation.signs 13 0x9143938191439381914393819143817593848453715354314031)) = box30243_12_gram32_run0 := by decide +kernel

private theorem box30243_12_gram32_run : box30243_12_gram31_left.bind (run row30243Orientation.signs 13 0x9143938191439381914393819143817593848453715354314031) = box30243_12_gram32_run0 :=
  box30243_12_gram32_run0_eq

private def box30243_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_12_gram32_run0 0 0 3 4 (86450830573634) false).map Grid.toRows)
private def box30243_12_gram32_left : Option (Grid 12) := box30243_12_gram32_leftRows.map Grid.ofRows
private theorem box30243_12_gram32_left_eq : splitChild? row30243Orientation.signs box30243_12_gram32_run0 0 0 3 4 (86450830573634) false = box30243_12_gram32_left := by decide +kernel

private def box30243_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_12_gram32_run0 0 0 3 4 (86450830573634) true).map Grid.toRows)
private def box30243_12_gram32_right : Option (Grid 12) := box30243_12_gram32_rightRows.map Grid.ofRows
private theorem box30243_12_gram32_right_eq : splitChild? row30243Orientation.signs box30243_12_gram32_run0 0 0 3 4 (86450830573634) true = box30243_12_gram32_right := by decide +kernel

private def box30243_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram32_left.bind (run row30243Orientation.signs 12 0x9143a981938191439381a174745360539143504340316430))).map Grid.toRows)
private def box30243_12_gram33_run0 : Option (Grid 12) := box30243_12_gram33_run0Rows.map Grid.ofRows
private theorem box30243_12_gram33_run0_eq : (box30243_12_gram32_left.bind (run row30243Orientation.signs 12 0x9143a981938191439381a174745360539143504340316430)) = box30243_12_gram33_run0 := by decide +kernel

private theorem box30243_12_gram33_run : box30243_12_gram32_left.bind (run row30243Orientation.signs 12 0x9143a981938191439381a174745360539143504340316430) = box30243_12_gram33_run0 :=
  box30243_12_gram33_run0_eq

private def box30243_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_12_gram33_run0 0 0 1 3 (40763117686298) false).map Grid.toRows)
private def box30243_12_gram33_left : Option (Grid 12) := box30243_12_gram33_leftRows.map Grid.ofRows
private theorem box30243_12_gram33_left_eq : splitChild? row30243Orientation.signs box30243_12_gram33_run0 0 0 1 3 (40763117686298) false = box30243_12_gram33_left := by decide +kernel

private def box30243_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_12_gram33_run0 0 0 1 3 (40763117686298) true).map Grid.toRows)
private def box30243_12_gram33_right : Option (Grid 12) := box30243_12_gram33_rightRows.map Grid.ofRows
private theorem box30243_12_gram33_right_eq : splitChild? row30243Orientation.signs box30243_12_gram33_run0 0 0 1 3 (40763117686298) true = box30243_12_gram33_right := by decide +kernel

private def box30243_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram33_left.bind (run row30243Orientation.signs 32 0x96baa6b9a9b6a97497837483a9739673745376438491a6819381934196318631643154316130a6b93194a984a174a35497837483605391438491a9819381934196318175a574a1748453745371539143504393819341543140316130))).map Grid.toRows)
private def box30243_12_gram34_run0 : Option (Grid 12) := box30243_12_gram34_run0Rows.map Grid.ofRows
private theorem box30243_12_gram34_run0_eq : (box30243_12_gram33_left.bind (run row30243Orientation.signs 32 0x96baa6b9a9b6a97497837483a9739673745376438491a6819381934196318631643154316130a6b93194a984a174a35497837483605391438491a9819381934196318175a574a1748453745371539143504393819341543140316130)) = box30243_12_gram34_run0 := by decide +kernel

private def box30243_12_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram34_run0.bind (run row30243Orientation.signs 14 0x96baa6b9a9b6a97497837483a9739673745376438491a68193819341))).map Grid.toRows)
private def box30243_12_gram34_run32 : Option (Grid 12) := box30243_12_gram34_run32Rows.map Grid.ofRows
private theorem box30243_12_gram34_run32_eq : (box30243_12_gram34_run0.bind (run row30243Orientation.signs 14 0x96baa6b9a9b6a97497837483a9739673745376438491a68193819341)) = box30243_12_gram34_run32 := by decide +kernel

private theorem box30243_12_gram34_run : box30243_12_gram33_left.bind (run row30243Orientation.signs 46 0x96baa6b9a9b6a97497837483a9739673745376438491a6819381934196318631643154316130a6b93194a984a174a35497837483605391438491a9819381934196318175a574a1748453745371539143504393819341543140316130) = box30243_12_gram34_run32 :=
  run_from_eq row30243Orientation.signs 32 14 0x96baa6b9a9b6a97497837483a9739673745376438491a6819381934196318631643154316130a6b93194a984a174a35497837483605391438491a9819381934196318175a574a1748453745371539143504393819341543140316130 box30243_12_gram34_run0_eq (box30243_12_gram34_run32_eq)

def box30243_12_gram34 : Tree 12 := .close 46 0x96baa6b9a9b6a97497837483a9739673745376438491a6819381934196318631643154316130a6b93194a984a174a35497837483605391438491a9819381934196318175a574a1748453745371539143504393819341543140316130
private theorem box30243_12_gram34_checked : box30243_12_gram34.checkToFrom row30243Orientation.signs (fun _ => false) box30243_12_gram33_left = true :=
  Tree.checkToFrom_close_eq box30243_12_gram34_run (by decide +kernel)

private def box30243_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram33_right.bind (run row30243Orientation.signs 32 0x96baa6b9a9b696737653a68193816531a9706130a6b9a9b6a08697858175a17496738673706376537453715376439543914390436043a68193816081a04190419531653164315431803140316130))).map Grid.toRows)
private def box30243_12_gram35_run0 : Option (Grid 12) := box30243_12_gram35_run0Rows.map Grid.ofRows
private theorem box30243_12_gram35_run0_eq : (box30243_12_gram33_right.bind (run row30243Orientation.signs 32 0x96baa6b9a9b696737653a68193816531a9706130a6b9a9b6a08697858175a17496738673706376537453715376439543914390436043a68193816081a04190419531653164315431803140316130)) = box30243_12_gram35_run0 := by decide +kernel

private def box30243_12_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram35_run0.bind (run row30243Orientation.signs 7 0x96baa6b9a9b696737653a6819381))).map Grid.toRows)
private def box30243_12_gram35_run32 : Option (Grid 12) := box30243_12_gram35_run32Rows.map Grid.ofRows
private theorem box30243_12_gram35_run32_eq : (box30243_12_gram35_run0.bind (run row30243Orientation.signs 7 0x96baa6b9a9b696737653a6819381)) = box30243_12_gram35_run32 := by decide +kernel

private theorem box30243_12_gram35_run : box30243_12_gram33_right.bind (run row30243Orientation.signs 39 0x96baa6b9a9b696737653a68193816531a9706130a6b9a9b6a08697858175a17496738673706376537453715376439543914390436043a68193816081a04190419531653164315431803140316130) = box30243_12_gram35_run32 :=
  run_from_eq row30243Orientation.signs 32 7 0x96baa6b9a9b696737653a68193816531a9706130a6b9a9b6a08697858175a17496738673706376537453715376439543914390436043a68193816081a04190419531653164315431803140316130 box30243_12_gram35_run0_eq (box30243_12_gram35_run32_eq)

def box30243_12_gram35 : Tree 12 := .close 39 0x96baa6b9a9b696737653a68193816531a9706130a6b9a9b6a08697858175a17496738673706376537453715376439543914390436043a68193816081a04190419531653164315431803140316130
private theorem box30243_12_gram35_checked : box30243_12_gram35.checkToFrom row30243Orientation.signs (fun _ => false) box30243_12_gram33_right = true :=
  Tree.checkToFrom_close_eq box30243_12_gram35_run (by decide +kernel)

def box30243_12_gram33 : Tree 12 := .split 12 0x9143a981938191439381a174745360539143504340316430 1 3 (40763117686298) box30243_12_gram34 box30243_12_gram35
private theorem box30243_12_gram33_checked : box30243_12_gram33.checkToFrom row30243Orientation.signs (fun _ => false) box30243_12_gram32_left = true :=
  Tree.checkToFrom_split_eq box30243_12_gram33_run box30243_12_gram33_left_eq box30243_12_gram33_right_eq box30243_12_gram34_checked box30243_12_gram35_checked

private def box30243_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram32_right.bind (run row30243Orientation.signs 32 0x91a7a197a9b6978595839673765371539543a68193819341653154316130a6b9a9b6817531946083967386737653715376439143a981a68193819341963186316531643180316130978581753194a17495837453715361536053954391439381934131949143504393819341543140316430))).map Grid.toRows)
private def box30243_12_gram36_run0 : Option (Grid 12) := box30243_12_gram36_run0Rows.map Grid.ofRows
private theorem box30243_12_gram36_run0_eq : (box30243_12_gram32_right.bind (run row30243Orientation.signs 32 0x91a7a197a9b6978595839673765371539543a68193819341653154316130a6b9a9b6817531946083967386737653715376439143a981a68193819341963186316531643180316130978581753194a17495837453715361536053954391439381934131949143504393819341543140316430)) = box30243_12_gram36_run0 := by decide +kernel

private def box30243_12_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram36_run0.bind (run row30243Orientation.signs 25 0x91a7a197a9b6978595839673765371539543a68193819341653154316130a6b9a9b681753194608396738673765371537643))).map Grid.toRows)
private def box30243_12_gram36_run32 : Option (Grid 12) := box30243_12_gram36_run32Rows.map Grid.ofRows
private theorem box30243_12_gram36_run32_eq : (box30243_12_gram36_run0.bind (run row30243Orientation.signs 25 0x91a7a197a9b6978595839673765371539543a68193819341653154316130a6b9a9b681753194608396738673765371537643)) = box30243_12_gram36_run32 := by decide +kernel

private theorem box30243_12_gram36_run : box30243_12_gram32_right.bind (run row30243Orientation.signs 57 0x91a7a197a9b6978595839673765371539543a68193819341653154316130a6b9a9b6817531946083967386737653715376439143a981a68193819341963186316531643180316130978581753194a17495837453715361536053954391439381934131949143504393819341543140316430) = box30243_12_gram36_run32 :=
  run_from_eq row30243Orientation.signs 32 25 0x91a7a197a9b6978595839673765371539543a68193819341653154316130a6b9a9b6817531946083967386737653715376439143a981a68193819341963186316531643180316130978581753194a17495837453715361536053954391439381934131949143504393819341543140316430 box30243_12_gram36_run0_eq (box30243_12_gram36_run32_eq)

def box30243_12_gram36 : Tree 12 := .close 57 0x91a7a197a9b6978595839673765371539543a68193819341653154316130a6b9a9b6817531946083967386737653715376439143a981a68193819341963186316531643180316130978581753194a17495837453715361536053954391439381934131949143504393819341543140316430
private theorem box30243_12_gram36_checked : box30243_12_gram36.checkToFrom row30243Orientation.signs (fun _ => false) box30243_12_gram32_right = true :=
  Tree.checkToFrom_close_eq box30243_12_gram36_run (by decide +kernel)

def box30243_12_gram32 : Tree 12 := .split 13 0x9143938191439381914393819143817593848453715354314031 3 4 (86450830573634) box30243_12_gram33 box30243_12_gram36
private theorem box30243_12_gram32_checked : box30243_12_gram32.checkToFrom row30243Orientation.signs (fun _ => false) box30243_12_gram31_left = true :=
  Tree.checkToFrom_split_eq box30243_12_gram32_run box30243_12_gram32_left_eq box30243_12_gram32_right_eq box30243_12_gram33_checked box30243_12_gram36_checked

private def box30243_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram31_right.bind (run row30243Orientation.signs 32 0x9143938191439381914393819143938191439381914393819081914393819143a6819381a186a0869143a68193816031b786a1868673807370637653914376819381a081608165318031613081759184a17484537453645371536153605350436531543140316130))).map Grid.toRows)
private def box30243_12_gram37_run0 : Option (Grid 12) := box30243_12_gram37_run0Rows.map Grid.ofRows
private theorem box30243_12_gram37_run0_eq : (box30243_12_gram31_right.bind (run row30243Orientation.signs 32 0x9143938191439381914393819143938191439381914393819081914393819143a6819381a186a0869143a68193816031b786a1868673807370637653914376819381a081608165318031613081759184a17484537453645371536153605350436531543140316130)) = box30243_12_gram37_run0 := by decide +kernel

private def box30243_12_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram37_run0.bind (run row30243Orientation.signs 20 0x9143938191439381914393819143938191439381914393819081914393819143a6819381a186a086))).map Grid.toRows)
private def box30243_12_gram37_run32 : Option (Grid 12) := box30243_12_gram37_run32Rows.map Grid.ofRows
private theorem box30243_12_gram37_run32_eq : (box30243_12_gram37_run0.bind (run row30243Orientation.signs 20 0x9143938191439381914393819143938191439381914393819081914393819143a6819381a186a086)) = box30243_12_gram37_run32 := by decide +kernel

private theorem box30243_12_gram37_run : box30243_12_gram31_right.bind (run row30243Orientation.signs 52 0x9143938191439381914393819143938191439381914393819081914393819143a6819381a186a0869143a68193816031b786a1868673807370637653914376819381a081608165318031613081759184a17484537453645371536153605350436531543140316130) = box30243_12_gram37_run32 :=
  run_from_eq row30243Orientation.signs 32 20 0x9143938191439381914393819143938191439381914393819081914393819143a6819381a186a0869143a68193816031b786a1868673807370637653914376819381a081608165318031613081759184a17484537453645371536153605350436531543140316130 box30243_12_gram37_run0_eq (box30243_12_gram37_run32_eq)

private def box30243_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_12_gram37_run32 0 0 3 4 (86450830573634) false).map Grid.toRows)
private def box30243_12_gram37_left : Option (Grid 12) := box30243_12_gram37_leftRows.map Grid.ofRows
private theorem box30243_12_gram37_left_eq : splitChild? row30243Orientation.signs box30243_12_gram37_run32 0 0 3 4 (86450830573634) false = box30243_12_gram37_left := by decide +kernel

private def box30243_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_12_gram37_run32 0 0 3 4 (86450830573634) true).map Grid.toRows)
private def box30243_12_gram37_right : Option (Grid 12) := box30243_12_gram37_rightRows.map Grid.ofRows
private theorem box30243_12_gram37_right_eq : splitChild? row30243Orientation.signs box30243_12_gram37_run32 0 0 3 4 (86450830573634) true = box30243_12_gram37_right := by decide +kernel

private def box30243_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram37_left.bind (run row30243Orientation.signs 32 0x706576a47453a6815461a87064baa6b9b4a9a9b6a186a08660439681a97096ba64baa6b9a9b6b47696739143904396819381a9707453914390439381a04164314031))).map Grid.toRows)
private def box30243_12_gram38_run0 : Option (Grid 12) := box30243_12_gram38_run0Rows.map Grid.ofRows
private theorem box30243_12_gram38_run0_eq : (box30243_12_gram37_left.bind (run row30243Orientation.signs 32 0x706576a47453a6815461a87064baa6b9b4a9a9b6a186a08660439681a97096ba64baa6b9a9b6b47696739143904396819381a9707453914390439381a04164314031)) = box30243_12_gram38_run0 := by decide +kernel

private def box30243_12_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram38_run0.bind (run row30243Orientation.signs 1 0x7065))).map Grid.toRows)
private def box30243_12_gram38_run32 : Option (Grid 12) := box30243_12_gram38_run32Rows.map Grid.ofRows
private theorem box30243_12_gram38_run32_eq : (box30243_12_gram38_run0.bind (run row30243Orientation.signs 1 0x7065)) = box30243_12_gram38_run32 := by decide +kernel

private theorem box30243_12_gram38_run : box30243_12_gram37_left.bind (run row30243Orientation.signs 33 0x706576a47453a6815461a87064baa6b9b4a9a9b6a186a08660439681a97096ba64baa6b9a9b6b47696739143904396819381a9707453914390439381a04164314031) = box30243_12_gram38_run32 :=
  run_from_eq row30243Orientation.signs 32 1 0x706576a47453a6815461a87064baa6b9b4a9a9b6a186a08660439681a97096ba64baa6b9a9b6b47696739143904396819381a9707453914390439381a04164314031 box30243_12_gram38_run0_eq (box30243_12_gram38_run32_eq)

def box30243_12_gram38 : Tree 12 := .close 33 0x706576a47453a6815461a87064baa6b9b4a9a9b6a186a08660439681a97096ba64baa6b9a9b6b47696739143904396819381a9707453914390439381a04164314031
private theorem box30243_12_gram38_checked : box30243_12_gram38.checkToFrom row30243Orientation.signs (fun _ => false) box30243_12_gram37_left = true :=
  Tree.checkToFrom_close_eq box30243_12_gram38_run (by decide +kernel)

private def box30243_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram37_right.bind (run row30243Orientation.signs 26 0x81b6b896b1a4968196baa6b9b4a9a9b6914396819381a97096baa6b9a9b696739143904396819381a970914390439381a0414031))).map Grid.toRows)
private def box30243_12_gram39_run0 : Option (Grid 12) := box30243_12_gram39_run0Rows.map Grid.ofRows
private theorem box30243_12_gram39_run0_eq : (box30243_12_gram37_right.bind (run row30243Orientation.signs 26 0x81b6b896b1a4968196baa6b9b4a9a9b6914396819381a97096baa6b9a9b696739143904396819381a970914390439381a0414031)) = box30243_12_gram39_run0 := by decide +kernel

private theorem box30243_12_gram39_run : box30243_12_gram37_right.bind (run row30243Orientation.signs 26 0x81b6b896b1a4968196baa6b9b4a9a9b6914396819381a97096baa6b9a9b696739143904396819381a970914390439381a0414031) = box30243_12_gram39_run0 :=
  box30243_12_gram39_run0_eq

def box30243_12_gram39 : Tree 12 := .close 26 0x81b6b896b1a4968196baa6b9b4a9a9b6914396819381a97096baa6b9a9b696739143904396819381a970914390439381a0414031
private theorem box30243_12_gram39_checked : box30243_12_gram39.checkToFrom row30243Orientation.signs (fun _ => false) box30243_12_gram37_right = true :=
  Tree.checkToFrom_close_eq box30243_12_gram39_run (by decide +kernel)

def box30243_12_gram37 : Tree 12 := .split 52 0x9143938191439381914393819143938191439381914393819081914393819143a6819381a186a0869143a68193816031b786a1868673807370637653914376819381a081608165318031613081759184a17484537453645371536153605350436531543140316130 3 4 (86450830573634) box30243_12_gram38 box30243_12_gram39
private theorem box30243_12_gram37_checked : box30243_12_gram37.checkToFrom row30243Orientation.signs (fun _ => false) box30243_12_gram31_right = true :=
  Tree.checkToFrom_split_eq box30243_12_gram37_run box30243_12_gram37_left_eq box30243_12_gram37_right_eq box30243_12_gram38_checked box30243_12_gram39_checked

def box30243_12_gram31 : Tree 12 := .split 2 0x54836430 1 3 (54938073888138) box30243_12_gram32 box30243_12_gram37
private theorem box30243_12_gram31_checked : box30243_12_gram31.checkToFrom row30243Orientation.signs (fun _ => false) box30243_12_gram30_left = true :=
  Tree.checkToFrom_split_eq box30243_12_gram31_run box30243_12_gram31_left_eq box30243_12_gram31_right_eq box30243_12_gram32_checked box30243_12_gram37_checked

private def box30243_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram30_right.bind (run row30243Orientation.signs 1 0x6453))).map Grid.toRows)
private def box30243_12_gram40_run0 : Option (Grid 12) := box30243_12_gram40_run0Rows.map Grid.ofRows
private theorem box30243_12_gram40_run0_eq : (box30243_12_gram30_right.bind (run row30243Orientation.signs 1 0x6453)) = box30243_12_gram40_run0 := by decide +kernel

private theorem box30243_12_gram40_run : box30243_12_gram30_right.bind (run row30243Orientation.signs 1 0x6453) = box30243_12_gram40_run0 :=
  box30243_12_gram40_run0_eq

private def box30243_12_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_12_gram40_run0 0 0 1 3 (54938073888138) false).map Grid.toRows)
private def box30243_12_gram40_left : Option (Grid 12) := box30243_12_gram40_leftRows.map Grid.ofRows
private theorem box30243_12_gram40_left_eq : splitChild? row30243Orientation.signs box30243_12_gram40_run0 0 0 1 3 (54938073888138) false = box30243_12_gram40_left := by decide +kernel

private def box30243_12_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_12_gram40_run0 0 0 1 3 (54938073888138) true).map Grid.toRows)
private def box30243_12_gram40_right : Option (Grid 12) := box30243_12_gram40_rightRows.map Grid.ofRows
private theorem box30243_12_gram40_right_eq : splitChild? row30243Orientation.signs box30243_12_gram40_run0 0 0 1 3 (54938073888138) true = box30243_12_gram40_right := by decide +kernel

private def box30243_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram40_left.bind (run row30243Orientation.signs 20 0x31949183934131949143938193419143938193419174745391439381543181759184715354818431))).map Grid.toRows)
private def box30243_12_gram41_run0 : Option (Grid 12) := box30243_12_gram41_run0Rows.map Grid.ofRows
private theorem box30243_12_gram41_run0_eq : (box30243_12_gram40_left.bind (run row30243Orientation.signs 20 0x31949183934131949143938193419143938193419174745391439381543181759184715354818431)) = box30243_12_gram41_run0 := by decide +kernel

private theorem box30243_12_gram41_run : box30243_12_gram40_left.bind (run row30243Orientation.signs 20 0x31949183934131949143938193419143938193419174745391439381543181759184715354818431) = box30243_12_gram41_run0 :=
  box30243_12_gram41_run0_eq

def box30243_12_gram41 : Tree 12 := .close 20 0x31949183934131949143938193419143938193419174745391439381543181759184715354818431
private theorem box30243_12_gram41_checked : box30243_12_gram41.checkToFrom row30243Orientation.signs (fun _ => false) box30243_12_gram40_left = true :=
  Tree.checkToFrom_close_eq box30243_12_gram41_run (by decide +kernel)

private def box30243_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram40_right.bind (run row30243Orientation.signs 30 0x8491a68193819081a1868265917486738073706376537453a68176815461653164318031643061308175918460838653715361536531803140316130))).map Grid.toRows)
private def box30243_12_gram42_run0 : Option (Grid 12) := box30243_12_gram42_run0Rows.map Grid.ofRows
private theorem box30243_12_gram42_run0_eq : (box30243_12_gram40_right.bind (run row30243Orientation.signs 30 0x8491a68193819081a1868265917486738073706376537453a68176815461653164318031643061308175918460838653715361536531803140316130)) = box30243_12_gram42_run0 := by decide +kernel

private theorem box30243_12_gram42_run : box30243_12_gram40_right.bind (run row30243Orientation.signs 30 0x8491a68193819081a1868265917486738073706376537453a68176815461653164318031643061308175918460838653715361536531803140316130) = box30243_12_gram42_run0 :=
  box30243_12_gram42_run0_eq

private def box30243_12_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_12_gram42_run0 0 0 3 4 (121347893246492) false).map Grid.toRows)
private def box30243_12_gram42_left : Option (Grid 12) := box30243_12_gram42_leftRows.map Grid.ofRows
private theorem box30243_12_gram42_left_eq : splitChild? row30243Orientation.signs box30243_12_gram42_run0 0 0 3 4 (121347893246492) false = box30243_12_gram42_left := by decide +kernel

private def box30243_12_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_12_gram42_run0 0 0 3 4 (121347893246492) true).map Grid.toRows)
private def box30243_12_gram42_right : Option (Grid 12) := box30243_12_gram42_rightRows.map Grid.ofRows
private theorem box30243_12_gram42_right_eq : splitChild? row30243Orientation.signs box30243_12_gram42_run0 0 0 3 4 (121347893246492) true = box30243_12_gram42_right := by decide +kernel

private def box30243_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram42_left.bind (run row30243Orientation.signs 32 0x91868175869196baa6b971a991a8a9b6a1869781a681968196baa6b9a9b6a18696739143968193819341a970a6b9a9b6a08696739143904380438491968193819341a970a0869074745391438043a0414031))).map Grid.toRows)
private def box30243_12_gram43_run0 : Option (Grid 12) := box30243_12_gram43_run0Rows.map Grid.ofRows
private theorem box30243_12_gram43_run0_eq : (box30243_12_gram42_left.bind (run row30243Orientation.signs 32 0x91868175869196baa6b971a991a8a9b6a1869781a681968196baa6b9a9b6a18696739143968193819341a970a6b9a9b6a08696739143904380438491968193819341a970a0869074745391438043a0414031)) = box30243_12_gram43_run0 := by decide +kernel

private def box30243_12_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram43_run0.bind (run row30243Orientation.signs 9 0x91868175869196baa6b971a991a8a9b6a186))).map Grid.toRows)
private def box30243_12_gram43_run32 : Option (Grid 12) := box30243_12_gram43_run32Rows.map Grid.ofRows
private theorem box30243_12_gram43_run32_eq : (box30243_12_gram43_run0.bind (run row30243Orientation.signs 9 0x91868175869196baa6b971a991a8a9b6a186)) = box30243_12_gram43_run32 := by decide +kernel

private theorem box30243_12_gram43_run : box30243_12_gram42_left.bind (run row30243Orientation.signs 41 0x91868175869196baa6b971a991a8a9b6a1869781a681968196baa6b9a9b6a18696739143968193819341a970a6b9a9b6a08696739143904380438491968193819341a970a0869074745391438043a0414031) = box30243_12_gram43_run32 :=
  run_from_eq row30243Orientation.signs 32 9 0x91868175869196baa6b971a991a8a9b6a1869781a681968196baa6b9a9b6a18696739143968193819341a970a6b9a9b6a08696739143904380438491968193819341a970a0869074745391438043a0414031 box30243_12_gram43_run0_eq (box30243_12_gram43_run32_eq)

def box30243_12_gram43 : Tree 12 := .close 41 0x91868175869196baa6b971a991a8a9b6a1869781a681968196baa6b9a9b6a18696739143968193819341a970a6b9a9b6a08696739143904380438491968193819341a970a0869074745391438043a0414031
private theorem box30243_12_gram43_checked : box30243_12_gram43.checkToFrom row30243Orientation.signs (fun _ => false) box30243_12_gram42_left = true :=
  Tree.checkToFrom_close_eq box30243_12_gram43_run (by decide +kernel)

private def box30243_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram42_right.bind (run row30243Orientation.signs 20 0x53626531613032102185819431949384845384915461213032877285819484536453914393418270))).map Grid.toRows)
private def box30243_12_gram44_run0 : Option (Grid 12) := box30243_12_gram44_run0Rows.map Grid.ofRows
private theorem box30243_12_gram44_run0_eq : (box30243_12_gram42_right.bind (run row30243Orientation.signs 20 0x53626531613032102185819431949384845384915461213032877285819484536453914393418270)) = box30243_12_gram44_run0 := by decide +kernel

private theorem box30243_12_gram44_run : box30243_12_gram42_right.bind (run row30243Orientation.signs 20 0x53626531613032102185819431949384845384915461213032877285819484536453914393418270) = box30243_12_gram44_run0 :=
  box30243_12_gram44_run0_eq

def box30243_12_gram44 : Tree 12 := .close 20 0x53626531613032102185819431949384845384915461213032877285819484536453914393418270
private theorem box30243_12_gram44_checked : box30243_12_gram44.checkToFrom row30243Orientation.signs (fun _ => false) box30243_12_gram42_right = true :=
  Tree.checkToFrom_close_eq box30243_12_gram44_run (by decide +kernel)

def box30243_12_gram42 : Tree 12 := .split 30 0x8491a68193819081a1868265917486738073706376537453a68176815461653164318031643061308175918460838653715361536531803140316130 3 4 (121347893246492) box30243_12_gram43 box30243_12_gram44
private theorem box30243_12_gram42_checked : box30243_12_gram42.checkToFrom row30243Orientation.signs (fun _ => false) box30243_12_gram40_right = true :=
  Tree.checkToFrom_split_eq box30243_12_gram42_run box30243_12_gram42_left_eq box30243_12_gram42_right_eq box30243_12_gram43_checked box30243_12_gram44_checked

def box30243_12_gram40 : Tree 12 := .split 1 0x6453 1 3 (54938073888138) box30243_12_gram41 box30243_12_gram42
private theorem box30243_12_gram40_checked : box30243_12_gram40.checkToFrom row30243Orientation.signs (fun _ => false) box30243_12_gram30_right = true :=
  Tree.checkToFrom_split_eq box30243_12_gram40_run box30243_12_gram40_left_eq box30243_12_gram40_right_eq box30243_12_gram41_checked box30243_12_gram42_checked

def box30243_12_gram30 : Tree 12 := .split 2 0x71834031 3 4 (103899361910063) box30243_12_gram31 box30243_12_gram40
private theorem box30243_12_gram30_checked : box30243_12_gram30.checkToFrom row30243Orientation.signs (fun _ => false) box30243_12_gram29_left = true :=
  Tree.checkToFrom_split_eq box30243_12_gram30_run box30243_12_gram30_left_eq box30243_12_gram30_right_eq box30243_12_gram31_checked box30243_12_gram40_checked

private def box30243_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram29_right.bind (run row30243Orientation.signs 10 0x6320321021877186826571638653615365316130))).map Grid.toRows)
private def box30243_12_gram45_run0 : Option (Grid 12) := box30243_12_gram45_run0Rows.map Grid.ofRows
private theorem box30243_12_gram45_run0_eq : (box30243_12_gram29_right.bind (run row30243Orientation.signs 10 0x6320321021877186826571638653615365316130)) = box30243_12_gram45_run0 := by decide +kernel

private theorem box30243_12_gram45_run : box30243_12_gram29_right.bind (run row30243Orientation.signs 10 0x6320321021877186826571638653615365316130) = box30243_12_gram45_run0 :=
  box30243_12_gram45_run0_eq

def box30243_12_gram45 : Tree 12 := .close 10 0x6320321021877186826571638653615365316130
private theorem box30243_12_gram45_checked : box30243_12_gram45.checkToFrom row30243Orientation.signs (fun _ => false) box30243_12_gram29_right = true :=
  Tree.checkToFrom_close_eq box30243_12_gram45_run (by decide +kernel)

def box30243_12_gram29 : Tree 12 := .split 0 0x0 1 3 (83287986291818) box30243_12_gram30 box30243_12_gram45
private theorem box30243_12_gram29_checked : box30243_12_gram29.checkToFrom row30243Orientation.signs (fun _ => false) box30243_12_gram28_left = true :=
  Tree.checkToFrom_split_eq box30243_12_gram29_run box30243_12_gram29_left_eq box30243_12_gram29_right_eq box30243_12_gram30_checked box30243_12_gram45_checked

private theorem box30243_12_gram46_run : box30243_12_gram28_right.bind (run row30243Orientation.signs 0 0x0) = box30243_12_gram28_right :=
  run_from_zero row30243Orientation.signs 0 box30243_12_gram28_right

private def box30243_12_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_12_gram28_right 0 0 1 3 (83287986291818) false).map Grid.toRows)
private def box30243_12_gram46_left : Option (Grid 12) := box30243_12_gram46_leftRows.map Grid.ofRows
private theorem box30243_12_gram46_left_eq : splitChild? row30243Orientation.signs box30243_12_gram28_right 0 0 1 3 (83287986291818) false = box30243_12_gram46_left := by decide +kernel

private def box30243_12_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_12_gram28_right 0 0 1 3 (83287986291818) true).map Grid.toRows)
private def box30243_12_gram46_right : Option (Grid 12) := box30243_12_gram46_rightRows.map Grid.ofRows
private theorem box30243_12_gram46_right_eq : splitChild? row30243Orientation.signs box30243_12_gram28_right 0 0 1 3 (83287986291818) true = box30243_12_gram46_right := by decide +kernel

private def box30243_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram46_left.bind (run row30243Orientation.signs 1 0x7183))).map Grid.toRows)
private def box30243_12_gram47_run0 : Option (Grid 12) := box30243_12_gram47_run0Rows.map Grid.ofRows
private theorem box30243_12_gram47_run0_eq : (box30243_12_gram46_left.bind (run row30243Orientation.signs 1 0x7183)) = box30243_12_gram47_run0 := by decide +kernel

private theorem box30243_12_gram47_run : box30243_12_gram46_left.bind (run row30243Orientation.signs 1 0x7183) = box30243_12_gram47_run0 :=
  box30243_12_gram47_run0_eq

private def box30243_12_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_12_gram47_run0 0 0 3 4 (173693487255781) false).map Grid.toRows)
private def box30243_12_gram47_left : Option (Grid 12) := box30243_12_gram47_leftRows.map Grid.ofRows
private theorem box30243_12_gram47_left_eq : splitChild? row30243Orientation.signs box30243_12_gram47_run0 0 0 3 4 (173693487255781) false = box30243_12_gram47_left := by decide +kernel

private def box30243_12_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_12_gram47_run0 0 0 3 4 (173693487255781) true).map Grid.toRows)
private def box30243_12_gram47_right : Option (Grid 12) := box30243_12_gram47_rightRows.map Grid.ofRows
private theorem box30243_12_gram47_right_eq : splitChild? row30243Orientation.signs box30243_12_gram47_run0 0 0 3 4 (173693487255781) true = box30243_12_gram47_right := by decide +kernel

private def box30243_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram47_left.bind (run row30243Orientation.signs 3 0x645391845473))).map Grid.toRows)
private def box30243_12_gram48_run0 : Option (Grid 12) := box30243_12_gram48_run0Rows.map Grid.ofRows
private theorem box30243_12_gram48_run0_eq : (box30243_12_gram47_left.bind (run row30243Orientation.signs 3 0x645391845473)) = box30243_12_gram48_run0 := by decide +kernel

private theorem box30243_12_gram48_run : box30243_12_gram47_left.bind (run row30243Orientation.signs 3 0x645391845473) = box30243_12_gram48_run0 :=
  box30243_12_gram48_run0_eq

private def box30243_12_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_12_gram48_run0 0 0 1 3 (54938073888138) false).map Grid.toRows)
private def box30243_12_gram48_left : Option (Grid 12) := box30243_12_gram48_leftRows.map Grid.ofRows
private theorem box30243_12_gram48_left_eq : splitChild? row30243Orientation.signs box30243_12_gram48_run0 0 0 1 3 (54938073888138) false = box30243_12_gram48_left := by decide +kernel

private def box30243_12_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_12_gram48_run0 0 0 1 3 (54938073888138) true).map Grid.toRows)
private def box30243_12_gram48_right : Option (Grid 12) := box30243_12_gram48_rightRows.map Grid.ofRows
private theorem box30243_12_gram48_right_eq : splitChild? row30243Orientation.signs box30243_12_gram48_run0 0 0 1 3 (54938073888138) true = box30243_12_gram48_right := by decide +kernel

private def box30243_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram48_left.bind (run row30243Orientation.signs 8 0x31949183938193418175918471538431))).map Grid.toRows)
private def box30243_12_gram49_run0 : Option (Grid 12) := box30243_12_gram49_run0Rows.map Grid.ofRows
private theorem box30243_12_gram49_run0_eq : (box30243_12_gram48_left.bind (run row30243Orientation.signs 8 0x31949183938193418175918471538431)) = box30243_12_gram49_run0 := by decide +kernel

private theorem box30243_12_gram49_run : box30243_12_gram48_left.bind (run row30243Orientation.signs 8 0x31949183938193418175918471538431) = box30243_12_gram49_run0 :=
  box30243_12_gram49_run0_eq

def box30243_12_gram49 : Tree 12 := .close 8 0x31949183938193418175918471538431
private theorem box30243_12_gram49_checked : box30243_12_gram49.checkToFrom row30243Orientation.signs (fun _ => false) box30243_12_gram48_left = true :=
  Tree.checkToFrom_close_eq box30243_12_gram49_run (by decide +kernel)

private def box30243_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram48_right.bind (run row30243Orientation.signs 27 0x403143753194935495834073706376539381546193416531643161306497768581759174748360838653715361536531843180316130))).map Grid.toRows)
private def box30243_12_gram50_run0 : Option (Grid 12) := box30243_12_gram50_run0Rows.map Grid.ofRows
private theorem box30243_12_gram50_run0_eq : (box30243_12_gram48_right.bind (run row30243Orientation.signs 27 0x403143753194935495834073706376539381546193416531643161306497768581759174748360838653715361536531843180316130)) = box30243_12_gram50_run0 := by decide +kernel

private theorem box30243_12_gram50_run : box30243_12_gram48_right.bind (run row30243Orientation.signs 27 0x403143753194935495834073706376539381546193416531643161306497768581759174748360838653715361536531843180316130) = box30243_12_gram50_run0 :=
  box30243_12_gram50_run0_eq

def box30243_12_gram50 : Tree 12 := .close 27 0x403143753194935495834073706376539381546193416531643161306497768581759174748360838653715361536531843180316130
private theorem box30243_12_gram50_checked : box30243_12_gram50.checkToFrom row30243Orientation.signs (fun _ => false) box30243_12_gram48_right = true :=
  Tree.checkToFrom_close_eq box30243_12_gram50_run (by decide +kernel)

def box30243_12_gram48 : Tree 12 := .split 3 0x645391845473 1 3 (54938073888138) box30243_12_gram49 box30243_12_gram50
private theorem box30243_12_gram48_checked : box30243_12_gram48.checkToFrom row30243Orientation.signs (fun _ => false) box30243_12_gram47_left = true :=
  Tree.checkToFrom_split_eq box30243_12_gram48_run box30243_12_gram48_left_eq box30243_12_gram48_right_eq box30243_12_gram49_checked box30243_12_gram50_checked

private def box30243_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram47_right.bind (run row30243Orientation.signs 1 0x7043))).map Grid.toRows)
private def box30243_12_gram51_run0 : Option (Grid 12) := box30243_12_gram51_run0Rows.map Grid.ofRows
private theorem box30243_12_gram51_run0_eq : (box30243_12_gram47_right.bind (run row30243Orientation.signs 1 0x7043)) = box30243_12_gram51_run0 := by decide +kernel

private theorem box30243_12_gram51_run : box30243_12_gram47_right.bind (run row30243Orientation.signs 1 0x7043) = box30243_12_gram51_run0 :=
  box30243_12_gram51_run0_eq

def box30243_12_gram51 : Tree 12 := .close 1 0x7043
private theorem box30243_12_gram51_checked : box30243_12_gram51.checkToFrom row30243Orientation.signs (fun _ => false) box30243_12_gram47_right = true :=
  Tree.checkToFrom_close_eq box30243_12_gram51_run (by decide +kernel)

def box30243_12_gram47 : Tree 12 := .split 1 0x7183 3 4 (173693487255781) box30243_12_gram48 box30243_12_gram51
private theorem box30243_12_gram47_checked : box30243_12_gram47.checkToFrom row30243Orientation.signs (fun _ => false) box30243_12_gram46_left = true :=
  Tree.checkToFrom_split_eq box30243_12_gram47_run box30243_12_gram47_left_eq box30243_12_gram47_right_eq box30243_12_gram48_checked box30243_12_gram51_checked

private def box30243_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram46_right.bind (run row30243Orientation.signs 10 0x6320321021877186826571638653615365316130))).map Grid.toRows)
private def box30243_12_gram52_run0 : Option (Grid 12) := box30243_12_gram52_run0Rows.map Grid.ofRows
private theorem box30243_12_gram52_run0_eq : (box30243_12_gram46_right.bind (run row30243Orientation.signs 10 0x6320321021877186826571638653615365316130)) = box30243_12_gram52_run0 := by decide +kernel

private theorem box30243_12_gram52_run : box30243_12_gram46_right.bind (run row30243Orientation.signs 10 0x6320321021877186826571638653615365316130) = box30243_12_gram52_run0 :=
  box30243_12_gram52_run0_eq

def box30243_12_gram52 : Tree 12 := .close 10 0x6320321021877186826571638653615365316130
private theorem box30243_12_gram52_checked : box30243_12_gram52.checkToFrom row30243Orientation.signs (fun _ => false) box30243_12_gram46_right = true :=
  Tree.checkToFrom_close_eq box30243_12_gram52_run (by decide +kernel)

def box30243_12_gram46 : Tree 12 := .split 0 0x0 1 3 (83287986291818) box30243_12_gram47 box30243_12_gram52
private theorem box30243_12_gram46_checked : box30243_12_gram46.checkToFrom row30243Orientation.signs (fun _ => false) box30243_12_gram28_right = true :=
  Tree.checkToFrom_split_eq box30243_12_gram46_run box30243_12_gram46_left_eq box30243_12_gram46_right_eq box30243_12_gram47_checked box30243_12_gram52_checked

def box30243_12_gram28 : Tree 12 := .split 1 0x6453 3 4 (138796424582922) box30243_12_gram29 box30243_12_gram46
theorem box30243_12_gram28_checked : box30243_12_gram28.checkToFrom row30243Orientation.signs (fun _ => false) box30243_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box30243_12_gram28_run box30243_12_gram28_left_eq box30243_12_gram28_right_eq box30243_12_gram29_checked box30243_12_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
