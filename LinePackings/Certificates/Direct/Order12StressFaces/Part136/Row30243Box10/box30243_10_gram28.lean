module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box10.Bounds

/-! # Gram checks for row 30243 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30243_10_gram28_run : box30243_10_gram0_right.bind (run row30243Orientation.signs 0 0x0) = box30243_10_gram0_right :=
  run_from_zero row30243Orientation.signs 0 box30243_10_gram0_right

private def box30243_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_10_gram0_right 0 0 3 4 (136429311912781) false).map Grid.toRows)
private def box30243_10_gram28_left : Option (Grid 12) := box30243_10_gram28_leftRows.map Grid.ofRows
private theorem box30243_10_gram28_left_eq : splitChild? row30243Orientation.signs box30243_10_gram0_right 0 0 3 4 (136429311912781) false = box30243_10_gram28_left := by decide +kernel

private def box30243_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_10_gram0_right 0 0 3 4 (136429311912781) true).map Grid.toRows)
private def box30243_10_gram28_right : Option (Grid 12) := box30243_10_gram28_rightRows.map Grid.ofRows
private theorem box30243_10_gram28_right_eq : splitChild? row30243Orientation.signs box30243_10_gram0_right 0 0 3 4 (136429311912781) true = box30243_10_gram28_right := by decide +kernel

private theorem box30243_10_gram29_run : box30243_10_gram28_left.bind (run row30243Orientation.signs 0 0x0) = box30243_10_gram28_left :=
  run_from_zero row30243Orientation.signs 0 box30243_10_gram28_left

private def box30243_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_10_gram28_left 0 0 1 3 (82388743978617) false).map Grid.toRows)
private def box30243_10_gram29_left : Option (Grid 12) := box30243_10_gram29_leftRows.map Grid.ofRows
private theorem box30243_10_gram29_left_eq : splitChild? row30243Orientation.signs box30243_10_gram28_left 0 0 1 3 (82388743978617) false = box30243_10_gram29_left := by decide +kernel

private def box30243_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_10_gram28_left 0 0 1 3 (82388743978617) true).map Grid.toRows)
private def box30243_10_gram29_right : Option (Grid 12) := box30243_10_gram29_rightRows.map Grid.ofRows
private theorem box30243_10_gram29_right_eq : splitChild? row30243Orientation.signs box30243_10_gram28_left 0 0 1 3 (82388743978617) true = box30243_10_gram29_right := by decide +kernel

private def box30243_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram29_left.bind (run row30243Orientation.signs 1 0x7183))).map Grid.toRows)
private def box30243_10_gram30_run0 : Option (Grid 12) := box30243_10_gram30_run0Rows.map Grid.ofRows
private theorem box30243_10_gram30_run0_eq : (box30243_10_gram29_left.bind (run row30243Orientation.signs 1 0x7183)) = box30243_10_gram30_run0 := by decide +kernel

private theorem box30243_10_gram30_run : box30243_10_gram29_left.bind (run row30243Orientation.signs 1 0x7183) = box30243_10_gram30_run0 :=
  box30243_10_gram30_run0_eq

private def box30243_10_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_10_gram30_run0 0 0 3 4 (100718128811784) false).map Grid.toRows)
private def box30243_10_gram30_left : Option (Grid 12) := box30243_10_gram30_leftRows.map Grid.ofRows
private theorem box30243_10_gram30_left_eq : splitChild? row30243Orientation.signs box30243_10_gram30_run0 0 0 3 4 (100718128811784) false = box30243_10_gram30_left := by decide +kernel

private def box30243_10_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_10_gram30_run0 0 0 3 4 (100718128811784) true).map Grid.toRows)
private def box30243_10_gram30_right : Option (Grid 12) := box30243_10_gram30_rightRows.map Grid.ofRows
private theorem box30243_10_gram30_right_eq : splitChild? row30243Orientation.signs box30243_10_gram30_run0 0 0 3 4 (100718128811784) true = box30243_10_gram30_right := by decide +kernel

private def box30243_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram30_left.bind (run row30243Orientation.signs 1 0x5483))).map Grid.toRows)
private def box30243_10_gram31_run0 : Option (Grid 12) := box30243_10_gram31_run0Rows.map Grid.ofRows
private theorem box30243_10_gram31_run0_eq : (box30243_10_gram30_left.bind (run row30243Orientation.signs 1 0x5483)) = box30243_10_gram31_run0 := by decide +kernel

private theorem box30243_10_gram31_run : box30243_10_gram30_left.bind (run row30243Orientation.signs 1 0x5483) = box30243_10_gram31_run0 :=
  box30243_10_gram31_run0_eq

private def box30243_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_10_gram31_run0 0 0 1 3 (53397231421433) false).map Grid.toRows)
private def box30243_10_gram31_left : Option (Grid 12) := box30243_10_gram31_leftRows.map Grid.ofRows
private theorem box30243_10_gram31_left_eq : splitChild? row30243Orientation.signs box30243_10_gram31_run0 0 0 1 3 (53397231421433) false = box30243_10_gram31_left := by decide +kernel

private def box30243_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_10_gram31_run0 0 0 1 3 (53397231421433) true).map Grid.toRows)
private def box30243_10_gram31_right : Option (Grid 12) := box30243_10_gram31_rightRows.map Grid.ofRows
private theorem box30243_10_gram31_right_eq : splitChild? row30243Orientation.signs box30243_10_gram31_run0 0 0 1 3 (53397231421433) true = box30243_10_gram31_right := by decide +kernel

private def box30243_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram31_left.bind (run row30243Orientation.signs 18 0x914393819143938191439381914393819143938191432170817593848453715354314031))).map Grid.toRows)
private def box30243_10_gram32_run0 : Option (Grid 12) := box30243_10_gram32_run0Rows.map Grid.ofRows
private theorem box30243_10_gram32_run0_eq : (box30243_10_gram31_left.bind (run row30243Orientation.signs 18 0x914393819143938191439381914393819143938191432170817593848453715354314031)) = box30243_10_gram32_run0 := by decide +kernel

private theorem box30243_10_gram32_run : box30243_10_gram31_left.bind (run row30243Orientation.signs 18 0x914393819143938191439381914393819143938191432170817593848453715354314031) = box30243_10_gram32_run0 :=
  box30243_10_gram32_run0_eq

private def box30243_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_10_gram32_run0 0 0 3 4 (82862537261286) false).map Grid.toRows)
private def box30243_10_gram32_left : Option (Grid 12) := box30243_10_gram32_leftRows.map Grid.ofRows
private theorem box30243_10_gram32_left_eq : splitChild? row30243Orientation.signs box30243_10_gram32_run0 0 0 3 4 (82862537261286) false = box30243_10_gram32_left := by decide +kernel

private def box30243_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_10_gram32_run0 0 0 3 4 (82862537261286) true).map Grid.toRows)
private def box30243_10_gram32_right : Option (Grid 12) := box30243_10_gram32_rightRows.map Grid.ofRows
private theorem box30243_10_gram32_right_eq : splitChild? row30243Orientation.signs box30243_10_gram32_run0 0 0 3 4 (82862537261286) true = box30243_10_gram32_right := by decide +kernel

private def box30243_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram32_left.bind (run row30243Orientation.signs 11 0x9143a981938191439381a574a1747453914354316430))).map Grid.toRows)
private def box30243_10_gram33_run0 : Option (Grid 12) := box30243_10_gram33_run0Rows.map Grid.ofRows
private theorem box30243_10_gram33_run0_eq : (box30243_10_gram32_left.bind (run row30243Orientation.signs 11 0x9143a981938191439381a574a1747453914354316430)) = box30243_10_gram33_run0 := by decide +kernel

private theorem box30243_10_gram33_run : box30243_10_gram32_left.bind (run row30243Orientation.signs 11 0x9143a981938191439381a574a1747453914354316430) = box30243_10_gram33_run0 :=
  box30243_10_gram33_run0_eq

private def box30243_10_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_10_gram33_run0 0 0 1 3 (38901475142841) false).map Grid.toRows)
private def box30243_10_gram33_left : Option (Grid 12) := box30243_10_gram33_leftRows.map Grid.ofRows
private theorem box30243_10_gram33_left_eq : splitChild? row30243Orientation.signs box30243_10_gram33_run0 0 0 1 3 (38901475142841) false = box30243_10_gram33_left := by decide +kernel

private def box30243_10_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_10_gram33_run0 0 0 1 3 (38901475142841) true).map Grid.toRows)
private def box30243_10_gram33_right : Option (Grid 12) := box30243_10_gram33_rightRows.map Grid.ofRows
private theorem box30243_10_gram33_right_eq : splitChild? row30243Orientation.signs box30243_10_gram33_run0 0 0 1 3 (38901475142841) true = box30243_10_gram33_right := by decide +kernel

private def box30243_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram33_left.bind (run row30243Orientation.signs 32 0x427664a5426576a465a4a56476a37483a573745376438491a6816531643154314270613064baa6b9a3943194a984a97497837483a973605391438491a68193819341963186314210b4a8508797858175a3547093978395838453745371539543914390439381934190415431803140316130))).map Grid.toRows)
private def box30243_10_gram34_run0 : Option (Grid 12) := box30243_10_gram34_run0Rows.map Grid.ofRows
private theorem box30243_10_gram34_run0_eq : (box30243_10_gram33_left.bind (run row30243Orientation.signs 32 0x427664a5426576a465a4a56476a37483a573745376438491a6816531643154314270613064baa6b9a3943194a984a97497837483a973605391438491a68193819341963186314210b4a8508797858175a3547093978395838453745371539543914390439381934190415431803140316130)) = box30243_10_gram34_run0 := by decide +kernel

private def box30243_10_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram34_run0.bind (run row30243Orientation.signs 25 0x427664a5426576a465a4a56476a37483a573745376438491a6816531643154314270613064baa6b9a3943194a984a9749783))).map Grid.toRows)
private def box30243_10_gram34_run32 : Option (Grid 12) := box30243_10_gram34_run32Rows.map Grid.ofRows
private theorem box30243_10_gram34_run32_eq : (box30243_10_gram34_run0.bind (run row30243Orientation.signs 25 0x427664a5426576a465a4a56476a37483a573745376438491a6816531643154314270613064baa6b9a3943194a984a9749783)) = box30243_10_gram34_run32 := by decide +kernel

private theorem box30243_10_gram34_run : box30243_10_gram33_left.bind (run row30243Orientation.signs 57 0x427664a5426576a465a4a56476a37483a573745376438491a6816531643154314270613064baa6b9a3943194a984a97497837483a973605391438491a68193819341963186314210b4a8508797858175a3547093978395838453745371539543914390439381934190415431803140316130) = box30243_10_gram34_run32 :=
  run_from_eq row30243Orientation.signs 32 25 0x427664a5426576a465a4a56476a37483a573745376438491a6816531643154314270613064baa6b9a3943194a984a97497837483a973605391438491a68193819341963186314210b4a8508797858175a3547093978395838453745371539543914390439381934190415431803140316130 box30243_10_gram34_run0_eq (box30243_10_gram34_run32_eq)

def box30243_10_gram34 : Tree 12 := .close 57 0x427664a5426576a465a4a56476a37483a573745376438491a6816531643154314270613064baa6b9a3943194a984a97497837483a973605391438491a68193819341963186314210b4a8508797858175a3547093978395838453745371539543914390439381934190415431803140316130
private theorem box30243_10_gram34_checked : box30243_10_gram34.checkToFrom row30243Orientation.signs (fun _ => false) box30243_10_gram33_left = true :=
  Tree.checkToFrom_close_eq box30243_10_gram34_run (by decide +kernel)

private def box30243_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram33_right.bind (run row30243Orientation.signs 32 0xa097a9b6967370637653904360529781a6819381a0416531903150316130a6b9a9b68175a174967386537653745371536053764391435043a681938165316431543140316130))).map Grid.toRows)
private def box30243_10_gram35_run0 : Option (Grid 12) := box30243_10_gram35_run0Rows.map Grid.ofRows
private theorem box30243_10_gram35_run0_eq : (box30243_10_gram33_right.bind (run row30243Orientation.signs 32 0xa097a9b6967370637653904360529781a6819381a0416531903150316130a6b9a9b68175a174967386537653745371536053764391435043a681938165316431543140316130)) = box30243_10_gram35_run0 := by decide +kernel

private def box30243_10_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram35_run0.bind (run row30243Orientation.signs 3 0xa097a9b69673))).map Grid.toRows)
private def box30243_10_gram35_run32 : Option (Grid 12) := box30243_10_gram35_run32Rows.map Grid.ofRows
private theorem box30243_10_gram35_run32_eq : (box30243_10_gram35_run0.bind (run row30243Orientation.signs 3 0xa097a9b69673)) = box30243_10_gram35_run32 := by decide +kernel

private theorem box30243_10_gram35_run : box30243_10_gram33_right.bind (run row30243Orientation.signs 35 0xa097a9b6967370637653904360529781a6819381a0416531903150316130a6b9a9b68175a174967386537653745371536053764391435043a681938165316431543140316130) = box30243_10_gram35_run32 :=
  run_from_eq row30243Orientation.signs 32 3 0xa097a9b6967370637653904360529781a6819381a0416531903150316130a6b9a9b68175a174967386537653745371536053764391435043a681938165316431543140316130 box30243_10_gram35_run0_eq (box30243_10_gram35_run32_eq)

def box30243_10_gram35 : Tree 12 := .close 35 0xa097a9b6967370637653904360529781a6819381a0416531903150316130a6b9a9b68175a174967386537653745371536053764391435043a681938165316431543140316130
private theorem box30243_10_gram35_checked : box30243_10_gram35.checkToFrom row30243Orientation.signs (fun _ => false) box30243_10_gram33_right = true :=
  Tree.checkToFrom_close_eq box30243_10_gram35_run (by decide +kernel)

def box30243_10_gram33 : Tree 12 := .split 11 0x9143a981938191439381a574a1747453914354316430 1 3 (38901475142841) box30243_10_gram34 box30243_10_gram35
private theorem box30243_10_gram33_checked : box30243_10_gram33.checkToFrom row30243Orientation.signs (fun _ => false) box30243_10_gram32_left = true :=
  Tree.checkToFrom_split_eq box30243_10_gram33_run box30243_10_gram33_left_eq box30243_10_gram33_right_eq box30243_10_gram34_checked box30243_10_gram35_checked

private def box30243_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram32_right.bind (run row30243Orientation.signs 32 0x613061b9b1a8b19891a7a197a9b6978581753194958360839673867376537153954391438043a6817681938193418631653154316130a6b9a9b6817531949673715361536053764391435043a981a68193819341963186316431543140316130978593853194a17495837483845374536053954391435043849193819341543140316430))).map Grid.toRows)
private def box30243_10_gram36_run0 : Option (Grid 12) := box30243_10_gram36_run0Rows.map Grid.ofRows
private theorem box30243_10_gram36_run0_eq : (box30243_10_gram32_right.bind (run row30243Orientation.signs 32 0x613061b9b1a8b19891a7a197a9b6978581753194958360839673867376537153954391438043a6817681938193418631653154316130a6b9a9b6817531949673715361536053764391435043a981a68193819341963186316431543140316130978593853194a17495837483845374536053954391435043849193819341543140316430)) = box30243_10_gram36_run0 := by decide +kernel

private def box30243_10_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram36_run0.bind (run row30243Orientation.signs 32 0x613061b9b1a8b19891a7a197a9b6978581753194958360839673867376537153954391438043a6817681938193418631653154316130a6b9a9b681753194967371536153))).map Grid.toRows)
private def box30243_10_gram36_run32 : Option (Grid 12) := box30243_10_gram36_run32Rows.map Grid.ofRows
private theorem box30243_10_gram36_run32_eq : (box30243_10_gram36_run0.bind (run row30243Orientation.signs 32 0x613061b9b1a8b19891a7a197a9b6978581753194958360839673867376537153954391438043a6817681938193418631653154316130a6b9a9b681753194967371536153)) = box30243_10_gram36_run32 := by decide +kernel

private def box30243_10_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram36_run32.bind (run row30243Orientation.signs 2 0x613061b9))).map Grid.toRows)
private def box30243_10_gram36_run64 : Option (Grid 12) := box30243_10_gram36_run64Rows.map Grid.ofRows
private theorem box30243_10_gram36_run64_eq : (box30243_10_gram36_run32.bind (run row30243Orientation.signs 2 0x613061b9)) = box30243_10_gram36_run64 := by decide +kernel

private theorem box30243_10_gram36_run : box30243_10_gram32_right.bind (run row30243Orientation.signs 66 0x613061b9b1a8b19891a7a197a9b6978581753194958360839673867376537153954391438043a6817681938193418631653154316130a6b9a9b6817531949673715361536053764391435043a981a68193819341963186316431543140316130978593853194a17495837483845374536053954391435043849193819341543140316430) = box30243_10_gram36_run64 :=
  run_from_eq row30243Orientation.signs 32 34 0x613061b9b1a8b19891a7a197a9b6978581753194958360839673867376537153954391438043a6817681938193418631653154316130a6b9a9b6817531949673715361536053764391435043a981a68193819341963186316431543140316130978593853194a17495837483845374536053954391435043849193819341543140316430 box30243_10_gram36_run0_eq (run_from_eq row30243Orientation.signs 32 2 0x613061b9b1a8b19891a7a197a9b6978581753194958360839673867376537153954391438043a6817681938193418631653154316130a6b9a9b681753194967371536153 box30243_10_gram36_run32_eq (box30243_10_gram36_run64_eq))

def box30243_10_gram36 : Tree 12 := .close 66 0x613061b9b1a8b19891a7a197a9b6978581753194958360839673867376537153954391438043a6817681938193418631653154316130a6b9a9b6817531949673715361536053764391435043a981a68193819341963186316431543140316130978593853194a17495837483845374536053954391435043849193819341543140316430
private theorem box30243_10_gram36_checked : box30243_10_gram36.checkToFrom row30243Orientation.signs (fun _ => false) box30243_10_gram32_right = true :=
  Tree.checkToFrom_close_eq box30243_10_gram36_run (by decide +kernel)

def box30243_10_gram32 : Tree 12 := .split 18 0x914393819143938191439381914393819143938191432170817593848453715354314031 3 4 (82862537261286) box30243_10_gram33 box30243_10_gram36
private theorem box30243_10_gram32_checked : box30243_10_gram32.checkToFrom row30243Orientation.signs (fun _ => false) box30243_10_gram31_left = true :=
  Tree.checkToFrom_split_eq box30243_10_gram32_run box30243_10_gram32_left_eq box30243_10_gram32_right_eq box30243_10_gram33_checked box30243_10_gram36_checked

private def box30243_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram31_right.bind (run row30243Orientation.signs 32 0xa087a8b6b896a681968196baa6b9a9b6a186914396819381a97096baa6b9a9b6967391439043907296819381a9707285914390439072a681938192708270a186a086728591439043a68193819285954391439381827082658673706376539143768193816081a041653180316130a1868175918484537153615360535043543140316130))).map Grid.toRows)
private def box30243_10_gram37_run0 : Option (Grid 12) := box30243_10_gram37_run0Rows.map Grid.ofRows
private theorem box30243_10_gram37_run0_eq : (box30243_10_gram31_right.bind (run row30243Orientation.signs 32 0xa087a8b6b896a681968196baa6b9a9b6a186914396819381a97096baa6b9a9b6967391439043907296819381a9707285914390439072a681938192708270a186a086728591439043a68193819285954391439381827082658673706376539143768193816081a041653180316130a1868175918484537153615360535043543140316130)) = box30243_10_gram37_run0 := by decide +kernel

private def box30243_10_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram37_run0.bind (run row30243Orientation.signs 32 0xa087a8b6b896a681968196baa6b9a9b6a186914396819381a97096baa6b9a9b6967391439043907296819381a9707285914390439072a681938192708270a186a0867285))).map Grid.toRows)
private def box30243_10_gram37_run32 : Option (Grid 12) := box30243_10_gram37_run32Rows.map Grid.ofRows
private theorem box30243_10_gram37_run32_eq : (box30243_10_gram37_run0.bind (run row30243Orientation.signs 32 0xa087a8b6b896a681968196baa6b9a9b6a186914396819381a97096baa6b9a9b6967391439043907296819381a9707285914390439072a681938192708270a186a0867285)) = box30243_10_gram37_run32 := by decide +kernel

private def box30243_10_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram37_run32.bind (run row30243Orientation.signs 2 0xa087a8b6))).map Grid.toRows)
private def box30243_10_gram37_run64 : Option (Grid 12) := box30243_10_gram37_run64Rows.map Grid.ofRows
private theorem box30243_10_gram37_run64_eq : (box30243_10_gram37_run32.bind (run row30243Orientation.signs 2 0xa087a8b6)) = box30243_10_gram37_run64 := by decide +kernel

private theorem box30243_10_gram37_run : box30243_10_gram31_right.bind (run row30243Orientation.signs 66 0xa087a8b6b896a681968196baa6b9a9b6a186914396819381a97096baa6b9a9b6967391439043907296819381a9707285914390439072a681938192708270a186a086728591439043a68193819285954391439381827082658673706376539143768193816081a041653180316130a1868175918484537153615360535043543140316130) = box30243_10_gram37_run64 :=
  run_from_eq row30243Orientation.signs 32 34 0xa087a8b6b896a681968196baa6b9a9b6a186914396819381a97096baa6b9a9b6967391439043907296819381a9707285914390439072a681938192708270a186a086728591439043a68193819285954391439381827082658673706376539143768193816081a041653180316130a1868175918484537153615360535043543140316130 box30243_10_gram37_run0_eq (run_from_eq row30243Orientation.signs 32 2 0xa087a8b6b896a681968196baa6b9a9b6a186914396819381a97096baa6b9a9b6967391439043907296819381a9707285914390439072a681938192708270a186a0867285 box30243_10_gram37_run32_eq (box30243_10_gram37_run64_eq))

def box30243_10_gram37 : Tree 12 := .close 66 0xa087a8b6b896a681968196baa6b9a9b6a186914396819381a97096baa6b9a9b6967391439043907296819381a9707285914390439072a681938192708270a186a086728591439043a68193819285954391439381827082658673706376539143768193816081a041653180316130a1868175918484537153615360535043543140316130
private theorem box30243_10_gram37_checked : box30243_10_gram37.checkToFrom row30243Orientation.signs (fun _ => false) box30243_10_gram31_right = true :=
  Tree.checkToFrom_close_eq box30243_10_gram37_run (by decide +kernel)

def box30243_10_gram31 : Tree 12 := .split 1 0x5483 1 3 (53397231421433) box30243_10_gram32 box30243_10_gram37
private theorem box30243_10_gram31_checked : box30243_10_gram31.checkToFrom row30243Orientation.signs (fun _ => false) box30243_10_gram30_left = true :=
  Tree.checkToFrom_split_eq box30243_10_gram31_run box30243_10_gram31_left_eq box30243_10_gram31_right_eq box30243_10_gram32_checked box30243_10_gram37_checked

private def box30243_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram30_right.bind (run row30243Orientation.signs 1 0x6453))).map Grid.toRows)
private def box30243_10_gram38_run0 : Option (Grid 12) := box30243_10_gram38_run0Rows.map Grid.ofRows
private theorem box30243_10_gram38_run0_eq : (box30243_10_gram30_right.bind (run row30243Orientation.signs 1 0x6453)) = box30243_10_gram38_run0 := by decide +kernel

private theorem box30243_10_gram38_run : box30243_10_gram30_right.bind (run row30243Orientation.signs 1 0x6453) = box30243_10_gram38_run0 :=
  box30243_10_gram38_run0_eq

private def box30243_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_10_gram38_run0 0 0 1 3 (53397231421433) false).map Grid.toRows)
private def box30243_10_gram38_left : Option (Grid 12) := box30243_10_gram38_leftRows.map Grid.ofRows
private theorem box30243_10_gram38_left_eq : splitChild? row30243Orientation.signs box30243_10_gram38_run0 0 0 1 3 (53397231421433) false = box30243_10_gram38_left := by decide +kernel

private def box30243_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_10_gram38_run0 0 0 1 3 (53397231421433) true).map Grid.toRows)
private def box30243_10_gram38_right : Option (Grid 12) := box30243_10_gram38_rightRows.map Grid.ofRows
private theorem box30243_10_gram38_right_eq : splitChild? row30243Orientation.signs box30243_10_gram38_run0 0 0 1 3 (53397231421433) true = box30243_10_gram38_right := by decide +kernel

private def box30243_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram38_left.bind (run row30243Orientation.signs 21 0x934191759583715391439381934131949143938193419174745391439381543181759184715354818431))).map Grid.toRows)
private def box30243_10_gram39_run0 : Option (Grid 12) := box30243_10_gram39_run0Rows.map Grid.ofRows
private theorem box30243_10_gram39_run0_eq : (box30243_10_gram38_left.bind (run row30243Orientation.signs 21 0x934191759583715391439381934131949143938193419174745391439381543181759184715354818431)) = box30243_10_gram39_run0 := by decide +kernel

private theorem box30243_10_gram39_run : box30243_10_gram38_left.bind (run row30243Orientation.signs 21 0x934191759583715391439381934131949143938193419174745391439381543181759184715354818431) = box30243_10_gram39_run0 :=
  box30243_10_gram39_run0_eq

def box30243_10_gram39 : Tree 12 := .close 21 0x934191759583715391439381934131949143938193419174745391439381543181759184715354818431
private theorem box30243_10_gram39_checked : box30243_10_gram39.checkToFrom row30243Orientation.signs (fun _ => false) box30243_10_gram38_left = true :=
  Tree.checkToFrom_close_eq box30243_10_gram39_run (by decide +kernel)

private def box30243_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram38_right.bind (run row30243Orientation.signs 32 0x91439072938193419031728591439381934191439381934191439381934192708270a0867285b1a49143a6819381a081908193418270a186a08672859143938193416031827092109174907486737063765374539043a6817681938160815461653164318031643061308175826591846083865371536153904165318431803140316130))).map Grid.toRows)
private def box30243_10_gram40_run0 : Option (Grid 12) := box30243_10_gram40_run0Rows.map Grid.ofRows
private theorem box30243_10_gram40_run0_eq : (box30243_10_gram38_right.bind (run row30243Orientation.signs 32 0x91439072938193419031728591439381934191439381934191439381934192708270a0867285b1a49143a6819381a081908193418270a186a08672859143938193416031827092109174907486737063765374539043a6817681938160815461653164318031643061308175826591846083865371536153904165318431803140316130)) = box30243_10_gram40_run0 := by decide +kernel

private def box30243_10_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram40_run0.bind (run row30243Orientation.signs 32 0x91439072938193419031728591439381934191439381934191439381934192708270a0867285b1a49143a6819381a081908193418270a186a08672859143938193416031))).map Grid.toRows)
private def box30243_10_gram40_run32 : Option (Grid 12) := box30243_10_gram40_run32Rows.map Grid.ofRows
private theorem box30243_10_gram40_run32_eq : (box30243_10_gram40_run0.bind (run row30243Orientation.signs 32 0x91439072938193419031728591439381934191439381934191439381934192708270a0867285b1a49143a6819381a081908193418270a186a08672859143938193416031)) = box30243_10_gram40_run32 := by decide +kernel

private def box30243_10_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram40_run32.bind (run row30243Orientation.signs 2 0x91439072))).map Grid.toRows)
private def box30243_10_gram40_run64 : Option (Grid 12) := box30243_10_gram40_run64Rows.map Grid.ofRows
private theorem box30243_10_gram40_run64_eq : (box30243_10_gram40_run32.bind (run row30243Orientation.signs 2 0x91439072)) = box30243_10_gram40_run64 := by decide +kernel

private theorem box30243_10_gram40_run : box30243_10_gram38_right.bind (run row30243Orientation.signs 66 0x91439072938193419031728591439381934191439381934191439381934192708270a0867285b1a49143a6819381a081908193418270a186a08672859143938193416031827092109174907486737063765374539043a6817681938160815461653164318031643061308175826591846083865371536153904165318431803140316130) = box30243_10_gram40_run64 :=
  run_from_eq row30243Orientation.signs 32 34 0x91439072938193419031728591439381934191439381934191439381934192708270a0867285b1a49143a6819381a081908193418270a186a08672859143938193416031827092109174907486737063765374539043a6817681938160815461653164318031643061308175826591846083865371536153904165318431803140316130 box30243_10_gram40_run0_eq (run_from_eq row30243Orientation.signs 32 2 0x91439072938193419031728591439381934191439381934191439381934192708270a0867285b1a49143a6819381a081908193418270a186a08672859143938193416031 box30243_10_gram40_run32_eq (box30243_10_gram40_run64_eq))

private def box30243_10_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_10_gram40_run64 0 0 3 4 (118573720362282) false).map Grid.toRows)
private def box30243_10_gram40_left : Option (Grid 12) := box30243_10_gram40_leftRows.map Grid.ofRows
private theorem box30243_10_gram40_left_eq : splitChild? row30243Orientation.signs box30243_10_gram40_run64 0 0 3 4 (118573720362282) false = box30243_10_gram40_left := by decide +kernel

private def box30243_10_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_10_gram40_run64 0 0 3 4 (118573720362282) true).map Grid.toRows)
private def box30243_10_gram40_right : Option (Grid 12) := box30243_10_gram40_rightRows.map Grid.ofRows
private theorem box30243_10_gram40_right_eq : splitChild? row30243Orientation.signs box30243_10_gram40_run64 0 0 3 4 (118573720362282) true = box30243_10_gram40_right := by decide +kernel

private def box30243_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram40_left.bind (run row30243Orientation.signs 21 0xb8969681b86196baa6b986b9b198a9b6b1a4914396819381b8619341a970b4a8b19491439043a0414031))).map Grid.toRows)
private def box30243_10_gram41_run0 : Option (Grid 12) := box30243_10_gram41_run0Rows.map Grid.ofRows
private theorem box30243_10_gram41_run0_eq : (box30243_10_gram40_left.bind (run row30243Orientation.signs 21 0xb8969681b86196baa6b986b9b198a9b6b1a4914396819381b8619341a970b4a8b19491439043a0414031)) = box30243_10_gram41_run0 := by decide +kernel

private theorem box30243_10_gram41_run : box30243_10_gram40_left.bind (run row30243Orientation.signs 21 0xb8969681b86196baa6b986b9b198a9b6b1a4914396819381b8619341a970b4a8b19491439043a0414031) = box30243_10_gram41_run0 :=
  box30243_10_gram41_run0_eq

def box30243_10_gram41 : Tree 12 := .close 21 0xb8969681b86196baa6b986b9b198a9b6b1a4914396819381b8619341a970b4a8b19491439043a0414031
private theorem box30243_10_gram41_checked : box30243_10_gram41.checkToFrom row30243Orientation.signs (fun _ => false) box30243_10_gram40_left = true :=
  Tree.checkToFrom_close_eq box30243_10_gram41_run (by decide +kernel)

private def box30243_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram40_right.bind (run row30243Orientation.signs 32 0xb19891a7a9b6b196b1869785b1a48194a174958396738453745395439681b86154619341a6b9b4a9a9b6b896b194819496738453645391439681938193415431a970))).map Grid.toRows)
private def box30243_10_gram42_run0 : Option (Grid 12) := box30243_10_gram42_run0Rows.map Grid.ofRows
private theorem box30243_10_gram42_run0_eq : (box30243_10_gram40_right.bind (run row30243Orientation.signs 32 0xb19891a7a9b6b196b1869785b1a48194a174958396738453745395439681b86154619341a6b9b4a9a9b6b896b194819496738453645391439681938193415431a970)) = box30243_10_gram42_run0 := by decide +kernel

private def box30243_10_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram42_run0.bind (run row30243Orientation.signs 1 0xb198))).map Grid.toRows)
private def box30243_10_gram42_run32 : Option (Grid 12) := box30243_10_gram42_run32Rows.map Grid.ofRows
private theorem box30243_10_gram42_run32_eq : (box30243_10_gram42_run0.bind (run row30243Orientation.signs 1 0xb198)) = box30243_10_gram42_run32 := by decide +kernel

private theorem box30243_10_gram42_run : box30243_10_gram40_right.bind (run row30243Orientation.signs 33 0xb19891a7a9b6b196b1869785b1a48194a174958396738453745395439681b86154619341a6b9b4a9a9b6b896b194819496738453645391439681938193415431a970) = box30243_10_gram42_run32 :=
  run_from_eq row30243Orientation.signs 32 1 0xb19891a7a9b6b196b1869785b1a48194a174958396738453745395439681b86154619341a6b9b4a9a9b6b896b194819496738453645391439681938193415431a970 box30243_10_gram42_run0_eq (box30243_10_gram42_run32_eq)

def box30243_10_gram42 : Tree 12 := .close 33 0xb19891a7a9b6b196b1869785b1a48194a174958396738453745395439681b86154619341a6b9b4a9a9b6b896b194819496738453645391439681938193415431a970
private theorem box30243_10_gram42_checked : box30243_10_gram42.checkToFrom row30243Orientation.signs (fun _ => false) box30243_10_gram40_right = true :=
  Tree.checkToFrom_close_eq box30243_10_gram42_run (by decide +kernel)

def box30243_10_gram40 : Tree 12 := .split 66 0x91439072938193419031728591439381934191439381934191439381934192708270a0867285b1a49143a6819381a081908193418270a186a08672859143938193416031827092109174907486737063765374539043a6817681938160815461653164318031643061308175826591846083865371536153904165318431803140316130 3 4 (118573720362282) box30243_10_gram41 box30243_10_gram42
private theorem box30243_10_gram40_checked : box30243_10_gram40.checkToFrom row30243Orientation.signs (fun _ => false) box30243_10_gram38_right = true :=
  Tree.checkToFrom_split_eq box30243_10_gram40_run box30243_10_gram40_left_eq box30243_10_gram40_right_eq box30243_10_gram41_checked box30243_10_gram42_checked

def box30243_10_gram38 : Tree 12 := .split 1 0x6453 1 3 (53397231421433) box30243_10_gram39 box30243_10_gram40
private theorem box30243_10_gram38_checked : box30243_10_gram38.checkToFrom row30243Orientation.signs (fun _ => false) box30243_10_gram30_right = true :=
  Tree.checkToFrom_split_eq box30243_10_gram38_run box30243_10_gram38_left_eq box30243_10_gram38_right_eq box30243_10_gram39_checked box30243_10_gram40_checked

def box30243_10_gram30 : Tree 12 := .split 1 0x7183 3 4 (100718128811784) box30243_10_gram31 box30243_10_gram38
private theorem box30243_10_gram30_checked : box30243_10_gram30.checkToFrom row30243Orientation.signs (fun _ => false) box30243_10_gram29_left = true :=
  Tree.checkToFrom_split_eq box30243_10_gram30_run box30243_10_gram30_left_eq box30243_10_gram30_right_eq box30243_10_gram31_checked box30243_10_gram38_checked

private def box30243_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram29_right.bind (run row30243Orientation.signs 7 0x6130316561536032653161303210))).map Grid.toRows)
private def box30243_10_gram43_run0 : Option (Grid 12) := box30243_10_gram43_run0Rows.map Grid.ofRows
private theorem box30243_10_gram43_run0_eq : (box30243_10_gram29_right.bind (run row30243Orientation.signs 7 0x6130316561536032653161303210)) = box30243_10_gram43_run0 := by decide +kernel

private theorem box30243_10_gram43_run : box30243_10_gram29_right.bind (run row30243Orientation.signs 7 0x6130316561536032653161303210) = box30243_10_gram43_run0 :=
  box30243_10_gram43_run0_eq

def box30243_10_gram43 : Tree 12 := .close 7 0x6130316561536032653161303210
private theorem box30243_10_gram43_checked : box30243_10_gram43.checkToFrom row30243Orientation.signs (fun _ => false) box30243_10_gram29_right = true :=
  Tree.checkToFrom_close_eq box30243_10_gram43_run (by decide +kernel)

def box30243_10_gram29 : Tree 12 := .split 0 0x0 1 3 (82388743978617) box30243_10_gram30 box30243_10_gram43
private theorem box30243_10_gram29_checked : box30243_10_gram29.checkToFrom row30243Orientation.signs (fun _ => false) box30243_10_gram28_left = true :=
  Tree.checkToFrom_split_eq box30243_10_gram29_run box30243_10_gram29_left_eq box30243_10_gram29_right_eq box30243_10_gram30_checked box30243_10_gram43_checked

private theorem box30243_10_gram44_run : box30243_10_gram28_right.bind (run row30243Orientation.signs 0 0x0) = box30243_10_gram28_right :=
  run_from_zero row30243Orientation.signs 0 box30243_10_gram28_right

private def box30243_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_10_gram28_right 0 0 1 3 (82388743978617) false).map Grid.toRows)
private def box30243_10_gram44_left : Option (Grid 12) := box30243_10_gram44_leftRows.map Grid.ofRows
private theorem box30243_10_gram44_left_eq : splitChild? row30243Orientation.signs box30243_10_gram28_right 0 0 1 3 (82388743978617) false = box30243_10_gram44_left := by decide +kernel

private def box30243_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_10_gram28_right 0 0 1 3 (82388743978617) true).map Grid.toRows)
private def box30243_10_gram44_right : Option (Grid 12) := box30243_10_gram44_rightRows.map Grid.ofRows
private theorem box30243_10_gram44_right_eq : splitChild? row30243Orientation.signs box30243_10_gram28_right 0 0 1 3 (82388743978617) true = box30243_10_gram44_right := by decide +kernel

private def box30243_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram44_left.bind (run row30243Orientation.signs 1 0x7183))).map Grid.toRows)
private def box30243_10_gram45_run0 : Option (Grid 12) := box30243_10_gram45_run0Rows.map Grid.ofRows
private theorem box30243_10_gram45_run0_eq : (box30243_10_gram44_left.bind (run row30243Orientation.signs 1 0x7183)) = box30243_10_gram45_run0 := by decide +kernel

private theorem box30243_10_gram45_run : box30243_10_gram44_left.bind (run row30243Orientation.signs 1 0x7183) = box30243_10_gram45_run0 :=
  box30243_10_gram45_run0_eq

private def box30243_10_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_10_gram45_run0 0 0 3 4 (172140495013777) false).map Grid.toRows)
private def box30243_10_gram45_left : Option (Grid 12) := box30243_10_gram45_leftRows.map Grid.ofRows
private theorem box30243_10_gram45_left_eq : splitChild? row30243Orientation.signs box30243_10_gram45_run0 0 0 3 4 (172140495013777) false = box30243_10_gram45_left := by decide +kernel

private def box30243_10_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_10_gram45_run0 0 0 3 4 (172140495013777) true).map Grid.toRows)
private def box30243_10_gram45_right : Option (Grid 12) := box30243_10_gram45_rightRows.map Grid.ofRows
private theorem box30243_10_gram45_right_eq : splitChild? row30243Orientation.signs box30243_10_gram45_run0 0 0 3 4 (172140495013777) true = box30243_10_gram45_right := by decide +kernel

private def box30243_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram45_left.bind (run row30243Orientation.signs 1 0x9184))).map Grid.toRows)
private def box30243_10_gram46_run0 : Option (Grid 12) := box30243_10_gram46_run0Rows.map Grid.ofRows
private theorem box30243_10_gram46_run0_eq : (box30243_10_gram45_left.bind (run row30243Orientation.signs 1 0x9184)) = box30243_10_gram46_run0 := by decide +kernel

private theorem box30243_10_gram46_run : box30243_10_gram45_left.bind (run row30243Orientation.signs 1 0x9184) = box30243_10_gram46_run0 :=
  box30243_10_gram46_run0_eq

private def box30243_10_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_10_gram46_run0 0 0 1 3 (53397231421433) false).map Grid.toRows)
private def box30243_10_gram46_left : Option (Grid 12) := box30243_10_gram46_leftRows.map Grid.ofRows
private theorem box30243_10_gram46_left_eq : splitChild? row30243Orientation.signs box30243_10_gram46_run0 0 0 1 3 (53397231421433) false = box30243_10_gram46_left := by decide +kernel

private def box30243_10_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_10_gram46_run0 0 0 1 3 (53397231421433) true).map Grid.toRows)
private def box30243_10_gram46_right : Option (Grid 12) := box30243_10_gram46_rightRows.map Grid.ofRows
private theorem box30243_10_gram46_right_eq : splitChild? row30243Orientation.signs box30243_10_gram46_run0 0 0 1 3 (53397231421433) true = box30243_10_gram46_right := by decide +kernel

private def box30243_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram46_left.bind (run row30243Orientation.signs 6 0x319491839381934181757153))).map Grid.toRows)
private def box30243_10_gram47_run0 : Option (Grid 12) := box30243_10_gram47_run0Rows.map Grid.ofRows
private theorem box30243_10_gram47_run0_eq : (box30243_10_gram46_left.bind (run row30243Orientation.signs 6 0x319491839381934181757153)) = box30243_10_gram47_run0 := by decide +kernel

private theorem box30243_10_gram47_run : box30243_10_gram46_left.bind (run row30243Orientation.signs 6 0x319491839381934181757153) = box30243_10_gram47_run0 :=
  box30243_10_gram47_run0_eq

def box30243_10_gram47 : Tree 12 := .close 6 0x319491839381934181757153
private theorem box30243_10_gram47_checked : box30243_10_gram47.checkToFrom row30243Orientation.signs (fun _ => false) box30243_10_gram46_left = true :=
  Tree.checkToFrom_close_eq box30243_10_gram47_run (by decide +kernel)

private def box30243_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram46_right.bind (run row30243Orientation.signs 9 0x319491839381934181759174748371538431))).map Grid.toRows)
private def box30243_10_gram48_run0 : Option (Grid 12) := box30243_10_gram48_run0Rows.map Grid.ofRows
private theorem box30243_10_gram48_run0_eq : (box30243_10_gram46_right.bind (run row30243Orientation.signs 9 0x319491839381934181759174748371538431)) = box30243_10_gram48_run0 := by decide +kernel

private theorem box30243_10_gram48_run : box30243_10_gram46_right.bind (run row30243Orientation.signs 9 0x319491839381934181759174748371538431) = box30243_10_gram48_run0 :=
  box30243_10_gram48_run0_eq

def box30243_10_gram48 : Tree 12 := .close 9 0x319491839381934181759174748371538431
private theorem box30243_10_gram48_checked : box30243_10_gram48.checkToFrom row30243Orientation.signs (fun _ => false) box30243_10_gram46_right = true :=
  Tree.checkToFrom_close_eq box30243_10_gram48_run (by decide +kernel)

def box30243_10_gram46 : Tree 12 := .split 1 0x9184 1 3 (53397231421433) box30243_10_gram47 box30243_10_gram48
private theorem box30243_10_gram46_checked : box30243_10_gram46.checkToFrom row30243Orientation.signs (fun _ => false) box30243_10_gram45_left = true :=
  Tree.checkToFrom_split_eq box30243_10_gram46_run box30243_10_gram46_left_eq box30243_10_gram46_right_eq box30243_10_gram47_checked box30243_10_gram48_checked

private def box30243_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram45_right.bind (run row30243Orientation.signs 1 0x7043))).map Grid.toRows)
private def box30243_10_gram49_run0 : Option (Grid 12) := box30243_10_gram49_run0Rows.map Grid.ofRows
private theorem box30243_10_gram49_run0_eq : (box30243_10_gram45_right.bind (run row30243Orientation.signs 1 0x7043)) = box30243_10_gram49_run0 := by decide +kernel

private theorem box30243_10_gram49_run : box30243_10_gram45_right.bind (run row30243Orientation.signs 1 0x7043) = box30243_10_gram49_run0 :=
  box30243_10_gram49_run0_eq

def box30243_10_gram49 : Tree 12 := .close 1 0x7043
private theorem box30243_10_gram49_checked : box30243_10_gram49.checkToFrom row30243Orientation.signs (fun _ => false) box30243_10_gram45_right = true :=
  Tree.checkToFrom_close_eq box30243_10_gram49_run (by decide +kernel)

def box30243_10_gram45 : Tree 12 := .split 1 0x7183 3 4 (172140495013777) box30243_10_gram46 box30243_10_gram49
private theorem box30243_10_gram45_checked : box30243_10_gram45.checkToFrom row30243Orientation.signs (fun _ => false) box30243_10_gram44_left = true :=
  Tree.checkToFrom_split_eq box30243_10_gram45_run box30243_10_gram45_left_eq box30243_10_gram45_right_eq box30243_10_gram46_checked box30243_10_gram49_checked

private def box30243_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram44_right.bind (run row30243Orientation.signs 7 0x6130316561536032653161303210))).map Grid.toRows)
private def box30243_10_gram50_run0 : Option (Grid 12) := box30243_10_gram50_run0Rows.map Grid.ofRows
private theorem box30243_10_gram50_run0_eq : (box30243_10_gram44_right.bind (run row30243Orientation.signs 7 0x6130316561536032653161303210)) = box30243_10_gram50_run0 := by decide +kernel

private theorem box30243_10_gram50_run : box30243_10_gram44_right.bind (run row30243Orientation.signs 7 0x6130316561536032653161303210) = box30243_10_gram50_run0 :=
  box30243_10_gram50_run0_eq

def box30243_10_gram50 : Tree 12 := .close 7 0x6130316561536032653161303210
private theorem box30243_10_gram50_checked : box30243_10_gram50.checkToFrom row30243Orientation.signs (fun _ => false) box30243_10_gram44_right = true :=
  Tree.checkToFrom_close_eq box30243_10_gram50_run (by decide +kernel)

def box30243_10_gram44 : Tree 12 := .split 0 0x0 1 3 (82388743978617) box30243_10_gram45 box30243_10_gram50
private theorem box30243_10_gram44_checked : box30243_10_gram44.checkToFrom row30243Orientation.signs (fun _ => false) box30243_10_gram28_right = true :=
  Tree.checkToFrom_split_eq box30243_10_gram44_run box30243_10_gram44_left_eq box30243_10_gram44_right_eq box30243_10_gram45_checked box30243_10_gram50_checked

def box30243_10_gram28 : Tree 12 := .split 0 0x0 3 4 (136429311912781) box30243_10_gram29 box30243_10_gram44
theorem box30243_10_gram28_checked : box30243_10_gram28.checkToFrom row30243Orientation.signs (fun _ => false) box30243_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box30243_10_gram28_run box30243_10_gram28_left_eq box30243_10_gram28_right_eq box30243_10_gram29_checked box30243_10_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
