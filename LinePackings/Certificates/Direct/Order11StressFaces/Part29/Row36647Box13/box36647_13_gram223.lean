module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

/-! # Gram checks for row 36647 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_13_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram175_right.bind (run row36647Orientation.signs 7 0x425121a661546194915442a69564))).map Grid.toRows)
private def box36647_13_gram223_run0 : Option (Grid 11) := box36647_13_gram223_run0Rows.map Grid.ofRows
private theorem box36647_13_gram223_run0_eq : (box36647_13_gram175_right.bind (run row36647Orientation.signs 7 0x425121a661546194915442a69564)) = box36647_13_gram223_run0 := by decide +kernel

private theorem box36647_13_gram223_run : box36647_13_gram175_right.bind (run row36647Orientation.signs 7 0x425121a661546194915442a69564) = box36647_13_gram223_run0 :=
  box36647_13_gram223_run0_eq

private def box36647_13_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram223_run0 0 0 5 6 (76457783358413) false).map Grid.toRows)
private def box36647_13_gram223_left : Option (Grid 11) := box36647_13_gram223_leftRows.map Grid.ofRows
private theorem box36647_13_gram223_left_eq : splitChild? row36647Orientation.signs box36647_13_gram223_run0 0 0 5 6 (76457783358413) false = box36647_13_gram223_left := by decide +kernel

private def box36647_13_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram223_run0 0 0 5 6 (76457783358413) true).map Grid.toRows)
private def box36647_13_gram223_right : Option (Grid 11) := box36647_13_gram223_rightRows.map Grid.ofRows
private theorem box36647_13_gram223_right_eq : splitChild? row36647Orientation.signs box36647_13_gram223_run0 0 0 5 6 (76457783358413) true = box36647_13_gram223_right := by decide +kernel

private def box36647_13_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram223_left.bind (run row36647Orientation.signs 3 0xa26542656152))).map Grid.toRows)
private def box36647_13_gram224_run0 : Option (Grid 11) := box36647_13_gram224_run0Rows.map Grid.ofRows
private theorem box36647_13_gram224_run0_eq : (box36647_13_gram223_left.bind (run row36647Orientation.signs 3 0xa26542656152)) = box36647_13_gram224_run0 := by decide +kernel

private theorem box36647_13_gram224_run : box36647_13_gram223_left.bind (run row36647Orientation.signs 3 0xa26542656152) = box36647_13_gram224_run0 :=
  box36647_13_gram224_run0_eq

private def box36647_13_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram224_run0 0 0 4 6 (-163102426405526) false).map Grid.toRows)
private def box36647_13_gram224_left : Option (Grid 11) := box36647_13_gram224_leftRows.map Grid.ofRows
private theorem box36647_13_gram224_left_eq : splitChild? row36647Orientation.signs box36647_13_gram224_run0 0 0 4 6 (-163102426405526) false = box36647_13_gram224_left := by decide +kernel

private def box36647_13_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram224_run0 0 0 4 6 (-163102426405526) true).map Grid.toRows)
private def box36647_13_gram224_right : Option (Grid 11) := box36647_13_gram224_rightRows.map Grid.ofRows
private theorem box36647_13_gram224_right_eq : splitChild? row36647Orientation.signs box36647_13_gram224_run0 0 0 4 6 (-163102426405526) true = box36647_13_gram224_right := by decide +kernel

private def box36647_13_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram224_left.bind (run row36647Orientation.signs 5 0x98649164915486949564))).map Grid.toRows)
private def box36647_13_gram225_run0 : Option (Grid 11) := box36647_13_gram225_run0Rows.map Grid.ofRows
private theorem box36647_13_gram225_run0_eq : (box36647_13_gram224_left.bind (run row36647Orientation.signs 5 0x98649164915486949564)) = box36647_13_gram225_run0 := by decide +kernel

private theorem box36647_13_gram225_run : box36647_13_gram224_left.bind (run row36647Orientation.signs 5 0x98649164915486949564) = box36647_13_gram225_run0 :=
  box36647_13_gram225_run0_eq

private def box36647_13_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram225_run0 0 0 4 5 (64079977208826) false).map Grid.toRows)
private def box36647_13_gram225_left : Option (Grid 11) := box36647_13_gram225_leftRows.map Grid.ofRows
private theorem box36647_13_gram225_left_eq : splitChild? row36647Orientation.signs box36647_13_gram225_run0 0 0 4 5 (64079977208826) false = box36647_13_gram225_left := by decide +kernel

private def box36647_13_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram225_run0 0 0 4 5 (64079977208826) true).map Grid.toRows)
private def box36647_13_gram225_right : Option (Grid 11) := box36647_13_gram225_rightRows.map Grid.ofRows
private theorem box36647_13_gram225_right_eq : splitChild? row36647Orientation.signs box36647_13_gram225_run0 0 0 4 5 (64079977208826) true = box36647_13_gram225_right := by decide +kernel

private def box36647_13_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram225_left.bind (run row36647Orientation.signs 8 0x807380929072984287429041702182a9725471547083827387927492809240529842904182a982a6a96498649264925472549154749240515021a4654265216586a4956492546154a462a4524251))).map Grid.toRows)
private def box36647_13_gram226_run0 : Option (Grid 11) := box36647_13_gram226_run0Rows.map Grid.ofRows
private theorem box36647_13_gram226_run0_eq : (box36647_13_gram225_left.bind (run row36647Orientation.signs 8 0x807380929072984287429041702182a9725471547083827387927492809240529842904182a982a6a96498649264925472549154749240515021a4654265216586a4956492546154a462a4524251)) = box36647_13_gram226_run0 := by decide +kernel

private def box36647_13_gram226_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram226_run0.bind (run row36647Orientation.signs 8 0x807380929072984287429041702182a9725471547083827387927492809240529842904182a982a6a96498649264925472549154749240515021a4654265))).map Grid.toRows)
private def box36647_13_gram226_run8 : Option (Grid 11) := box36647_13_gram226_run8Rows.map Grid.ofRows
private theorem box36647_13_gram226_run8_eq : (box36647_13_gram226_run0.bind (run row36647Orientation.signs 8 0x807380929072984287429041702182a9725471547083827387927492809240529842904182a982a6a96498649264925472549154749240515021a4654265)) = box36647_13_gram226_run8 := by decide +kernel

private def box36647_13_gram226_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram226_run8.bind (run row36647Orientation.signs 8 0x807380929072984287429041702182a9725471547083827387927492809240529842904182a982a6a96498649264))).map Grid.toRows)
private def box36647_13_gram226_run16 : Option (Grid 11) := box36647_13_gram226_run16Rows.map Grid.ofRows
private theorem box36647_13_gram226_run16_eq : (box36647_13_gram226_run8.bind (run row36647Orientation.signs 8 0x807380929072984287429041702182a9725471547083827387927492809240529842904182a982a6a96498649264)) = box36647_13_gram226_run16 := by decide +kernel

private def box36647_13_gram226_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram226_run16.bind (run row36647Orientation.signs 8 0x807380929072984287429041702182a97254715470838273879274928092))).map Grid.toRows)
private def box36647_13_gram226_run24 : Option (Grid 11) := box36647_13_gram226_run24Rows.map Grid.ofRows
private theorem box36647_13_gram226_run24_eq : (box36647_13_gram226_run16.bind (run row36647Orientation.signs 8 0x807380929072984287429041702182a97254715470838273879274928092)) = box36647_13_gram226_run24 := by decide +kernel

private def box36647_13_gram226_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram226_run24.bind (run row36647Orientation.signs 7 0x8073809290729842874290417021))).map Grid.toRows)
private def box36647_13_gram226_run32 : Option (Grid 11) := box36647_13_gram226_run32Rows.map Grid.ofRows
private theorem box36647_13_gram226_run32_eq : (box36647_13_gram226_run24.bind (run row36647Orientation.signs 7 0x8073809290729842874290417021)) = box36647_13_gram226_run32 := by decide +kernel

private theorem box36647_13_gram226_run : box36647_13_gram225_left.bind (run row36647Orientation.signs 39 0x807380929072984287429041702182a9725471547083827387927492809240529842904182a982a6a96498649264925472549154749240515021a4654265216586a4956492546154a462a4524251) = box36647_13_gram226_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x807380929072984287429041702182a9725471547083827387927492809240529842904182a982a6a96498649264925472549154749240515021a4654265216586a4956492546154a462a4524251 box36647_13_gram226_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x807380929072984287429041702182a9725471547083827387927492809240529842904182a982a6a96498649264925472549154749240515021a4654265 box36647_13_gram226_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x807380929072984287429041702182a9725471547083827387927492809240529842904182a982a6a96498649264 box36647_13_gram226_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x807380929072984287429041702182a97254715470838273879274928092 box36647_13_gram226_run24_eq (box36647_13_gram226_run32_eq))))

def box36647_13_gram226 : Tree 11 := .close 39 0x807380929072984287429041702182a9725471547083827387927492809240529842904182a982a6a96498649264925472549154749240515021a4654265216586a4956492546154a462a4524251
private theorem box36647_13_gram226_checked : box36647_13_gram226.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram225_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram226_run (by decide +kernel)

private def box36647_13_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram225_right.bind (run row36647Orientation.signs 8 0x407550747083879274928092984290a14251a05190514051502182a982a6a2654265a1652165a96495649264916492546154a4625462a45265424251))).map Grid.toRows)
private def box36647_13_gram227_run0 : Option (Grid 11) := box36647_13_gram227_run0Rows.map Grid.ofRows
private theorem box36647_13_gram227_run0_eq : (box36647_13_gram225_right.bind (run row36647Orientation.signs 8 0x407550747083879274928092984290a14251a05190514051502182a982a6a2654265a1652165a96495649264916492546154a4625462a45265424251)) = box36647_13_gram227_run0 := by decide +kernel

private def box36647_13_gram227_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram227_run0.bind (run row36647Orientation.signs 8 0x407550747083879274928092984290a14251a05190514051502182a982a6a2654265a1652165a96495649264))).map Grid.toRows)
private def box36647_13_gram227_run8 : Option (Grid 11) := box36647_13_gram227_run8Rows.map Grid.ofRows
private theorem box36647_13_gram227_run8_eq : (box36647_13_gram227_run0.bind (run row36647Orientation.signs 8 0x407550747083879274928092984290a14251a05190514051502182a982a6a2654265a1652165a96495649264)) = box36647_13_gram227_run8 := by decide +kernel

private def box36647_13_gram227_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram227_run8.bind (run row36647Orientation.signs 8 0x407550747083879274928092984290a14251a05190514051502182a9))).map Grid.toRows)
private def box36647_13_gram227_run16 : Option (Grid 11) := box36647_13_gram227_run16Rows.map Grid.ofRows
private theorem box36647_13_gram227_run16_eq : (box36647_13_gram227_run8.bind (run row36647Orientation.signs 8 0x407550747083879274928092984290a14251a05190514051502182a9)) = box36647_13_gram227_run16 := by decide +kernel

private def box36647_13_gram227_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram227_run16.bind (run row36647Orientation.signs 6 0x407550747083879274928092))).map Grid.toRows)
private def box36647_13_gram227_run24 : Option (Grid 11) := box36647_13_gram227_run24Rows.map Grid.ofRows
private theorem box36647_13_gram227_run24_eq : (box36647_13_gram227_run16.bind (run row36647Orientation.signs 6 0x407550747083879274928092)) = box36647_13_gram227_run24 := by decide +kernel

private theorem box36647_13_gram227_run : box36647_13_gram225_right.bind (run row36647Orientation.signs 30 0x407550747083879274928092984290a14251a05190514051502182a982a6a2654265a1652165a96495649264916492546154a4625462a45265424251) = box36647_13_gram227_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x407550747083879274928092984290a14251a05190514051502182a982a6a2654265a1652165a96495649264916492546154a4625462a45265424251 box36647_13_gram227_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x407550747083879274928092984290a14251a05190514051502182a982a6a2654265a1652165a96495649264 box36647_13_gram227_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x407550747083879274928092984290a14251a05190514051502182a9 box36647_13_gram227_run16_eq (box36647_13_gram227_run24_eq)))

def box36647_13_gram227 : Tree 11 := .close 30 0x407550747083879274928092984290a14251a05190514051502182a982a6a2654265a1652165a96495649264916492546154a4625462a45265424251
private theorem box36647_13_gram227_checked : box36647_13_gram227.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram225_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram227_run (by decide +kernel)

def box36647_13_gram225 : Tree 11 := .split 5 0x98649164915486949564 4 5 (64079977208826) box36647_13_gram226 box36647_13_gram227
private theorem box36647_13_gram225_checked : box36647_13_gram225.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram224_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram225_run box36647_13_gram225_left_eq box36647_13_gram225_right_eq box36647_13_gram226_checked box36647_13_gram227_checked

private def box36647_13_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram224_right.bind (run row36647Orientation.signs 8 0x5421426521656154546242516541546261526541))).map Grid.toRows)
private def box36647_13_gram228_run0 : Option (Grid 11) := box36647_13_gram228_run0Rows.map Grid.ofRows
private theorem box36647_13_gram228_run0_eq : (box36647_13_gram224_right.bind (run row36647Orientation.signs 8 0x5421426521656154546242516541546261526541)) = box36647_13_gram228_run0 := by decide +kernel

private def box36647_13_gram228_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram228_run0.bind (run row36647Orientation.signs 2 0x54214265))).map Grid.toRows)
private def box36647_13_gram228_run8 : Option (Grid 11) := box36647_13_gram228_run8Rows.map Grid.ofRows
private theorem box36647_13_gram228_run8_eq : (box36647_13_gram228_run0.bind (run row36647Orientation.signs 2 0x54214265)) = box36647_13_gram228_run8 := by decide +kernel

private theorem box36647_13_gram228_run : box36647_13_gram224_right.bind (run row36647Orientation.signs 10 0x5421426521656154546242516541546261526541) = box36647_13_gram228_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x5421426521656154546242516541546261526541 box36647_13_gram228_run0_eq (box36647_13_gram228_run8_eq)

def box36647_13_gram228 : Tree 11 := .close 10 0x5421426521656154546242516541546261526541
private theorem box36647_13_gram228_checked : box36647_13_gram228.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram224_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram228_run (by decide +kernel)

def box36647_13_gram224 : Tree 11 := .split 3 0xa26542656152 4 6 (-163102426405526) box36647_13_gram225 box36647_13_gram228
private theorem box36647_13_gram224_checked : box36647_13_gram224.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram223_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram224_run box36647_13_gram224_left_eq box36647_13_gram224_right_eq box36647_13_gram225_checked box36647_13_gram228_checked

private def box36647_13_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram223_right.bind (run row36647Orientation.signs 8 0x6521216561545462645261526541426561546152))).map Grid.toRows)
private def box36647_13_gram229_run0 : Option (Grid 11) := box36647_13_gram229_run0Rows.map Grid.ofRows
private theorem box36647_13_gram229_run0_eq : (box36647_13_gram223_right.bind (run row36647Orientation.signs 8 0x6521216561545462645261526541426561546152)) = box36647_13_gram229_run0 := by decide +kernel

private def box36647_13_gram229_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram229_run0.bind (run row36647Orientation.signs 2 0x65212165))).map Grid.toRows)
private def box36647_13_gram229_run8 : Option (Grid 11) := box36647_13_gram229_run8Rows.map Grid.ofRows
private theorem box36647_13_gram229_run8_eq : (box36647_13_gram229_run0.bind (run row36647Orientation.signs 2 0x65212165)) = box36647_13_gram229_run8 := by decide +kernel

private theorem box36647_13_gram229_run : box36647_13_gram223_right.bind (run row36647Orientation.signs 10 0x6521216561545462645261526541426561546152) = box36647_13_gram229_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x6521216561545462645261526541426561546152 box36647_13_gram229_run0_eq (box36647_13_gram229_run8_eq)

def box36647_13_gram229 : Tree 11 := .close 10 0x6521216561545462645261526541426561546152
private theorem box36647_13_gram229_checked : box36647_13_gram229.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram223_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram229_run (by decide +kernel)

def box36647_13_gram223 : Tree 11 := .split 7 0x425121a661546194915442a69564 5 6 (76457783358413) box36647_13_gram224 box36647_13_gram229
theorem box36647_13_gram223_checked : box36647_13_gram223.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram175_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram223_run box36647_13_gram223_left_eq box36647_13_gram223_right_eq box36647_13_gram224_checked box36647_13_gram229_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
