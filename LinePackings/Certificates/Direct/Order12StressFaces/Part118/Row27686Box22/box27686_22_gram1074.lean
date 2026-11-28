module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_22_gram1074_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1073_left.bind (run row27686Orientation.signs 7 0x87a1708176518173807387a175a1))).map Grid.toRows)
private def box27686_22_gram1074_run0 : Option (Grid 12) := box27686_22_gram1074_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1074_run0_eq : (box27686_22_gram1073_left.bind (run row27686Orientation.signs 7 0x87a1708176518173807387a175a1)) = box27686_22_gram1074_run0 := by decide +kernel

private theorem box27686_22_gram1074_run : box27686_22_gram1073_left.bind (run row27686Orientation.signs 7 0x87a1708176518173807387a175a1) = box27686_22_gram1074_run0 :=
  box27686_22_gram1074_run0_eq

private def box27686_22_gram1074_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1074_run0 0 0 3 7 (101378774236981) false).map Grid.toRows)
private def box27686_22_gram1074_left : Option (Grid 12) := box27686_22_gram1074_leftRows.map Grid.ofRows
private theorem box27686_22_gram1074_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1074_run0 0 0 3 7 (101378774236981) false = box27686_22_gram1074_left := by decide +kernel

private def box27686_22_gram1074_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1074_run0 0 0 3 7 (101378774236981) true).map Grid.toRows)
private def box27686_22_gram1074_right : Option (Grid 12) := box27686_22_gram1074_rightRows.map Grid.ofRows
private theorem box27686_22_gram1074_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1074_run0 0 0 3 7 (101378774236981) true = box27686_22_gram1074_right := by decide +kernel

private def box27686_22_gram1075_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1074_left.bind (run row27686Orientation.signs 16 0x8073637287a19183817387a17081408184909180327098308473817380737031))).map Grid.toRows)
private def box27686_22_gram1075_run0 : Option (Grid 12) := box27686_22_gram1075_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1075_run0_eq : (box27686_22_gram1074_left.bind (run row27686Orientation.signs 16 0x8073637287a19183817387a17081408184909180327098308473817380737031)) = box27686_22_gram1075_run0 := by decide +kernel

private theorem box27686_22_gram1075_run : box27686_22_gram1074_left.bind (run row27686Orientation.signs 16 0x8073637287a19183817387a17081408184909180327098308473817380737031) = box27686_22_gram1075_run0 :=
  box27686_22_gram1075_run0_eq

private def box27686_22_gram1075_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1075_run0 0 0 1 7 (-36904747009045) false).map Grid.toRows)
private def box27686_22_gram1075_left : Option (Grid 12) := box27686_22_gram1075_leftRows.map Grid.ofRows
private theorem box27686_22_gram1075_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1075_run0 0 0 1 7 (-36904747009045) false = box27686_22_gram1075_left := by decide +kernel

private def box27686_22_gram1075_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1075_run0 0 0 1 7 (-36904747009045) true).map Grid.toRows)
private def box27686_22_gram1075_right : Option (Grid 12) := box27686_22_gram1075_rightRows.map Grid.ofRows
private theorem box27686_22_gram1075_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1075_run0 0 0 1 7 (-36904747009045) true = box27686_22_gram1075_right := by decide +kernel

private def box27686_22_gram1076_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1075_left.bind (run row27686Orientation.signs 15 0x87a18791974171949174817497839183817387a184a19871a47197418490))).map Grid.toRows)
private def box27686_22_gram1076_run0 : Option (Grid 12) := box27686_22_gram1076_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1076_run0_eq : (box27686_22_gram1075_left.bind (run row27686Orientation.signs 15 0x87a18791974171949174817497839183817387a184a19871a47197418490)) = box27686_22_gram1076_run0 := by decide +kernel

private theorem box27686_22_gram1076_run : box27686_22_gram1075_left.bind (run row27686Orientation.signs 15 0x87a18791974171949174817497839183817387a184a19871a47197418490) = box27686_22_gram1076_run0 :=
  box27686_22_gram1076_run0_eq

def box27686_22_gram1076 : Tree 12 := .close 15 0x87a18791974171949174817497839183817387a184a19871a47197418490
private theorem box27686_22_gram1076_checked : box27686_22_gram1076.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1075_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1076_run (by decide +kernel)

private def box27686_22_gram1077_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1075_right.bind (run row27686Orientation.signs 20 0x8490608764a581738073a653765387a14081547163703270b3a87653607275a184a1a471a3717031))).map Grid.toRows)
private def box27686_22_gram1077_run0 : Option (Grid 12) := box27686_22_gram1077_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1077_run0_eq : (box27686_22_gram1075_right.bind (run row27686Orientation.signs 20 0x8490608764a581738073a653765387a14081547163703270b3a87653607275a184a1a471a3717031)) = box27686_22_gram1077_run0 := by decide +kernel

private theorem box27686_22_gram1077_run : box27686_22_gram1075_right.bind (run row27686Orientation.signs 20 0x8490608764a581738073a653765387a14081547163703270b3a87653607275a184a1a471a3717031) = box27686_22_gram1077_run0 :=
  box27686_22_gram1077_run0_eq

private def box27686_22_gram1077_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1077_run0 0 0 1 10 (36904747009044) false).map Grid.toRows)
private def box27686_22_gram1077_left : Option (Grid 12) := box27686_22_gram1077_leftRows.map Grid.ofRows
private theorem box27686_22_gram1077_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1077_run0 0 0 1 10 (36904747009044) false = box27686_22_gram1077_left := by decide +kernel

private def box27686_22_gram1077_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1077_run0 0 0 1 10 (36904747009044) true).map Grid.toRows)
private def box27686_22_gram1077_right : Option (Grid 12) := box27686_22_gram1077_rightRows.map Grid.ofRows
private theorem box27686_22_gram1077_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1077_run0 0 0 1 10 (36904747009044) true = box27686_22_gram1077_right := by decide +kernel

private def box27686_22_gram1078_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1077_left.bind (run row27686Orientation.signs 32 0x409898b69640864096b8608764a5a653763287a184a140815371a4517541903184906370984086406387608764a56375918381738073a653765387a175a184a154a153a1a471a371a45163708640))).map Grid.toRows)
private def box27686_22_gram1078_run0 : Option (Grid 12) := box27686_22_gram1078_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1078_run0_eq : (box27686_22_gram1077_left.bind (run row27686Orientation.signs 32 0x409898b69640864096b8608764a5a653763287a184a140815371a4517541903184906370984086406387608764a56375918381738073a653765387a175a184a154a153a1a471a371a45163708640)) = box27686_22_gram1078_run0 := by decide +kernel

private def box27686_22_gram1078_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1078_run0.bind (run row27686Orientation.signs 7 0x409898b69640864096b8608764a5))).map Grid.toRows)
private def box27686_22_gram1078_run32 : Option (Grid 12) := box27686_22_gram1078_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1078_run32_eq : (box27686_22_gram1078_run0.bind (run row27686Orientation.signs 7 0x409898b69640864096b8608764a5)) = box27686_22_gram1078_run32 := by decide +kernel

private theorem box27686_22_gram1078_run : box27686_22_gram1077_left.bind (run row27686Orientation.signs 39 0x409898b69640864096b8608764a5a653763287a184a140815371a4517541903184906370984086406387608764a56375918381738073a653765387a175a184a154a153a1a471a371a45163708640) = box27686_22_gram1078_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x409898b69640864096b8608764a5a653763287a184a140815371a4517541903184906370984086406387608764a56375918381738073a653765387a175a184a154a153a1a471a371a45163708640 box27686_22_gram1078_run0_eq (box27686_22_gram1078_run32_eq)

def box27686_22_gram1078 : Tree 12 := .close 39 0x409898b69640864096b8608764a5a653763287a184a140815371a4517541903184906370984086406387608764a56375918381738073a653765387a175a184a154a153a1a471a371a45163708640
private theorem box27686_22_gram1078_checked : box27686_22_gram1078.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1077_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1078_run (by decide +kernel)

private def box27686_22_gram1079_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1077_right.bind (run row27686Orientation.signs 32 0x31203287218782b6b28582b6b5868273b2538640b58684906490864096b8608764a5a65376324081983190318490637086406387608764a591838573527381738073a653765387a185a184a14081857154715371849063708640608764a5637581738073a653765387a175a184a1a471a3716370))).map Grid.toRows)
private def box27686_22_gram1079_run0 : Option (Grid 12) := box27686_22_gram1079_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1079_run0_eq : (box27686_22_gram1077_right.bind (run row27686Orientation.signs 32 0x31203287218782b6b28582b6b5868273b2538640b58684906490864096b8608764a5a65376324081983190318490637086406387608764a591838573527381738073a653765387a185a184a14081857154715371849063708640608764a5637581738073a653765387a175a184a1a471a3716370)) = box27686_22_gram1079_run0 := by decide +kernel

private def box27686_22_gram1079_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1079_run0.bind (run row27686Orientation.signs 26 0x31203287218782b6b28582b6b5868273b2538640b58684906490864096b8608764a5a65376324081983190318490637086406387))).map Grid.toRows)
private def box27686_22_gram1079_run32 : Option (Grid 12) := box27686_22_gram1079_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1079_run32_eq : (box27686_22_gram1079_run0.bind (run row27686Orientation.signs 26 0x31203287218782b6b28582b6b5868273b2538640b58684906490864096b8608764a5a65376324081983190318490637086406387)) = box27686_22_gram1079_run32 := by decide +kernel

private theorem box27686_22_gram1079_run : box27686_22_gram1077_right.bind (run row27686Orientation.signs 58 0x31203287218782b6b28582b6b5868273b2538640b58684906490864096b8608764a5a65376324081983190318490637086406387608764a591838573527381738073a653765387a185a184a14081857154715371849063708640608764a5637581738073a653765387a175a184a1a471a3716370) = box27686_22_gram1079_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x31203287218782b6b28582b6b5868273b2538640b58684906490864096b8608764a5a65376324081983190318490637086406387608764a591838573527381738073a653765387a185a184a14081857154715371849063708640608764a5637581738073a653765387a175a184a1a471a3716370 box27686_22_gram1079_run0_eq (box27686_22_gram1079_run32_eq)

def box27686_22_gram1079 : Tree 12 := .close 58 0x31203287218782b6b28582b6b5868273b2538640b58684906490864096b8608764a5a65376324081983190318490637086406387608764a591838573527381738073a653765387a185a184a14081857154715371849063708640608764a5637581738073a653765387a175a184a1a471a3716370
private theorem box27686_22_gram1079_checked : box27686_22_gram1079.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1077_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1079_run (by decide +kernel)

def box27686_22_gram1077 : Tree 12 := .split 20 0x8490608764a581738073a653765387a14081547163703270b3a87653607275a184a1a471a3717031 1 10 (36904747009044) box27686_22_gram1078 box27686_22_gram1079
private theorem box27686_22_gram1077_checked : box27686_22_gram1077.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1075_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1077_run box27686_22_gram1077_left_eq box27686_22_gram1077_right_eq box27686_22_gram1078_checked box27686_22_gram1079_checked

def box27686_22_gram1075 : Tree 12 := .split 16 0x8073637287a19183817387a17081408184909180327098308473817380737031 1 7 (-36904747009045) box27686_22_gram1076 box27686_22_gram1077
private theorem box27686_22_gram1075_checked : box27686_22_gram1075.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1074_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1075_run box27686_22_gram1075_left_eq box27686_22_gram1075_right_eq box27686_22_gram1076_checked box27686_22_gram1077_checked

private def box27686_22_gram1080_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1074_right.bind (run row27686Orientation.signs 32 0x4081847343904081b193b1838473817387a14390b3984081983190318490b783918384738173637287a132709830708381738073765391436372437170313270))).map Grid.toRows)
private def box27686_22_gram1080_run0 : Option (Grid 12) := box27686_22_gram1080_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1080_run0_eq : (box27686_22_gram1074_right.bind (run row27686Orientation.signs 32 0x4081847343904081b193b1838473817387a14390b3984081983190318490b783918384738173637287a132709830708381738073765391436372437170313270)) = box27686_22_gram1080_run0 := by decide +kernel

private theorem box27686_22_gram1080_run : box27686_22_gram1074_right.bind (run row27686Orientation.signs 32 0x4081847343904081b193b1838473817387a14390b3984081983190318490b783918384738173637287a132709830708381738073765391436372437170313270) = box27686_22_gram1080_run0 :=
  box27686_22_gram1080_run0_eq

private def box27686_22_gram1080_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1080_run0 0 0 1 7 (-36904747009045) false).map Grid.toRows)
private def box27686_22_gram1080_left : Option (Grid 12) := box27686_22_gram1080_leftRows.map Grid.ofRows
private theorem box27686_22_gram1080_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1080_run0 0 0 1 7 (-36904747009045) false = box27686_22_gram1080_left := by decide +kernel

private def box27686_22_gram1080_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1080_run0 0 0 1 7 (-36904747009045) true).map Grid.toRows)
private def box27686_22_gram1080_right : Option (Grid 12) := box27686_22_gram1080_rightRows.map Grid.ofRows
private theorem box27686_22_gram1080_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1080_run0 0 0 1 7 (-36904747009045) true = box27686_22_gram1080_right := by decide +kernel

private def box27686_22_gram1081_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1080_left.bind (run row27686Orientation.signs 5 0x8174817384a1a4718490))).map Grid.toRows)
private def box27686_22_gram1081_run0 : Option (Grid 12) := box27686_22_gram1081_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1081_run0_eq : (box27686_22_gram1080_left.bind (run row27686Orientation.signs 5 0x8174817384a1a4718490)) = box27686_22_gram1081_run0 := by decide +kernel

private theorem box27686_22_gram1081_run : box27686_22_gram1080_left.bind (run row27686Orientation.signs 5 0x8174817384a1a4718490) = box27686_22_gram1081_run0 :=
  box27686_22_gram1081_run0_eq

def box27686_22_gram1081 : Tree 12 := .close 5 0x8174817384a1a4718490
private theorem box27686_22_gram1081_checked : box27686_22_gram1081.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1080_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1081_run (by decide +kernel)

private def box27686_22_gram1082_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1080_right.bind (run row27686Orientation.signs 32 0x31203287218782b687a1b2a1a2718640b1a964a58473817321738073a653607287a1ba8170814081ba7154715371754163703270b197a9839783847381737653607287a175a1b7817081a471a3719731703184904390))).map Grid.toRows)
private def box27686_22_gram1082_run0 : Option (Grid 12) := box27686_22_gram1082_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1082_run0_eq : (box27686_22_gram1080_right.bind (run row27686Orientation.signs 32 0x31203287218782b687a1b2a1a2718640b1a964a58473817321738073a653607287a1ba8170814081ba7154715371754163703270b197a9839783847381737653607287a175a1b7817081a471a3719731703184904390)) = box27686_22_gram1082_run0 := by decide +kernel

private def box27686_22_gram1082_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1082_run0.bind (run row27686Orientation.signs 11 0x31203287218782b687a1b2a1a2718640b1a964a58473))).map Grid.toRows)
private def box27686_22_gram1082_run32 : Option (Grid 12) := box27686_22_gram1082_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1082_run32_eq : (box27686_22_gram1082_run0.bind (run row27686Orientation.signs 11 0x31203287218782b687a1b2a1a2718640b1a964a58473)) = box27686_22_gram1082_run32 := by decide +kernel

private theorem box27686_22_gram1082_run : box27686_22_gram1080_right.bind (run row27686Orientation.signs 43 0x31203287218782b687a1b2a1a2718640b1a964a58473817321738073a653607287a1ba8170814081ba7154715371754163703270b197a9839783847381737653607287a175a1b7817081a471a3719731703184904390) = box27686_22_gram1082_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x31203287218782b687a1b2a1a2718640b1a964a58473817321738073a653607287a1ba8170814081ba7154715371754163703270b197a9839783847381737653607287a175a1b7817081a471a3719731703184904390 box27686_22_gram1082_run0_eq (box27686_22_gram1082_run32_eq)

def box27686_22_gram1082 : Tree 12 := .close 43 0x31203287218782b687a1b2a1a2718640b1a964a58473817321738073a653607287a1ba8170814081ba7154715371754163703270b197a9839783847381737653607287a175a1b7817081a471a3719731703184904390
private theorem box27686_22_gram1082_checked : box27686_22_gram1082.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1080_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1082_run (by decide +kernel)

def box27686_22_gram1080 : Tree 12 := .split 32 0x4081847343904081b193b1838473817387a14390b3984081983190318490b783918384738173637287a132709830708381738073765391436372437170313270 1 7 (-36904747009045) box27686_22_gram1081 box27686_22_gram1082
private theorem box27686_22_gram1080_checked : box27686_22_gram1080.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1074_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1080_run box27686_22_gram1080_left_eq box27686_22_gram1080_right_eq box27686_22_gram1081_checked box27686_22_gram1082_checked

def box27686_22_gram1074 : Tree 12 := .split 7 0x87a1708176518173807387a175a1 3 7 (101378774236981) box27686_22_gram1075 box27686_22_gram1080
theorem box27686_22_gram1074_checked : box27686_22_gram1074.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1073_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1074_run box27686_22_gram1074_left_eq box27686_22_gram1074_right_eq box27686_22_gram1075_checked box27686_22_gram1080_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
