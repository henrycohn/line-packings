module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

/-! # Gram checks for row 27686 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_10_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram605_right.bind (run row27686Orientation.signs 2 0x84934371))).map Grid.toRows)
private def box27686_10_gram625_run0 : Option (Grid 12) := box27686_10_gram625_run0Rows.map Grid.ofRows
private theorem box27686_10_gram625_run0_eq : (box27686_10_gram605_right.bind (run row27686Orientation.signs 2 0x84934371)) = box27686_10_gram625_run0 := by decide +kernel

private theorem box27686_10_gram625_run : box27686_10_gram605_right.bind (run row27686Orientation.signs 2 0x84934371) = box27686_10_gram625_run0 :=
  box27686_10_gram625_run0_eq

private def box27686_10_gram625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram625_run0 0 0 1 7 (-42338082536306) false).map Grid.toRows)
private def box27686_10_gram625_left : Option (Grid 12) := box27686_10_gram625_leftRows.map Grid.ofRows
private theorem box27686_10_gram625_left_eq : splitChild? row27686Orientation.signs box27686_10_gram625_run0 0 0 1 7 (-42338082536306) false = box27686_10_gram625_left := by decide +kernel

private def box27686_10_gram625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram625_run0 0 0 1 7 (-42338082536306) true).map Grid.toRows)
private def box27686_10_gram625_right : Option (Grid 12) := box27686_10_gram625_rightRows.map Grid.ofRows
private theorem box27686_10_gram625_right_eq : splitChild? row27686Orientation.signs box27686_10_gram625_run0 0 0 1 7 (-42338082536306) true = box27686_10_gram625_right := by decide +kernel

private def box27686_10_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram625_left.bind (run row27686Orientation.signs 11 0x8174817387a187418490983084a781738073a4717031))).map Grid.toRows)
private def box27686_10_gram626_run0 : Option (Grid 12) := box27686_10_gram626_run0Rows.map Grid.ofRows
private theorem box27686_10_gram626_run0_eq : (box27686_10_gram625_left.bind (run row27686Orientation.signs 11 0x8174817387a187418490983084a781738073a4717031)) = box27686_10_gram626_run0 := by decide +kernel

private theorem box27686_10_gram626_run : box27686_10_gram625_left.bind (run row27686Orientation.signs 11 0x8174817387a187418490983084a781738073a4717031) = box27686_10_gram626_run0 :=
  box27686_10_gram626_run0_eq

def box27686_10_gram626 : Tree 12 := .close 11 0x8174817387a187418490983084a781738073a4717031
private theorem box27686_10_gram626_checked : box27686_10_gram626.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram625_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram626_run (by decide +kernel)

private theorem box27686_10_gram627_run : box27686_10_gram625_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram625_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram625_right

private def box27686_10_gram627_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram625_right 0 0 1 10 (42338082536305) false).map Grid.toRows)
private def box27686_10_gram627_left : Option (Grid 12) := box27686_10_gram627_leftRows.map Grid.ofRows
private theorem box27686_10_gram627_left_eq : splitChild? row27686Orientation.signs box27686_10_gram625_right 0 0 1 10 (42338082536305) false = box27686_10_gram627_left := by decide +kernel

private def box27686_10_gram627_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram625_right 0 0 1 10 (42338082536305) true).map Grid.toRows)
private def box27686_10_gram627_right : Option (Grid 12) := box27686_10_gram627_rightRows.map Grid.ofRows
private theorem box27686_10_gram627_right_eq : splitChild? row27686Orientation.signs box27686_10_gram625_right 0 0 1 10 (42338082536305) true = box27686_10_gram627_right := by decide +kernel

private def box27686_10_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram627_left.bind (run row27686Orientation.signs 4 0x765187a175a1a471))).map Grid.toRows)
private def box27686_10_gram628_run0 : Option (Grid 12) := box27686_10_gram628_run0Rows.map Grid.ofRows
private theorem box27686_10_gram628_run0_eq : (box27686_10_gram627_left.bind (run row27686Orientation.signs 4 0x765187a175a1a471)) = box27686_10_gram628_run0 := by decide +kernel

private theorem box27686_10_gram628_run : box27686_10_gram627_left.bind (run row27686Orientation.signs 4 0x765187a175a1a471) = box27686_10_gram628_run0 :=
  box27686_10_gram628_run0_eq

private def box27686_10_gram628_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram628_run0 0 0 3 7 (97624688250760) false).map Grid.toRows)
private def box27686_10_gram628_left : Option (Grid 12) := box27686_10_gram628_leftRows.map Grid.ofRows
private theorem box27686_10_gram628_left_eq : splitChild? row27686Orientation.signs box27686_10_gram628_run0 0 0 3 7 (97624688250760) false = box27686_10_gram628_left := by decide +kernel

private def box27686_10_gram628_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram628_run0 0 0 3 7 (97624688250760) true).map Grid.toRows)
private def box27686_10_gram628_right : Option (Grid 12) := box27686_10_gram628_rightRows.map Grid.ofRows
private theorem box27686_10_gram628_right_eq : splitChild? row27686Orientation.signs box27686_10_gram628_run0 0 0 3 7 (97624688250760) true = box27686_10_gram628_right := by decide +kernel

private def box27686_10_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram628_left.bind (run row27686Orientation.signs 11 0x63724081847376536372849032709830817380737031))).map Grid.toRows)
private def box27686_10_gram629_run0 : Option (Grid 12) := box27686_10_gram629_run0Rows.map Grid.ofRows
private theorem box27686_10_gram629_run0_eq : (box27686_10_gram628_left.bind (run row27686Orientation.signs 11 0x63724081847376536372849032709830817380737031)) = box27686_10_gram629_run0 := by decide +kernel

private theorem box27686_10_gram629_run : box27686_10_gram628_left.bind (run row27686Orientation.signs 11 0x63724081847376536372849032709830817380737031) = box27686_10_gram629_run0 :=
  box27686_10_gram629_run0_eq

private def box27686_10_gram629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram629_run0 0 0 1 7 (-30660818386996) false).map Grid.toRows)
private def box27686_10_gram629_left : Option (Grid 12) := box27686_10_gram629_leftRows.map Grid.ofRows
private theorem box27686_10_gram629_left_eq : splitChild? row27686Orientation.signs box27686_10_gram629_run0 0 0 1 7 (-30660818386996) false = box27686_10_gram629_left := by decide +kernel

private def box27686_10_gram629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram629_run0 0 0 1 7 (-30660818386996) true).map Grid.toRows)
private def box27686_10_gram629_right : Option (Grid 12) := box27686_10_gram629_rightRows.map Grid.ofRows
private theorem box27686_10_gram629_right_eq : splitChild? row27686Orientation.signs box27686_10_gram629_run0 0 0 1 7 (-30660818386996) true = box27686_10_gram629_right := by decide +kernel

private def box27686_10_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram629_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490))).map Grid.toRows)
private def box27686_10_gram630_run0 : Option (Grid 12) := box27686_10_gram630_run0Rows.map Grid.ofRows
private theorem box27686_10_gram630_run0_eq : (box27686_10_gram629_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490)) = box27686_10_gram630_run0 := by decide +kernel

private theorem box27686_10_gram630_run : box27686_10_gram629_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490) = box27686_10_gram630_run0 :=
  box27686_10_gram630_run0_eq

def box27686_10_gram630 : Tree 12 := .close 6 0x8174817387a184a1a4718490
private theorem box27686_10_gram630_checked : box27686_10_gram630.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram629_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram630_run (by decide +kernel)

private def box27686_10_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram629_right.bind (run row27686Orientation.signs 32 0x32103287218782b6b253b3a8b58685735273864064a5a6536072408154715371854163703270213063203210217380737653607287a175a184a1a4715471a3715371754170318490))).map Grid.toRows)
private def box27686_10_gram631_run0 : Option (Grid 12) := box27686_10_gram631_run0Rows.map Grid.ofRows
private theorem box27686_10_gram631_run0_eq : (box27686_10_gram629_right.bind (run row27686Orientation.signs 32 0x32103287218782b6b253b3a8b58685735273864064a5a6536072408154715371854163703270213063203210217380737653607287a175a184a1a4715471a3715371754170318490)) = box27686_10_gram631_run0 := by decide +kernel

private def box27686_10_gram631_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram631_run0.bind (run row27686Orientation.signs 4 0x32103287218782b6))).map Grid.toRows)
private def box27686_10_gram631_run32 : Option (Grid 12) := box27686_10_gram631_run32Rows.map Grid.ofRows
private theorem box27686_10_gram631_run32_eq : (box27686_10_gram631_run0.bind (run row27686Orientation.signs 4 0x32103287218782b6)) = box27686_10_gram631_run32 := by decide +kernel

private theorem box27686_10_gram631_run : box27686_10_gram629_right.bind (run row27686Orientation.signs 36 0x32103287218782b6b253b3a8b58685735273864064a5a6536072408154715371854163703270213063203210217380737653607287a175a184a1a4715471a3715371754170318490) = box27686_10_gram631_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x32103287218782b6b253b3a8b58685735273864064a5a6536072408154715371854163703270213063203210217380737653607287a175a184a1a4715471a3715371754170318490 box27686_10_gram631_run0_eq (box27686_10_gram631_run32_eq)

def box27686_10_gram631 : Tree 12 := .close 36 0x32103287218782b6b253b3a8b58685735273864064a5a6536072408154715371854163703270213063203210217380737653607287a175a184a1a4715471a3715371754170318490
private theorem box27686_10_gram631_checked : box27686_10_gram631.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram629_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram631_run (by decide +kernel)

def box27686_10_gram629 : Tree 12 := .split 11 0x63724081847376536372849032709830817380737031 1 7 (-30660818386996) box27686_10_gram630 box27686_10_gram631
private theorem box27686_10_gram629_checked : box27686_10_gram629.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram628_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram629_run box27686_10_gram629_left_eq box27686_10_gram629_right_eq box27686_10_gram630_checked box27686_10_gram631_checked

private def box27686_10_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram628_right.bind (run row27686Orientation.signs 32 0x32103287218782b6b2538640b586528664518640618764a52173a653763254a1a48140818541849063706087763263b996b8b39863703270864064a5a6537653607287a184a154a182a1a48170814081983190318031849063709183857382735273817376536372607270814081327080737653637287a184a17081918032709830847381738073a3717031))).map Grid.toRows)
private def box27686_10_gram632_run0 : Option (Grid 12) := box27686_10_gram632_run0Rows.map Grid.ofRows
private theorem box27686_10_gram632_run0_eq : (box27686_10_gram628_right.bind (run row27686Orientation.signs 32 0x32103287218782b6b2538640b586528664518640618764a52173a653763254a1a48140818541849063706087763263b996b8b39863703270864064a5a6537653607287a184a154a182a1a48170814081983190318031849063709183857382735273817376536372607270814081327080737653637287a184a17081918032709830847381738073a3717031)) = box27686_10_gram632_run0 := by decide +kernel

private def box27686_10_gram632_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram632_run0.bind (run row27686Orientation.signs 32 0x32103287218782b6b2538640b586528664518640618764a52173a653763254a1a48140818541849063706087763263b996b8b39863703270864064a5a6537653607287a184a154a182a1a481))).map Grid.toRows)
private def box27686_10_gram632_run32 : Option (Grid 12) := box27686_10_gram632_run32Rows.map Grid.ofRows
private theorem box27686_10_gram632_run32_eq : (box27686_10_gram632_run0.bind (run row27686Orientation.signs 32 0x32103287218782b6b2538640b586528664518640618764a52173a653763254a1a48140818541849063706087763263b996b8b39863703270864064a5a6537653607287a184a154a182a1a481)) = box27686_10_gram632_run32 := by decide +kernel

private def box27686_10_gram632_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram632_run32.bind (run row27686Orientation.signs 6 0x32103287218782b6b2538640))).map Grid.toRows)
private def box27686_10_gram632_run64 : Option (Grid 12) := box27686_10_gram632_run64Rows.map Grid.ofRows
private theorem box27686_10_gram632_run64_eq : (box27686_10_gram632_run32.bind (run row27686Orientation.signs 6 0x32103287218782b6b2538640)) = box27686_10_gram632_run64 := by decide +kernel

private theorem box27686_10_gram632_run : box27686_10_gram628_right.bind (run row27686Orientation.signs 70 0x32103287218782b6b2538640b586528664518640618764a52173a653763254a1a48140818541849063706087763263b996b8b39863703270864064a5a6537653607287a184a154a182a1a48170814081983190318031849063709183857382735273817376536372607270814081327080737653637287a184a17081918032709830847381738073a3717031) = box27686_10_gram632_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x32103287218782b6b2538640b586528664518640618764a52173a653763254a1a48140818541849063706087763263b996b8b39863703270864064a5a6537653607287a184a154a182a1a48170814081983190318031849063709183857382735273817376536372607270814081327080737653637287a184a17081918032709830847381738073a3717031 box27686_10_gram632_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x32103287218782b6b2538640b586528664518640618764a52173a653763254a1a48140818541849063706087763263b996b8b39863703270864064a5a6537653607287a184a154a182a1a481 box27686_10_gram632_run32_eq (box27686_10_gram632_run64_eq))

def box27686_10_gram632 : Tree 12 := .close 70 0x32103287218782b6b2538640b586528664518640618764a52173a653763254a1a48140818541849063706087763263b996b8b39863703270864064a5a6537653607287a184a154a182a1a48170814081983190318031849063709183857382735273817376536372607270814081327080737653637287a184a17081918032709830847381738073a3717031
private theorem box27686_10_gram632_checked : box27686_10_gram632.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram628_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram632_run (by decide +kernel)

def box27686_10_gram628 : Tree 12 := .split 4 0x765187a175a1a471 3 7 (97624688250760) box27686_10_gram629 box27686_10_gram632
private theorem box27686_10_gram628_checked : box27686_10_gram628.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram627_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram628_run box27686_10_gram628_left_eq box27686_10_gram628_right_eq box27686_10_gram629_checked box27686_10_gram632_checked

private def box27686_10_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram627_right.bind (run row27686Orientation.signs 2 0x70818073))).map Grid.toRows)
private def box27686_10_gram633_run0 : Option (Grid 12) := box27686_10_gram633_run0Rows.map Grid.ofRows
private theorem box27686_10_gram633_run0_eq : (box27686_10_gram627_right.bind (run row27686Orientation.signs 2 0x70818073)) = box27686_10_gram633_run0 := by decide +kernel

private theorem box27686_10_gram633_run : box27686_10_gram627_right.bind (run row27686Orientation.signs 2 0x70818073) = box27686_10_gram633_run0 :=
  box27686_10_gram633_run0_eq

private def box27686_10_gram633_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram633_run0 0 0 3 7 (97624688250760) false).map Grid.toRows)
private def box27686_10_gram633_left : Option (Grid 12) := box27686_10_gram633_leftRows.map Grid.ofRows
private theorem box27686_10_gram633_left_eq : splitChild? row27686Orientation.signs box27686_10_gram633_run0 0 0 3 7 (97624688250760) false = box27686_10_gram633_left := by decide +kernel

private def box27686_10_gram633_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram633_run0 0 0 3 7 (97624688250760) true).map Grid.toRows)
private def box27686_10_gram633_right : Option (Grid 12) := box27686_10_gram633_rightRows.map Grid.ofRows
private theorem box27686_10_gram633_right_eq : splitChild? row27686Orientation.signs box27686_10_gram633_run0 0 0 3 7 (97624688250760) true = box27686_10_gram633_right := by decide +kernel

private def box27686_10_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram633_left.bind (run row27686Orientation.signs 3 0x9830807387a1))).map Grid.toRows)
private def box27686_10_gram634_run0 : Option (Grid 12) := box27686_10_gram634_run0Rows.map Grid.ofRows
private theorem box27686_10_gram634_run0_eq : (box27686_10_gram633_left.bind (run row27686Orientation.signs 3 0x9830807387a1)) = box27686_10_gram634_run0 := by decide +kernel

private theorem box27686_10_gram634_run : box27686_10_gram633_left.bind (run row27686Orientation.signs 3 0x9830807387a1) = box27686_10_gram634_run0 :=
  box27686_10_gram634_run0_eq

private def box27686_10_gram634_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram634_run0 0 0 1 7 (-30660818386996) false).map Grid.toRows)
private def box27686_10_gram634_left : Option (Grid 12) := box27686_10_gram634_leftRows.map Grid.ofRows
private theorem box27686_10_gram634_left_eq : splitChild? row27686Orientation.signs box27686_10_gram634_run0 0 0 1 7 (-30660818386996) false = box27686_10_gram634_left := by decide +kernel

private def box27686_10_gram634_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram634_run0 0 0 1 7 (-30660818386996) true).map Grid.toRows)
private def box27686_10_gram634_right : Option (Grid 12) := box27686_10_gram634_rightRows.map Grid.ofRows
private theorem box27686_10_gram634_right_eq : splitChild? row27686Orientation.signs box27686_10_gram634_run0 0 0 1 7 (-30660818386996) true = box27686_10_gram634_right := by decide +kernel

private def box27686_10_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram634_left.bind (run row27686Orientation.signs 22 0x87a187919741719491748193978391838173984387a184a143718490918084a743a7917497838173a471a371))).map Grid.toRows)
private def box27686_10_gram635_run0 : Option (Grid 12) := box27686_10_gram635_run0Rows.map Grid.ofRows
private theorem box27686_10_gram635_run0_eq : (box27686_10_gram634_left.bind (run row27686Orientation.signs 22 0x87a187919741719491748193978391838173984387a184a143718490918084a743a7917497838173a471a371)) = box27686_10_gram635_run0 := by decide +kernel

private theorem box27686_10_gram635_run : box27686_10_gram634_left.bind (run row27686Orientation.signs 22 0x87a187919741719491748193978391838173984387a184a143718490918084a743a7917497838173a471a371) = box27686_10_gram635_run0 :=
  box27686_10_gram635_run0_eq

def box27686_10_gram635 : Tree 12 := .close 22 0x87a187919741719491748193978391838173984387a184a143718490918084a743a7917497838173a471a371
private theorem box27686_10_gram635_checked : box27686_10_gram635.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram634_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram635_run (by decide +kernel)

private def box27686_10_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram634_right.bind (run row27686Orientation.signs 20 0x607276536320607276536320857384738173607287a153718490439032708173807375a140717031))).map Grid.toRows)
private def box27686_10_gram636_run0 : Option (Grid 12) := box27686_10_gram636_run0Rows.map Grid.ofRows
private theorem box27686_10_gram636_run0_eq : (box27686_10_gram634_right.bind (run row27686Orientation.signs 20 0x607276536320607276536320857384738173607287a153718490439032708173807375a140717031)) = box27686_10_gram636_run0 := by decide +kernel

private theorem box27686_10_gram636_run : box27686_10_gram634_right.bind (run row27686Orientation.signs 20 0x607276536320607276536320857384738173607287a153718490439032708173807375a140717031) = box27686_10_gram636_run0 :=
  box27686_10_gram636_run0_eq

private def box27686_10_gram636_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram636_run0 0 0 1 10 (54015346685615) false).map Grid.toRows)
private def box27686_10_gram636_left : Option (Grid 12) := box27686_10_gram636_leftRows.map Grid.ofRows
private theorem box27686_10_gram636_left_eq : splitChild? row27686Orientation.signs box27686_10_gram636_run0 0 0 1 10 (54015346685615) false = box27686_10_gram636_left := by decide +kernel

private def box27686_10_gram636_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram636_run0 0 0 1 10 (54015346685615) true).map Grid.toRows)
private def box27686_10_gram636_right : Option (Grid 12) := box27686_10_gram636_rightRows.map Grid.ofRows
private theorem box27686_10_gram636_right_eq : splitChild? row27686Orientation.signs box27686_10_gram636_run0 0 0 1 10 (54015346685615) true = box27686_10_gram636_right := by decide +kernel

private def box27686_10_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram636_left.bind (run row27686Orientation.signs 32 0x856286718271218086b996b882b652866175826586739653b25363527632954163709840b39863876087b586528682659183857382736072763287a185a184a14081849063709840864063a864a5527381738073a65376536372607287a184a14081547153716451849091809840864064a561a5a685857381738073a653765387a185a175a184a154a1a471a3716320))).map Grid.toRows)
private def box27686_10_gram637_run0 : Option (Grid 12) := box27686_10_gram637_run0Rows.map Grid.ofRows
private theorem box27686_10_gram637_run0_eq : (box27686_10_gram636_left.bind (run row27686Orientation.signs 32 0x856286718271218086b996b882b652866175826586739653b25363527632954163709840b39863876087b586528682659183857382736072763287a185a184a14081849063709840864063a864a5527381738073a65376536372607287a184a14081547153716451849091809840864064a561a5a685857381738073a653765387a185a175a184a154a1a471a3716320)) = box27686_10_gram637_run0 := by decide +kernel

private def box27686_10_gram637_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram637_run0.bind (run row27686Orientation.signs 32 0x856286718271218086b996b882b652866175826586739653b25363527632954163709840b39863876087b586528682659183857382736072763287a185a184a14081849063709840864063a864a55273))).map Grid.toRows)
private def box27686_10_gram637_run32 : Option (Grid 12) := box27686_10_gram637_run32Rows.map Grid.ofRows
private theorem box27686_10_gram637_run32_eq : (box27686_10_gram637_run0.bind (run row27686Orientation.signs 32 0x856286718271218086b996b882b652866175826586739653b25363527632954163709840b39863876087b586528682659183857382736072763287a185a184a14081849063709840864063a864a55273)) = box27686_10_gram637_run32 := by decide +kernel

private def box27686_10_gram637_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram637_run32.bind (run row27686Orientation.signs 8 0x856286718271218086b996b882b65286))).map Grid.toRows)
private def box27686_10_gram637_run64 : Option (Grid 12) := box27686_10_gram637_run64Rows.map Grid.ofRows
private theorem box27686_10_gram637_run64_eq : (box27686_10_gram637_run32.bind (run row27686Orientation.signs 8 0x856286718271218086b996b882b65286)) = box27686_10_gram637_run64 := by decide +kernel

private theorem box27686_10_gram637_run : box27686_10_gram636_left.bind (run row27686Orientation.signs 72 0x856286718271218086b996b882b652866175826586739653b25363527632954163709840b39863876087b586528682659183857382736072763287a185a184a14081849063709840864063a864a5527381738073a65376536372607287a184a14081547153716451849091809840864064a561a5a685857381738073a653765387a185a175a184a154a1a471a3716320) = box27686_10_gram637_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x856286718271218086b996b882b652866175826586739653b25363527632954163709840b39863876087b586528682659183857382736072763287a185a184a14081849063709840864063a864a5527381738073a65376536372607287a184a14081547153716451849091809840864064a561a5a685857381738073a653765387a185a175a184a154a1a471a3716320 box27686_10_gram637_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x856286718271218086b996b882b652866175826586739653b25363527632954163709840b39863876087b586528682659183857382736072763287a185a184a14081849063709840864063a864a55273 box27686_10_gram637_run32_eq (box27686_10_gram637_run64_eq))

def box27686_10_gram637 : Tree 12 := .close 72 0x856286718271218086b996b882b652866175826586739653b25363527632954163709840b39863876087b586528682659183857382736072763287a185a184a14081849063709840864063a864a5527381738073a65376536372607287a184a14081547153716451849091809840864064a561a5a685857381738073a653765387a185a175a184a154a1a471a3716320
private theorem box27686_10_gram637_checked : box27686_10_gram637.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram636_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram637_run (by decide +kernel)

private def box27686_10_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram636_right.bind (run row27686Orientation.signs 13 0x645161a5a6858573765387a185a140815471918075a184a1a471))).map Grid.toRows)
private def box27686_10_gram638_run0 : Option (Grid 12) := box27686_10_gram638_run0Rows.map Grid.ofRows
private theorem box27686_10_gram638_run0_eq : (box27686_10_gram636_right.bind (run row27686Orientation.signs 13 0x645161a5a6858573765387a185a140815471918075a184a1a471)) = box27686_10_gram638_run0 := by decide +kernel

private theorem box27686_10_gram638_run : box27686_10_gram636_right.bind (run row27686Orientation.signs 13 0x645161a5a6858573765387a185a140815471918075a184a1a471) = box27686_10_gram638_run0 :=
  box27686_10_gram638_run0_eq

private def box27686_10_gram638_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram638_run0 0 0 3 7 (91613849785433) false).map Grid.toRows)
private def box27686_10_gram638_left : Option (Grid 12) := box27686_10_gram638_leftRows.map Grid.ofRows
private theorem box27686_10_gram638_left_eq : splitChild? row27686Orientation.signs box27686_10_gram638_run0 0 0 3 7 (91613849785433) false = box27686_10_gram638_left := by decide +kernel

private def box27686_10_gram638_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram638_run0 0 0 3 7 (91613849785433) true).map Grid.toRows)
private def box27686_10_gram638_right : Option (Grid 12) := box27686_10_gram638_rightRows.map Grid.ofRows
private theorem box27686_10_gram638_right_eq : splitChild? row27686Orientation.signs box27686_10_gram638_run0 0 0 3 7 (91613849785433) true = box27686_10_gram638_right := by decide +kernel

private def box27686_10_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram638_left.bind (run row27686Orientation.signs 27 0x8265867385738273756352636352763287a185a163a8528686a5a685857382738173a653635287a185a1327052738173a37153717031))).map Grid.toRows)
private def box27686_10_gram639_run0 : Option (Grid 12) := box27686_10_gram639_run0Rows.map Grid.ofRows
private theorem box27686_10_gram639_run0_eq : (box27686_10_gram638_left.bind (run row27686Orientation.signs 27 0x8265867385738273756352636352763287a185a163a8528686a5a685857382738173a653635287a185a1327052738173a37153717031)) = box27686_10_gram639_run0 := by decide +kernel

private theorem box27686_10_gram639_run : box27686_10_gram638_left.bind (run row27686Orientation.signs 27 0x8265867385738273756352636352763287a185a163a8528686a5a685857382738173a653635287a185a1327052738173a37153717031) = box27686_10_gram639_run0 :=
  box27686_10_gram639_run0_eq

def box27686_10_gram639 : Tree 12 := .close 27 0x8265867385738273756352636352763287a185a163a8528686a5a685857382738173a653635287a185a1327052738173a37153717031
private theorem box27686_10_gram639_checked : box27686_10_gram639.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram638_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram639_run (by decide +kernel)

private def box27686_10_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram638_right.bind (run row27686Orientation.signs 32 0x409898b696758675978385738073763287a185a184a140819541984096b863a8a685918385738173a653635287a185a184a1408132709840864064a5527381738073a6536072a371537170313270))).map Grid.toRows)
private def box27686_10_gram640_run0 : Option (Grid 12) := box27686_10_gram640_run0Rows.map Grid.ofRows
private theorem box27686_10_gram640_run0_eq : (box27686_10_gram638_right.bind (run row27686Orientation.signs 32 0x409898b696758675978385738073763287a185a184a140819541984096b863a8a685918385738173a653635287a185a184a1408132709840864064a5527381738073a6536072a371537170313270)) = box27686_10_gram640_run0 := by decide +kernel

private def box27686_10_gram640_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram640_run0.bind (run row27686Orientation.signs 7 0x409898b696758675978385738073))).map Grid.toRows)
private def box27686_10_gram640_run32 : Option (Grid 12) := box27686_10_gram640_run32Rows.map Grid.ofRows
private theorem box27686_10_gram640_run32_eq : (box27686_10_gram640_run0.bind (run row27686Orientation.signs 7 0x409898b696758675978385738073)) = box27686_10_gram640_run32 := by decide +kernel

private theorem box27686_10_gram640_run : box27686_10_gram638_right.bind (run row27686Orientation.signs 39 0x409898b696758675978385738073763287a185a184a140819541984096b863a8a685918385738173a653635287a185a184a1408132709840864064a5527381738073a6536072a371537170313270) = box27686_10_gram640_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x409898b696758675978385738073763287a185a184a140819541984096b863a8a685918385738173a653635287a185a184a1408132709840864064a5527381738073a6536072a371537170313270 box27686_10_gram640_run0_eq (box27686_10_gram640_run32_eq)

def box27686_10_gram640 : Tree 12 := .close 39 0x409898b696758675978385738073763287a185a184a140819541984096b863a8a685918385738173a653635287a185a184a1408132709840864064a5527381738073a6536072a371537170313270
private theorem box27686_10_gram640_checked : box27686_10_gram640.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram638_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram640_run (by decide +kernel)

def box27686_10_gram638 : Tree 12 := .split 13 0x645161a5a6858573765387a185a140815471918075a184a1a471 3 7 (91613849785433) box27686_10_gram639 box27686_10_gram640
private theorem box27686_10_gram638_checked : box27686_10_gram638.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram636_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram638_run box27686_10_gram638_left_eq box27686_10_gram638_right_eq box27686_10_gram639_checked box27686_10_gram640_checked

def box27686_10_gram636 : Tree 12 := .split 20 0x607276536320607276536320857384738173607287a153718490439032708173807375a140717031 1 10 (54015346685615) box27686_10_gram637 box27686_10_gram638
private theorem box27686_10_gram636_checked : box27686_10_gram636.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram634_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram636_run box27686_10_gram636_left_eq box27686_10_gram636_right_eq box27686_10_gram637_checked box27686_10_gram638_checked

def box27686_10_gram634 : Tree 12 := .split 3 0x9830807387a1 1 7 (-30660818386996) box27686_10_gram635 box27686_10_gram636
private theorem box27686_10_gram634_checked : box27686_10_gram634.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram633_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram634_run box27686_10_gram634_left_eq box27686_10_gram634_right_eq box27686_10_gram635_checked box27686_10_gram636_checked

private def box27686_10_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram633_right.bind (run row27686Orientation.signs 10 0x9183817387a19180983092308173807370313270))).map Grid.toRows)
private def box27686_10_gram641_run0 : Option (Grid 12) := box27686_10_gram641_run0Rows.map Grid.ofRows
private theorem box27686_10_gram641_run0_eq : (box27686_10_gram633_right.bind (run row27686Orientation.signs 10 0x9183817387a19180983092308173807370313270)) = box27686_10_gram641_run0 := by decide +kernel

private theorem box27686_10_gram641_run : box27686_10_gram633_right.bind (run row27686Orientation.signs 10 0x9183817387a19180983092308173807370313270) = box27686_10_gram641_run0 :=
  box27686_10_gram641_run0_eq

private def box27686_10_gram641_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram641_run0 0 0 1 7 (-30660818386996) false).map Grid.toRows)
private def box27686_10_gram641_left : Option (Grid 12) := box27686_10_gram641_leftRows.map Grid.ofRows
private theorem box27686_10_gram641_left_eq : splitChild? row27686Orientation.signs box27686_10_gram641_run0 0 0 1 7 (-30660818386996) false = box27686_10_gram641_left := by decide +kernel

private def box27686_10_gram641_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram641_run0 0 0 1 7 (-30660818386996) true).map Grid.toRows)
private def box27686_10_gram641_right : Option (Grid 12) := box27686_10_gram641_rightRows.map Grid.ofRows
private theorem box27686_10_gram641_right_eq : splitChild? row27686Orientation.signs box27686_10_gram641_run0 0 0 1 7 (-30660818386996) true = box27686_10_gram641_right := by decide +kernel

private def box27686_10_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram641_left.bind (run row27686Orientation.signs 16 0x81748493439198714371974143a7917497839183817387a19871a471a3719741))).map Grid.toRows)
private def box27686_10_gram642_run0 : Option (Grid 12) := box27686_10_gram642_run0Rows.map Grid.ofRows
private theorem box27686_10_gram642_run0_eq : (box27686_10_gram641_left.bind (run row27686Orientation.signs 16 0x81748493439198714371974143a7917497839183817387a19871a471a3719741)) = box27686_10_gram642_run0 := by decide +kernel

private theorem box27686_10_gram642_run : box27686_10_gram641_left.bind (run row27686Orientation.signs 16 0x81748493439198714371974143a7917497839183817387a19871a471a3719741) = box27686_10_gram642_run0 :=
  box27686_10_gram642_run0_eq

def box27686_10_gram642 : Tree 12 := .close 16 0x81748493439198714371974143a7917497839183817387a19871a471a3719741
private theorem box27686_10_gram642_checked : box27686_10_gram642.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram641_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram642_run (by decide +kernel)

private def box27686_10_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram641_right.bind (run row27686Orientation.signs 14 0x7653632084736072765363728571537176518490327075a143717031))).map Grid.toRows)
private def box27686_10_gram643_run0 : Option (Grid 12) := box27686_10_gram643_run0Rows.map Grid.ofRows
private theorem box27686_10_gram643_run0_eq : (box27686_10_gram641_right.bind (run row27686Orientation.signs 14 0x7653632084736072765363728571537176518490327075a143717031)) = box27686_10_gram643_run0 := by decide +kernel

private theorem box27686_10_gram643_run : box27686_10_gram641_right.bind (run row27686Orientation.signs 14 0x7653632084736072765363728571537176518490327075a143717031) = box27686_10_gram643_run0 :=
  box27686_10_gram643_run0_eq

private def box27686_10_gram643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram643_run0 0 0 1 10 (54015346685615) false).map Grid.toRows)
private def box27686_10_gram643_left : Option (Grid 12) := box27686_10_gram643_leftRows.map Grid.ofRows
private theorem box27686_10_gram643_left_eq : splitChild? row27686Orientation.signs box27686_10_gram643_run0 0 0 1 10 (54015346685615) false = box27686_10_gram643_left := by decide +kernel

private def box27686_10_gram643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram643_run0 0 0 1 10 (54015346685615) true).map Grid.toRows)
private def box27686_10_gram643_right : Option (Grid 12) := box27686_10_gram643_rightRows.map Grid.ofRows
private theorem box27686_10_gram643_right_eq : splitChild? row27686Orientation.signs box27686_10_gram643_run0 0 0 1 10 (54015346685615) true = box27686_10_gram643_right := by decide +kernel

private def box27686_10_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram643_left.bind (run row27686Orientation.signs 32 0x21a992b8b298218798b682b6a974978382739653b2539253637032709840864096b8b3986387b58652866084763287a1708140816451954190318490637032709840864063a864a561a5a685918385738273527381738073a6537653607287a185a184a182a170814081547153716451849063709840864064a561a5a685a98381738073a6537653607287a185a175a184a154a1a471a371))).map Grid.toRows)
private def box27686_10_gram644_run0 : Option (Grid 12) := box27686_10_gram644_run0Rows.map Grid.ofRows
private theorem box27686_10_gram644_run0_eq : (box27686_10_gram643_left.bind (run row27686Orientation.signs 32 0x21a992b8b298218798b682b6a974978382739653b2539253637032709840864096b8b3986387b58652866084763287a1708140816451954190318490637032709840864063a864a561a5a685918385738273527381738073a6537653607287a185a184a182a170814081547153716451849063709840864064a561a5a685a98381738073a6537653607287a185a175a184a154a1a471a371)) = box27686_10_gram644_run0 := by decide +kernel

private def box27686_10_gram644_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram644_run0.bind (run row27686Orientation.signs 32 0x21a992b8b298218798b682b6a974978382739653b2539253637032709840864096b8b3986387b58652866084763287a1708140816451954190318490637032709840864063a864a561a5a685918385738273527381738073))).map Grid.toRows)
private def box27686_10_gram644_run32 : Option (Grid 12) := box27686_10_gram644_run32Rows.map Grid.ofRows
private theorem box27686_10_gram644_run32_eq : (box27686_10_gram644_run0.bind (run row27686Orientation.signs 32 0x21a992b8b298218798b682b6a974978382739653b2539253637032709840864096b8b3986387b58652866084763287a1708140816451954190318490637032709840864063a864a561a5a685918385738273527381738073)) = box27686_10_gram644_run32 := by decide +kernel

private def box27686_10_gram644_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram644_run32.bind (run row27686Orientation.signs 12 0x21a992b8b298218798b682b6a974978382739653b2539253))).map Grid.toRows)
private def box27686_10_gram644_run64 : Option (Grid 12) := box27686_10_gram644_run64Rows.map Grid.ofRows
private theorem box27686_10_gram644_run64_eq : (box27686_10_gram644_run32.bind (run row27686Orientation.signs 12 0x21a992b8b298218798b682b6a974978382739653b2539253)) = box27686_10_gram644_run64 := by decide +kernel

private theorem box27686_10_gram644_run : box27686_10_gram643_left.bind (run row27686Orientation.signs 76 0x21a992b8b298218798b682b6a974978382739653b2539253637032709840864096b8b3986387b58652866084763287a1708140816451954190318490637032709840864063a864a561a5a685918385738273527381738073a6537653607287a185a184a182a170814081547153716451849063709840864064a561a5a685a98381738073a6537653607287a185a175a184a154a1a471a371) = box27686_10_gram644_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x21a992b8b298218798b682b6a974978382739653b2539253637032709840864096b8b3986387b58652866084763287a1708140816451954190318490637032709840864063a864a561a5a685918385738273527381738073a6537653607287a185a184a182a170814081547153716451849063709840864064a561a5a685a98381738073a6537653607287a185a175a184a154a1a471a371 box27686_10_gram644_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x21a992b8b298218798b682b6a974978382739653b2539253637032709840864096b8b3986387b58652866084763287a1708140816451954190318490637032709840864063a864a561a5a685918385738273527381738073 box27686_10_gram644_run32_eq (box27686_10_gram644_run64_eq))

def box27686_10_gram644 : Tree 12 := .close 76 0x21a992b8b298218798b682b6a974978382739653b2539253637032709840864096b8b3986387b58652866084763287a1708140816451954190318490637032709840864063a864a561a5a685918385738273527381738073a6537653607287a185a184a182a170814081547153716451849063709840864064a561a5a685a98381738073a6537653607287a185a175a184a154a1a471a371
private theorem box27686_10_gram644_checked : box27686_10_gram644.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram643_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram644_run (by decide +kernel)

private def box27686_10_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram643_right.bind (run row27686Orientation.signs 32 0x96b863a864a5608476536453a6906370864096b863a864a5608476536453a6906370864096b863a864a5608476536453a6906370864096b863a864a5608476536453a6906370864096b860847653645363708640608476536453637063a864a57653a69084904390637096b8a97497837653a08163709840864064a581738073607287a1765384a140816451903184906370632081738073a6537653607287a184a1408154715371632061a5a685a983918385738173a0737653607287a185a175a184a1a471a371))).map Grid.toRows)
private def box27686_10_gram645_run0 : Option (Grid 12) := box27686_10_gram645_run0Rows.map Grid.ofRows
private theorem box27686_10_gram645_run0_eq : (box27686_10_gram643_right.bind (run row27686Orientation.signs 32 0x96b863a864a5608476536453a6906370864096b863a864a5608476536453a6906370864096b863a864a5608476536453a6906370864096b863a864a5608476536453a6906370864096b860847653645363708640608476536453637063a864a57653a69084904390637096b8a97497837653a08163709840864064a581738073607287a1765384a140816451903184906370632081738073a6537653607287a184a1408154715371632061a5a685a983918385738173a0737653607287a185a175a184a1a471a371)) = box27686_10_gram645_run0 := by decide +kernel

private def box27686_10_gram645_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram645_run0.bind (run row27686Orientation.signs 32 0x96b863a864a5608476536453a6906370864096b863a864a5608476536453a6906370864096b863a864a5608476536453a6906370864096b863a864a5608476536453a6906370864096b860847653645363708640608476536453637063a864a57653a69084904390637096b8a97497837653a08163709840864064a581738073607287a1765384a1))).map Grid.toRows)
private def box27686_10_gram645_run32 : Option (Grid 12) := box27686_10_gram645_run32Rows.map Grid.ofRows
private theorem box27686_10_gram645_run32_eq : (box27686_10_gram645_run0.bind (run row27686Orientation.signs 32 0x96b863a864a5608476536453a6906370864096b863a864a5608476536453a6906370864096b863a864a5608476536453a6906370864096b863a864a5608476536453a6906370864096b860847653645363708640608476536453637063a864a57653a69084904390637096b8a97497837653a08163709840864064a581738073607287a1765384a1)) = box27686_10_gram645_run32 := by decide +kernel

private def box27686_10_gram645_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram645_run32.bind (run row27686Orientation.signs 32 0x96b863a864a5608476536453a6906370864096b863a864a5608476536453a6906370864096b863a864a5608476536453a6906370864096b863a864a5608476536453a69063708640))).map Grid.toRows)
private def box27686_10_gram645_run64 : Option (Grid 12) := box27686_10_gram645_run64Rows.map Grid.ofRows
private theorem box27686_10_gram645_run64_eq : (box27686_10_gram645_run32.bind (run row27686Orientation.signs 32 0x96b863a864a5608476536453a6906370864096b863a864a5608476536453a6906370864096b863a864a5608476536453a6906370864096b863a864a5608476536453a69063708640)) = box27686_10_gram645_run64 := by decide +kernel

private def box27686_10_gram645_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram645_run64.bind (run row27686Orientation.signs 4 0x96b863a864a56084))).map Grid.toRows)
private def box27686_10_gram645_run96 : Option (Grid 12) := box27686_10_gram645_run96Rows.map Grid.ofRows
private theorem box27686_10_gram645_run96_eq : (box27686_10_gram645_run64.bind (run row27686Orientation.signs 4 0x96b863a864a56084)) = box27686_10_gram645_run96 := by decide +kernel

private theorem box27686_10_gram645_run : box27686_10_gram643_right.bind (run row27686Orientation.signs 100 0x96b863a864a5608476536453a6906370864096b863a864a5608476536453a6906370864096b863a864a5608476536453a6906370864096b863a864a5608476536453a6906370864096b860847653645363708640608476536453637063a864a57653a69084904390637096b8a97497837653a08163709840864064a581738073607287a1765384a140816451903184906370632081738073a6537653607287a184a1408154715371632061a5a685a983918385738173a0737653607287a185a175a184a1a471a371) = box27686_10_gram645_run96 :=
  run_from_eq row27686Orientation.signs 32 68 0x96b863a864a5608476536453a6906370864096b863a864a5608476536453a6906370864096b863a864a5608476536453a6906370864096b863a864a5608476536453a6906370864096b860847653645363708640608476536453637063a864a57653a69084904390637096b8a97497837653a08163709840864064a581738073607287a1765384a140816451903184906370632081738073a6537653607287a184a1408154715371632061a5a685a983918385738173a0737653607287a185a175a184a1a471a371 box27686_10_gram645_run0_eq (run_from_eq row27686Orientation.signs 32 36 0x96b863a864a5608476536453a6906370864096b863a864a5608476536453a6906370864096b863a864a5608476536453a6906370864096b863a864a5608476536453a6906370864096b860847653645363708640608476536453637063a864a57653a69084904390637096b8a97497837653a08163709840864064a581738073607287a1765384a1 box27686_10_gram645_run32_eq (run_from_eq row27686Orientation.signs 32 4 0x96b863a864a5608476536453a6906370864096b863a864a5608476536453a6906370864096b863a864a5608476536453a6906370864096b863a864a5608476536453a69063708640 box27686_10_gram645_run64_eq (box27686_10_gram645_run96_eq)))

private def box27686_10_gram645_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram645_run96 0 0 3 7 (103635526716087) false).map Grid.toRows)
private def box27686_10_gram645_left : Option (Grid 12) := box27686_10_gram645_leftRows.map Grid.ofRows
private theorem box27686_10_gram645_left_eq : splitChild? row27686Orientation.signs box27686_10_gram645_run96 0 0 3 7 (103635526716087) false = box27686_10_gram645_left := by decide +kernel

private def box27686_10_gram645_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram645_run96 0 0 3 7 (103635526716087) true).map Grid.toRows)
private def box27686_10_gram645_right : Option (Grid 12) := box27686_10_gram645_rightRows.map Grid.ofRows
private theorem box27686_10_gram645_right_eq : splitChild? row27686Orientation.signs box27686_10_gram645_run96 0 0 3 7 (103635526716087) true = box27686_10_gram645_right := by decide +kernel

private def box27686_10_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram645_left.bind (run row27686Orientation.signs 18 0x63b996b8b39898b69675867597838573763295416370327063a860727632a37170313270))).map Grid.toRows)
private def box27686_10_gram646_run0 : Option (Grid 12) := box27686_10_gram646_run0Rows.map Grid.ofRows
private theorem box27686_10_gram646_run0_eq : (box27686_10_gram645_left.bind (run row27686Orientation.signs 18 0x63b996b8b39898b69675867597838573763295416370327063a860727632a37170313270)) = box27686_10_gram646_run0 := by decide +kernel

private theorem box27686_10_gram646_run : box27686_10_gram645_left.bind (run row27686Orientation.signs 18 0x63b996b8b39898b69675867597838573763295416370327063a860727632a37170313270) = box27686_10_gram646_run0 :=
  box27686_10_gram646_run0_eq

def box27686_10_gram646 : Tree 12 := .close 18 0x63b996b8b39898b69675867597838573763295416370327063a860727632a37170313270
private theorem box27686_10_gram646_checked : box27686_10_gram646.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram645_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram646_run (by decide +kernel)

private def box27686_10_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram645_right.bind (run row27686Orientation.signs 31 0x86b996b898b69675867597838573763287a185a195419831973163703270762096b863a8608491838173807364536072a371537143717031a69063708640))).map Grid.toRows)
private def box27686_10_gram647_run0 : Option (Grid 12) := box27686_10_gram647_run0Rows.map Grid.ofRows
private theorem box27686_10_gram647_run0_eq : (box27686_10_gram645_right.bind (run row27686Orientation.signs 31 0x86b996b898b69675867597838573763287a185a195419831973163703270762096b863a8608491838173807364536072a371537143717031a69063708640)) = box27686_10_gram647_run0 := by decide +kernel

private theorem box27686_10_gram647_run : box27686_10_gram645_right.bind (run row27686Orientation.signs 31 0x86b996b898b69675867597838573763287a185a195419831973163703270762096b863a8608491838173807364536072a371537143717031a69063708640) = box27686_10_gram647_run0 :=
  box27686_10_gram647_run0_eq

def box27686_10_gram647 : Tree 12 := .close 31 0x86b996b898b69675867597838573763287a185a195419831973163703270762096b863a8608491838173807364536072a371537143717031a69063708640
private theorem box27686_10_gram647_checked : box27686_10_gram647.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram645_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram647_run (by decide +kernel)

def box27686_10_gram645 : Tree 12 := .split 100 0x96b863a864a5608476536453a6906370864096b863a864a5608476536453a6906370864096b863a864a5608476536453a6906370864096b863a864a5608476536453a6906370864096b860847653645363708640608476536453637063a864a57653a69084904390637096b8a97497837653a08163709840864064a581738073607287a1765384a140816451903184906370632081738073a6537653607287a184a1408154715371632061a5a685a983918385738173a0737653607287a185a175a184a1a471a371 3 7 (103635526716087) box27686_10_gram646 box27686_10_gram647
private theorem box27686_10_gram645_checked : box27686_10_gram645.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram643_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram645_run box27686_10_gram645_left_eq box27686_10_gram645_right_eq box27686_10_gram646_checked box27686_10_gram647_checked

def box27686_10_gram643 : Tree 12 := .split 14 0x7653632084736072765363728571537176518490327075a143717031 1 10 (54015346685615) box27686_10_gram644 box27686_10_gram645
private theorem box27686_10_gram643_checked : box27686_10_gram643.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram641_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram643_run box27686_10_gram643_left_eq box27686_10_gram643_right_eq box27686_10_gram644_checked box27686_10_gram645_checked

def box27686_10_gram641 : Tree 12 := .split 10 0x9183817387a19180983092308173807370313270 1 7 (-30660818386996) box27686_10_gram642 box27686_10_gram643
private theorem box27686_10_gram641_checked : box27686_10_gram641.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram633_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram641_run box27686_10_gram641_left_eq box27686_10_gram641_right_eq box27686_10_gram642_checked box27686_10_gram643_checked

def box27686_10_gram633 : Tree 12 := .split 2 0x70818073 3 7 (97624688250760) box27686_10_gram634 box27686_10_gram641
private theorem box27686_10_gram633_checked : box27686_10_gram633.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram627_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram633_run box27686_10_gram633_left_eq box27686_10_gram633_right_eq box27686_10_gram634_checked box27686_10_gram641_checked

def box27686_10_gram627 : Tree 12 := .split 0 0x0 1 10 (42338082536305) box27686_10_gram628 box27686_10_gram633
private theorem box27686_10_gram627_checked : box27686_10_gram627.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram625_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram627_run box27686_10_gram627_left_eq box27686_10_gram627_right_eq box27686_10_gram628_checked box27686_10_gram633_checked

def box27686_10_gram625 : Tree 12 := .split 2 0x84934371 1 7 (-42338082536306) box27686_10_gram626 box27686_10_gram627
theorem box27686_10_gram625_checked : box27686_10_gram625.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram605_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram625_run box27686_10_gram625_left_eq box27686_10_gram625_right_eq box27686_10_gram626_checked box27686_10_gram627_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
