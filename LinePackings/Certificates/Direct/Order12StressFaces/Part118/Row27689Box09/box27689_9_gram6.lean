module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box09.Bounds

/-! # Gram checks for row 27689 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27689_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram5_left.bind (run row27689Orientation.signs 1 0x8271))).map Grid.toRows)
private def box27689_9_gram6_run0 : Option (Grid 12) := box27689_9_gram6_run0Rows.map Grid.ofRows
private theorem box27689_9_gram6_run0_eq : (box27689_9_gram5_left.bind (run row27689Orientation.signs 1 0x8271)) = box27689_9_gram6_run0 := by decide +kernel

private theorem box27689_9_gram6_run : box27689_9_gram5_left.bind (run row27689Orientation.signs 1 0x8271) = box27689_9_gram6_run0 :=
  box27689_9_gram6_run0_eq

private def box27689_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram6_run0 0 0 3 7 (72551732516032) false).map Grid.toRows)
private def box27689_9_gram6_left : Option (Grid 12) := box27689_9_gram6_leftRows.map Grid.ofRows
private theorem box27689_9_gram6_left_eq : splitChild? row27689Orientation.signs box27689_9_gram6_run0 0 0 3 7 (72551732516032) false = box27689_9_gram6_left := by decide +kernel

private def box27689_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram6_run0 0 0 3 7 (72551732516032) true).map Grid.toRows)
private def box27689_9_gram6_right : Option (Grid 12) := box27689_9_gram6_rightRows.map Grid.ofRows
private theorem box27689_9_gram6_right_eq : splitChild? row27689Orientation.signs box27689_9_gram6_run0 0 0 3 7 (72551732516032) true = box27689_9_gram6_right := by decide +kernel

private def box27689_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram6_left.bind (run row27689Orientation.signs 2 0xb38775a3))).map Grid.toRows)
private def box27689_9_gram7_run0 : Option (Grid 12) := box27689_9_gram7_run0Rows.map Grid.ofRows
private theorem box27689_9_gram7_run0_eq : (box27689_9_gram6_left.bind (run row27689Orientation.signs 2 0xb38775a3)) = box27689_9_gram7_run0 := by decide +kernel

private theorem box27689_9_gram7_run : box27689_9_gram6_left.bind (run row27689Orientation.signs 2 0xb38775a3) = box27689_9_gram7_run0 :=
  box27689_9_gram7_run0_eq

private def box27689_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram7_run0 0 0 1 7 (-91983619744444) false).map Grid.toRows)
private def box27689_9_gram7_left : Option (Grid 12) := box27689_9_gram7_leftRows.map Grid.ofRows
private theorem box27689_9_gram7_left_eq : splitChild? row27689Orientation.signs box27689_9_gram7_run0 0 0 1 7 (-91983619744444) false = box27689_9_gram7_left := by decide +kernel

private def box27689_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram7_run0 0 0 1 7 (-91983619744444) true).map Grid.toRows)
private def box27689_9_gram7_right : Option (Grid 12) := box27689_9_gram7_rightRows.map Grid.ofRows
private theorem box27689_9_gram7_right_eq : splitChild? row27689Orientation.signs box27689_9_gram7_run0 0 0 1 7 (-91983619744444) true = box27689_9_gram7_right := by decide +kernel

private def box27689_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram7_left.bind (run row27689Orientation.signs 4 0xb187437586715471))).map Grid.toRows)
private def box27689_9_gram8_run0 : Option (Grid 12) := box27689_9_gram8_run0Rows.map Grid.ofRows
private theorem box27689_9_gram8_run0_eq : (box27689_9_gram7_left.bind (run row27689Orientation.signs 4 0xb187437586715471)) = box27689_9_gram8_run0 := by decide +kernel

private theorem box27689_9_gram8_run : box27689_9_gram7_left.bind (run row27689Orientation.signs 4 0xb187437586715471) = box27689_9_gram8_run0 :=
  box27689_9_gram8_run0_eq

private def box27689_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram8_run0 0 0 3 7 (50063314234064) false).map Grid.toRows)
private def box27689_9_gram8_left : Option (Grid 12) := box27689_9_gram8_leftRows.map Grid.ofRows
private theorem box27689_9_gram8_left_eq : splitChild? row27689Orientation.signs box27689_9_gram8_run0 0 0 3 7 (50063314234064) false = box27689_9_gram8_left := by decide +kernel

private def box27689_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram8_run0 0 0 3 7 (50063314234064) true).map Grid.toRows)
private def box27689_9_gram8_right : Option (Grid 12) := box27689_9_gram8_rightRows.map Grid.ofRows
private theorem box27689_9_gram8_right_eq : splitChild? row27689Orientation.signs box27689_9_gram8_run0 0 0 3 7 (50063314234064) true = box27689_9_gram8_right := by decide +kernel

private def box27689_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram8_left.bind (run row27689Orientation.signs 23 0x70437051754173415041543143b9b387b394b781b471b174b490b083b0738073403143b9b387b493b08343717031))).map Grid.toRows)
private def box27689_9_gram9_run0 : Option (Grid 12) := box27689_9_gram9_run0Rows.map Grid.ofRows
private theorem box27689_9_gram9_run0_eq : (box27689_9_gram8_left.bind (run row27689Orientation.signs 23 0x70437051754173415041543143b9b387b394b781b471b174b490b083b0738073403143b9b387b493b08343717031)) = box27689_9_gram9_run0 := by decide +kernel

private theorem box27689_9_gram9_run : box27689_9_gram8_left.bind (run row27689Orientation.signs 23 0x70437051754173415041543143b9b387b394b781b471b174b490b083b0738073403143b9b387b493b08343717031) = box27689_9_gram9_run0 :=
  box27689_9_gram9_run0_eq

def box27689_9_gram9 : Tree 12 := .close 23 0x70437051754173415041543143b9b387b394b781b471b174b490b083b0738073403143b9b387b493b08343717031
private theorem box27689_9_gram9_checked : box27689_9_gram9.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box27689_9_gram9_run (by decide +kernel)

private def box27689_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram8_right.bind (run row27689Orientation.signs 32 0x43b9b397b475b375437575a3b573b7815471537173515431974043a7b397b387a387b586a375b17475a38173a453715386b15371735154314031b490974085a743a7a3876185a375b174705475a3b083857381738073a45380535471537173514351543170314031b49085a743a7b387a387a475a37575a3b0838053547153717351435154315031403185a743a7b387a38775a38073a453547153717351435170515431503161a5a685a475a17575a35471537185a7a38797b475a3b49350735371437175317031))).map Grid.toRows)
private def box27689_9_gram10_run0 : Option (Grid 12) := box27689_9_gram10_run0Rows.map Grid.ofRows
private theorem box27689_9_gram10_run0_eq : (box27689_9_gram8_right.bind (run row27689Orientation.signs 32 0x43b9b397b475b375437575a3b573b7815471537173515431974043a7b397b387a387b586a375b17475a38173a453715386b15371735154314031b490974085a743a7a3876185a375b174705475a3b083857381738073a45380535471537173514351543170314031b49085a743a7b387a387a475a37575a3b0838053547153717351435154315031403185a743a7b387a38775a38073a453547153717351435170515431503161a5a685a475a17575a35471537185a7a38797b475a3b49350735371437175317031)) = box27689_9_gram10_run0 := by decide +kernel

private def box27689_9_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram10_run0.bind (run row27689Orientation.signs 32 0x43b9b397b475b375437575a3b573b7815471537173515431974043a7b397b387a387b586a375b17475a38173a453715386b15371735154314031b490974085a743a7a3876185a375b174705475a3b083857381738073a45380535471537173514351543170314031b49085a743a7b387a387a475a37575a3b0838053547153717351435154315031))).map Grid.toRows)
private def box27689_9_gram10_run32 : Option (Grid 12) := box27689_9_gram10_run32Rows.map Grid.ofRows
private theorem box27689_9_gram10_run32_eq : (box27689_9_gram10_run0.bind (run row27689Orientation.signs 32 0x43b9b397b475b375437575a3b573b7815471537173515431974043a7b397b387a387b586a375b17475a38173a453715386b15371735154314031b490974085a743a7a3876185a375b174705475a3b083857381738073a45380535471537173514351543170314031b49085a743a7b387a387a475a37575a3b0838053547153717351435154315031)) = box27689_9_gram10_run32 := by decide +kernel

private def box27689_9_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram10_run32.bind (run row27689Orientation.signs 32 0x43b9b397b475b375437575a3b573b7815471537173515431974043a7b397b387a387b586a375b17475a38173a453715386b15371735154314031b490974085a743a7a3876185a375))).map Grid.toRows)
private def box27689_9_gram10_run64 : Option (Grid 12) := box27689_9_gram10_run64Rows.map Grid.ofRows
private theorem box27689_9_gram10_run64_eq : (box27689_9_gram10_run32.bind (run row27689Orientation.signs 32 0x43b9b397b475b375437575a3b573b7815471537173515431974043a7b397b387a387b586a375b17475a38173a453715386b15371735154314031b490974085a743a7a3876185a375)) = box27689_9_gram10_run64 := by decide +kernel

private def box27689_9_gram10_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram10_run64.bind (run row27689Orientation.signs 4 0x43b9b397b475b375))).map Grid.toRows)
private def box27689_9_gram10_run96 : Option (Grid 12) := box27689_9_gram10_run96Rows.map Grid.ofRows
private theorem box27689_9_gram10_run96_eq : (box27689_9_gram10_run64.bind (run row27689Orientation.signs 4 0x43b9b397b475b375)) = box27689_9_gram10_run96 := by decide +kernel

private theorem box27689_9_gram10_run : box27689_9_gram8_right.bind (run row27689Orientation.signs 100 0x43b9b397b475b375437575a3b573b7815471537173515431974043a7b397b387a387b586a375b17475a38173a453715386b15371735154314031b490974085a743a7a3876185a375b174705475a3b083857381738073a45380535471537173514351543170314031b49085a743a7b387a387a475a37575a3b0838053547153717351435154315031403185a743a7b387a38775a38073a453547153717351435170515431503161a5a685a475a17575a35471537185a7a38797b475a3b49350735371437175317031) = box27689_9_gram10_run96 :=
  run_from_eq row27689Orientation.signs 32 68 0x43b9b397b475b375437575a3b573b7815471537173515431974043a7b397b387a387b586a375b17475a38173a453715386b15371735154314031b490974085a743a7a3876185a375b174705475a3b083857381738073a45380535471537173514351543170314031b49085a743a7b387a387a475a37575a3b0838053547153717351435154315031403185a743a7b387a38775a38073a453547153717351435170515431503161a5a685a475a17575a35471537185a7a38797b475a3b49350735371437175317031 box27689_9_gram10_run0_eq (run_from_eq row27689Orientation.signs 32 36 0x43b9b397b475b375437575a3b573b7815471537173515431974043a7b397b387a387b586a375b17475a38173a453715386b15371735154314031b490974085a743a7a3876185a375b174705475a3b083857381738073a45380535471537173514351543170314031b49085a743a7b387a387a475a37575a3b0838053547153717351435154315031 box27689_9_gram10_run32_eq (run_from_eq row27689Orientation.signs 32 4 0x43b9b397b475b375437575a3b573b7815471537173515431974043a7b397b387a387b586a375b17475a38173a453715386b15371735154314031b490974085a743a7a3876185a375 box27689_9_gram10_run64_eq (box27689_9_gram10_run96_eq)))

def box27689_9_gram10 : Tree 12 := .close 100 0x43b9b397b475b375437575a3b573b7815471537173515431974043a7b397b387a387b586a375b17475a38173a453715386b15371735154314031b490974085a743a7a3876185a375b174705475a3b083857381738073a45380535471537173514351543170314031b49085a743a7b387a387a475a37575a3b0838053547153717351435154315031403185a743a7b387a38775a38073a453547153717351435170515431503161a5a685a475a17575a35471537185a7a38797b475a3b49350735371437175317031
private theorem box27689_9_gram10_checked : box27689_9_gram10.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box27689_9_gram10_run (by decide +kernel)

def box27689_9_gram8 : Tree 12 := .split 4 0xb187437586715471 3 7 (50063314234064) box27689_9_gram9 box27689_9_gram10
private theorem box27689_9_gram8_checked : box27689_9_gram8.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram7_left = true :=
  Tree.checkToFrom_split_eq box27689_9_gram8_run box27689_9_gram8_left_eq box27689_9_gram8_right_eq box27689_9_gram9_checked box27689_9_gram10_checked

private def box27689_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram7_right.bind (run row27689Orientation.signs 3 0x435195415471))).map Grid.toRows)
private def box27689_9_gram11_run0 : Option (Grid 12) := box27689_9_gram11_run0Rows.map Grid.ofRows
private theorem box27689_9_gram11_run0_eq : (box27689_9_gram7_right.bind (run row27689Orientation.signs 3 0x435195415471)) = box27689_9_gram11_run0 := by decide +kernel

private theorem box27689_9_gram11_run : box27689_9_gram7_right.bind (run row27689Orientation.signs 3 0x435195415471) = box27689_9_gram11_run0 :=
  box27689_9_gram11_run0_eq

private def box27689_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram11_run0 0 0 3 7 (50063314234064) false).map Grid.toRows)
private def box27689_9_gram11_left : Option (Grid 12) := box27689_9_gram11_leftRows.map Grid.ofRows
private theorem box27689_9_gram11_left_eq : splitChild? row27689Orientation.signs box27689_9_gram11_run0 0 0 3 7 (50063314234064) false = box27689_9_gram11_left := by decide +kernel

private def box27689_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram11_run0 0 0 3 7 (50063314234064) true).map Grid.toRows)
private def box27689_9_gram11_right : Option (Grid 12) := box27689_9_gram11_rightRows.map Grid.ofRows
private theorem box27689_9_gram11_right_eq : splitChild? row27689Orientation.signs box27689_9_gram11_run0 0 0 3 7 (50063314234064) true = box27689_9_gram11_right := by decide +kernel

private def box27689_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram11_left.bind (run row27689Orientation.signs 18 0x97b4b174b490b083403143b9b387b781b174b490b083403143b9b387b493807343717031))).map Grid.toRows)
private def box27689_9_gram12_run0 : Option (Grid 12) := box27689_9_gram12_run0Rows.map Grid.ofRows
private theorem box27689_9_gram12_run0_eq : (box27689_9_gram11_left.bind (run row27689Orientation.signs 18 0x97b4b174b490b083403143b9b387b781b174b490b083403143b9b387b493807343717031)) = box27689_9_gram12_run0 := by decide +kernel

private theorem box27689_9_gram12_run : box27689_9_gram11_left.bind (run row27689Orientation.signs 18 0x97b4b174b490b083403143b9b387b781b174b490b083403143b9b387b493807343717031) = box27689_9_gram12_run0 :=
  box27689_9_gram12_run0_eq

private def box27689_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram12_run0 0 0 1 7 (-80539250930689) false).map Grid.toRows)
private def box27689_9_gram12_left : Option (Grid 12) := box27689_9_gram12_leftRows.map Grid.ofRows
private theorem box27689_9_gram12_left_eq : splitChild? row27689Orientation.signs box27689_9_gram12_run0 0 0 1 7 (-80539250930689) false = box27689_9_gram12_left := by decide +kernel

private def box27689_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram12_run0 0 0 1 7 (-80539250930689) true).map Grid.toRows)
private def box27689_9_gram12_right : Option (Grid 12) := box27689_9_gram12_rightRows.map Grid.ofRows
private theorem box27689_9_gram12_right_eq : splitChild? row27689Orientation.signs box27689_9_gram12_run0 0 0 1 7 (-80539250930689) true = box27689_9_gram12_right := by decide +kernel

private def box27689_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram12_left.bind (run row27689Orientation.signs 32 0xa1525240542042b7a1b721b752b6b265b174b273a27352732173b781b571547173415341504154314031b490327043b9a3b8b397b097b38752b6b265b17475a3b083527380739043b781b57154717341534170314031b4903270974043b9a3b8b397b097b38752b6b394b17475a3b08380739043b781b571547173414031b490974043b9a3b8b387b187a187b394b17475a3b083ba73b07380739043b78143717031))).map Grid.toRows)
private def box27689_9_gram13_run0 : Option (Grid 12) := box27689_9_gram13_run0Rows.map Grid.ofRows
private theorem box27689_9_gram13_run0_eq : (box27689_9_gram12_left.bind (run row27689Orientation.signs 32 0xa1525240542042b7a1b721b752b6b265b174b273a27352732173b781b571547173415341504154314031b490327043b9a3b8b397b097b38752b6b265b17475a3b083527380739043b781b57154717341534170314031b4903270974043b9a3b8b397b097b38752b6b394b17475a3b08380739043b781b571547173414031b490974043b9a3b8b387b187a187b394b17475a3b083ba73b07380739043b78143717031)) = box27689_9_gram13_run0 := by decide +kernel

private def box27689_9_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram13_run0.bind (run row27689Orientation.signs 32 0xa1525240542042b7a1b721b752b6b265b174b273a27352732173b781b571547173415341504154314031b490327043b9a3b8b397b097b38752b6b265b17475a3b083527380739043b781b57154717341534170314031b4903270974043b9a3b8b397))).map Grid.toRows)
private def box27689_9_gram13_run32 : Option (Grid 12) := box27689_9_gram13_run32Rows.map Grid.ofRows
private theorem box27689_9_gram13_run32_eq : (box27689_9_gram13_run0.bind (run row27689Orientation.signs 32 0xa1525240542042b7a1b721b752b6b265b174b273a27352732173b781b571547173415341504154314031b490327043b9a3b8b397b097b38752b6b265b17475a3b083527380739043b781b57154717341534170314031b4903270974043b9a3b8b397)) = box27689_9_gram13_run32 := by decide +kernel

private def box27689_9_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram13_run32.bind (run row27689Orientation.signs 17 0xa1525240542042b7a1b721b752b6b265b174b273a27352732173b781b57154717341))).map Grid.toRows)
private def box27689_9_gram13_run64 : Option (Grid 12) := box27689_9_gram13_run64Rows.map Grid.ofRows
private theorem box27689_9_gram13_run64_eq : (box27689_9_gram13_run32.bind (run row27689Orientation.signs 17 0xa1525240542042b7a1b721b752b6b265b174b273a27352732173b781b57154717341)) = box27689_9_gram13_run64 := by decide +kernel

private theorem box27689_9_gram13_run : box27689_9_gram12_left.bind (run row27689Orientation.signs 81 0xa1525240542042b7a1b721b752b6b265b174b273a27352732173b781b571547173415341504154314031b490327043b9a3b8b397b097b38752b6b265b17475a3b083527380739043b781b57154717341534170314031b4903270974043b9a3b8b397b097b38752b6b394b17475a3b08380739043b781b571547173414031b490974043b9a3b8b387b187a187b394b17475a3b083ba73b07380739043b78143717031) = box27689_9_gram13_run64 :=
  run_from_eq row27689Orientation.signs 32 49 0xa1525240542042b7a1b721b752b6b265b174b273a27352732173b781b571547173415341504154314031b490327043b9a3b8b397b097b38752b6b265b17475a3b083527380739043b781b57154717341534170314031b4903270974043b9a3b8b397b097b38752b6b394b17475a3b08380739043b781b571547173414031b490974043b9a3b8b387b187a187b394b17475a3b083ba73b07380739043b78143717031 box27689_9_gram13_run0_eq (run_from_eq row27689Orientation.signs 32 17 0xa1525240542042b7a1b721b752b6b265b174b273a27352732173b781b571547173415341504154314031b490327043b9a3b8b397b097b38752b6b265b17475a3b083527380739043b781b57154717341534170314031b4903270974043b9a3b8b397 box27689_9_gram13_run32_eq (box27689_9_gram13_run64_eq))

def box27689_9_gram13 : Tree 12 := .close 81 0xa1525240542042b7a1b721b752b6b265b174b273a27352732173b781b571547173415341504154314031b490327043b9a3b8b397b097b38752b6b265b17475a3b083527380739043b781b57154717341534170314031b4903270974043b9a3b8b397b097b38752b6b394b17475a3b08380739043b781b571547173414031b490974043b9a3b8b387b187a187b394b17475a3b083ba73b07380739043b78143717031
private theorem box27689_9_gram13_checked : box27689_9_gram13.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box27689_9_gram13_run (by decide +kernel)

private def box27689_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram12_right.bind (run row27689Orientation.signs 32 0x5042547142314031502143b942b732b721b7b38752b621a5b175a175b265b17475a3b273a2735273a17321737532b781b571734153415041b490327043b9a3b8b38752b6b175b265b394b17475a3b27352739043b781b5715471734153417031b490327043b9a3b8b38752b6b175b394b17475a3b073b781b5715471734153417031b49043b9a3b8b387b175b394b17475a3b083b0738073904373414031b49043b9a3b8b387b394b083ba7380739043b781b5715471537143717031))).map Grid.toRows)
private def box27689_9_gram14_run0 : Option (Grid 12) := box27689_9_gram14_run0Rows.map Grid.ofRows
private theorem box27689_9_gram14_run0_eq : (box27689_9_gram12_right.bind (run row27689Orientation.signs 32 0x5042547142314031502143b942b732b721b7b38752b621a5b175a175b265b17475a3b273a2735273a17321737532b781b571734153415041b490327043b9a3b8b38752b6b175b265b394b17475a3b27352739043b781b5715471734153417031b490327043b9a3b8b38752b6b175b394b17475a3b073b781b5715471734153417031b49043b9a3b8b387b175b394b17475a3b083b0738073904373414031b49043b9a3b8b387b394b083ba7380739043b781b5715471537143717031)) = box27689_9_gram14_run0 := by decide +kernel

private def box27689_9_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram14_run0.bind (run row27689Orientation.signs 32 0x5042547142314031502143b942b732b721b7b38752b621a5b175a175b265b17475a3b273a2735273a17321737532b781b571734153415041b490327043b9a3b8b38752b6b175b265b394b17475a3b27352739043b781b5715471734153417031b490327043b9a3b8b38752b6b175b394b17475a3b073b781b5715471))).map Grid.toRows)
private def box27689_9_gram14_run32 : Option (Grid 12) := box27689_9_gram14_run32Rows.map Grid.ofRows
private theorem box27689_9_gram14_run32_eq : (box27689_9_gram14_run0.bind (run row27689Orientation.signs 32 0x5042547142314031502143b942b732b721b7b38752b621a5b175a175b265b17475a3b273a2735273a17321737532b781b571734153415041b490327043b9a3b8b38752b6b175b265b394b17475a3b27352739043b781b5715471734153417031b490327043b9a3b8b38752b6b175b394b17475a3b073b781b5715471)) = box27689_9_gram14_run32 := by decide +kernel

private def box27689_9_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram14_run32.bind (run row27689Orientation.signs 30 0x5042547142314031502143b942b732b721b7b38752b621a5b175a175b265b17475a3b273a2735273a17321737532b781b571734153415041b4903270))).map Grid.toRows)
private def box27689_9_gram14_run64 : Option (Grid 12) := box27689_9_gram14_run64Rows.map Grid.ofRows
private theorem box27689_9_gram14_run64_eq : (box27689_9_gram14_run32.bind (run row27689Orientation.signs 30 0x5042547142314031502143b942b732b721b7b38752b621a5b175a175b265b17475a3b273a2735273a17321737532b781b571734153415041b4903270)) = box27689_9_gram14_run64 := by decide +kernel

private theorem box27689_9_gram14_run : box27689_9_gram12_right.bind (run row27689Orientation.signs 94 0x5042547142314031502143b942b732b721b7b38752b621a5b175a175b265b17475a3b273a2735273a17321737532b781b571734153415041b490327043b9a3b8b38752b6b175b265b394b17475a3b27352739043b781b5715471734153417031b490327043b9a3b8b38752b6b175b394b17475a3b073b781b5715471734153417031b49043b9a3b8b387b175b394b17475a3b083b0738073904373414031b49043b9a3b8b387b394b083ba7380739043b781b5715471537143717031) = box27689_9_gram14_run64 :=
  run_from_eq row27689Orientation.signs 32 62 0x5042547142314031502143b942b732b721b7b38752b621a5b175a175b265b17475a3b273a2735273a17321737532b781b571734153415041b490327043b9a3b8b38752b6b175b265b394b17475a3b27352739043b781b5715471734153417031b490327043b9a3b8b38752b6b175b394b17475a3b073b781b5715471734153417031b49043b9a3b8b387b175b394b17475a3b083b0738073904373414031b49043b9a3b8b387b394b083ba7380739043b781b5715471537143717031 box27689_9_gram14_run0_eq (run_from_eq row27689Orientation.signs 32 30 0x5042547142314031502143b942b732b721b7b38752b621a5b175a175b265b17475a3b273a2735273a17321737532b781b571734153415041b490327043b9a3b8b38752b6b175b265b394b17475a3b27352739043b781b5715471734153417031b490327043b9a3b8b38752b6b175b394b17475a3b073b781b5715471 box27689_9_gram14_run32_eq (box27689_9_gram14_run64_eq))

def box27689_9_gram14 : Tree 12 := .close 94 0x5042547142314031502143b942b732b721b7b38752b621a5b175a175b265b17475a3b273a2735273a17321737532b781b571734153415041b490327043b9a3b8b38752b6b175b265b394b17475a3b27352739043b781b5715471734153417031b490327043b9a3b8b38752b6b175b394b17475a3b073b781b5715471734153417031b49043b9a3b8b387b175b394b17475a3b083b0738073904373414031b49043b9a3b8b387b394b083ba7380739043b781b5715471537143717031
private theorem box27689_9_gram14_checked : box27689_9_gram14.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram12_right = true :=
  Tree.checkToFrom_close_eq box27689_9_gram14_run (by decide +kernel)

def box27689_9_gram12 : Tree 12 := .split 18 0x97b4b174b490b083403143b9b387b781b174b490b083403143b9b387b493807343717031 1 7 (-80539250930689) box27689_9_gram13 box27689_9_gram14
private theorem box27689_9_gram12_checked : box27689_9_gram12.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram11_left = true :=
  Tree.checkToFrom_split_eq box27689_9_gram12_run box27689_9_gram12_left_eq box27689_9_gram12_right_eq box27689_9_gram13_checked box27689_9_gram14_checked

private def box27689_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram11_right.bind (run row27689Orientation.signs 3 0xa38750737031))).map Grid.toRows)
private def box27689_9_gram15_run0 : Option (Grid 12) := box27689_9_gram15_run0Rows.map Grid.ofRows
private theorem box27689_9_gram15_run0_eq : (box27689_9_gram11_right.bind (run row27689Orientation.signs 3 0xa38750737031)) = box27689_9_gram15_run0 := by decide +kernel

private theorem box27689_9_gram15_run : box27689_9_gram11_right.bind (run row27689Orientation.signs 3 0xa38750737031) = box27689_9_gram15_run0 :=
  box27689_9_gram15_run0_eq

private def box27689_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram15_run0 0 0 1 7 (-80539250930689) false).map Grid.toRows)
private def box27689_9_gram15_left : Option (Grid 12) := box27689_9_gram15_leftRows.map Grid.ofRows
private theorem box27689_9_gram15_left_eq : splitChild? row27689Orientation.signs box27689_9_gram15_run0 0 0 1 7 (-80539250930689) false = box27689_9_gram15_left := by decide +kernel

private def box27689_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram15_run0 0 0 1 7 (-80539250930689) true).map Grid.toRows)
private def box27689_9_gram15_right : Option (Grid 12) := box27689_9_gram15_rightRows.map Grid.ofRows
private theorem box27689_9_gram15_right_eq : splitChild? row27689Orientation.signs box27689_9_gram15_run0 0 0 1 7 (-80539250930689) true = box27689_9_gram15_right := by decide +kernel

private def box27689_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram15_left.bind (run row27689Orientation.signs 8 0xa4715031a18797b475a3a17386715371))).map Grid.toRows)
private def box27689_9_gram16_run0 : Option (Grid 12) := box27689_9_gram16_run0Rows.map Grid.ofRows
private theorem box27689_9_gram16_run0_eq : (box27689_9_gram15_left.bind (run row27689Orientation.signs 8 0xa4715031a18797b475a3a17386715371)) = box27689_9_gram16_run0 := by decide +kernel

private theorem box27689_9_gram16_run : box27689_9_gram15_left.bind (run row27689Orientation.signs 8 0xa4715031a18797b475a3a17386715371) = box27689_9_gram16_run0 :=
  box27689_9_gram16_run0_eq

private def box27689_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram16_run0 0 0 3 7 (61307523375048) false).map Grid.toRows)
private def box27689_9_gram16_left : Option (Grid 12) := box27689_9_gram16_leftRows.map Grid.ofRows
private theorem box27689_9_gram16_left_eq : splitChild? row27689Orientation.signs box27689_9_gram16_run0 0 0 3 7 (61307523375048) false = box27689_9_gram16_left := by decide +kernel

private def box27689_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram16_run0 0 0 3 7 (61307523375048) true).map Grid.toRows)
private def box27689_9_gram16_right : Option (Grid 12) := box27689_9_gram16_rightRows.map Grid.ofRows
private theorem box27689_9_gram16_right_eq : splitChild? row27689Orientation.signs box27689_9_gram16_run0 0 0 3 7 (61307523375048) true = box27689_9_gram16_right := by decide +kernel

private def box27689_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram16_left.bind (run row27689Orientation.signs 12 0x52b6b573b2735273b39797404031327043a7a38743717031))).map Grid.toRows)
private def box27689_9_gram17_run0 : Option (Grid 12) := box27689_9_gram17_run0Rows.map Grid.ofRows
private theorem box27689_9_gram17_run0_eq : (box27689_9_gram16_left.bind (run row27689Orientation.signs 12 0x52b6b573b2735273b39797404031327043a7a38743717031)) = box27689_9_gram17_run0 := by decide +kernel

private theorem box27689_9_gram17_run : box27689_9_gram16_left.bind (run row27689Orientation.signs 12 0x52b6b573b2735273b39797404031327043a7a38743717031) = box27689_9_gram17_run0 :=
  box27689_9_gram17_run0_eq

def box27689_9_gram17 : Tree 12 := .close 12 0x52b6b573b2735273b39797404031327043a7a38743717031
private theorem box27689_9_gram17_checked : box27689_9_gram17.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram16_left = true :=
  Tree.checkToFrom_close_eq box27689_9_gram17_run (by decide +kernel)

private def box27689_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram16_right.bind (run row27689Orientation.signs 32 0xb176617575a3b19376539143763253714351327063b943a7b3979675a475637575a39543967154715371705154315031762197406185618475a3217391435371705150314031327085a743a7b387a387648575a385738173637254715371437132717051753170313270))).map Grid.toRows)
private def box27689_9_gram18_run0 : Option (Grid 12) := box27689_9_gram18_run0Rows.map Grid.ofRows
private theorem box27689_9_gram18_run0_eq : (box27689_9_gram16_right.bind (run row27689Orientation.signs 32 0xb176617575a3b19376539143763253714351327063b943a7b3979675a475637575a39543967154715371705154315031762197406185618475a3217391435371705150314031327085a743a7b387a387648575a385738173637254715371437132717051753170313270)) = box27689_9_gram18_run0 := by decide +kernel

private def box27689_9_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram18_run0.bind (run row27689Orientation.signs 21 0xb176617575a3b19376539143763253714351327063b943a7b3979675a475637575a39543967154715371))).map Grid.toRows)
private def box27689_9_gram18_run32 : Option (Grid 12) := box27689_9_gram18_run32Rows.map Grid.ofRows
private theorem box27689_9_gram18_run32_eq : (box27689_9_gram18_run0.bind (run row27689Orientation.signs 21 0xb176617575a3b19376539143763253714351327063b943a7b3979675a475637575a39543967154715371)) = box27689_9_gram18_run32 := by decide +kernel

private theorem box27689_9_gram18_run : box27689_9_gram16_right.bind (run row27689Orientation.signs 53 0xb176617575a3b19376539143763253714351327063b943a7b3979675a475637575a39543967154715371705154315031762197406185618475a3217391435371705150314031327085a743a7b387a387648575a385738173637254715371437132717051753170313270) = box27689_9_gram18_run32 :=
  run_from_eq row27689Orientation.signs 32 21 0xb176617575a3b19376539143763253714351327063b943a7b3979675a475637575a39543967154715371705154315031762197406185618475a3217391435371705150314031327085a743a7b387a387648575a385738173637254715371437132717051753170313270 box27689_9_gram18_run0_eq (box27689_9_gram18_run32_eq)

def box27689_9_gram18 : Tree 12 := .close 53 0xb176617575a3b19376539143763253714351327063b943a7b3979675a475637575a39543967154715371705154315031762197406185618475a3217391435371705150314031327085a743a7b387a387648575a385738173637254715371437132717051753170313270
private theorem box27689_9_gram18_checked : box27689_9_gram18.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box27689_9_gram18_run (by decide +kernel)

def box27689_9_gram16 : Tree 12 := .split 8 0xa4715031a18797b475a3a17386715371 3 7 (61307523375048) box27689_9_gram17 box27689_9_gram18
private theorem box27689_9_gram16_checked : box27689_9_gram16.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram15_left = true :=
  Tree.checkToFrom_split_eq box27689_9_gram16_run box27689_9_gram16_left_eq box27689_9_gram16_right_eq box27689_9_gram17_checked box27689_9_gram18_checked

private def box27689_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram15_right.bind (run row27689Orientation.signs 2 0x97b475a3))).map Grid.toRows)
private def box27689_9_gram19_run0 : Option (Grid 12) := box27689_9_gram19_run0Rows.map Grid.ofRows
private theorem box27689_9_gram19_run0_eq : (box27689_9_gram15_right.bind (run row27689Orientation.signs 2 0x97b475a3)) = box27689_9_gram19_run0 := by decide +kernel

private theorem box27689_9_gram19_run : box27689_9_gram15_right.bind (run row27689Orientation.signs 2 0x97b475a3) = box27689_9_gram19_run0 :=
  box27689_9_gram19_run0_eq

private def box27689_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram19_run0 0 0 3 7 (61307523375048) false).map Grid.toRows)
private def box27689_9_gram19_left : Option (Grid 12) := box27689_9_gram19_leftRows.map Grid.ofRows
private theorem box27689_9_gram19_left_eq : splitChild? row27689Orientation.signs box27689_9_gram19_run0 0 0 3 7 (61307523375048) false = box27689_9_gram19_left := by decide +kernel

private def box27689_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram19_run0 0 0 3 7 (61307523375048) true).map Grid.toRows)
private def box27689_9_gram19_right : Option (Grid 12) := box27689_9_gram19_rightRows.map Grid.ofRows
private theorem box27689_9_gram19_right_eq : splitChild? row27689Orientation.signs box27689_9_gram19_run0 0 0 3 7 (61307523375048) true = box27689_9_gram19_right := by decide +kernel

private def box27689_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram19_left.bind (run row27689Orientation.signs 32 0x9031913090b6b076b084608363726072763286b176b1b781b49063b9b1766175b174b072763276b19671b261b49063b96175b072763276b19671b261762163b9617575a376b1967153717621b17561757621617575a376b2b57161a5b265b174a65363525371b4909740914052b6527391439043b571403184a743a7b175b17475a3a4715371b49075a3b083a1732173637240313270b387a387a1878173807343717031))).map Grid.toRows)
private def box27689_9_gram20_run0 : Option (Grid 12) := box27689_9_gram20_run0Rows.map Grid.ofRows
private theorem box27689_9_gram20_run0_eq : (box27689_9_gram19_left.bind (run row27689Orientation.signs 32 0x9031913090b6b076b084608363726072763286b176b1b781b49063b9b1766175b174b072763276b19671b261b49063b96175b072763276b19671b261762163b9617575a376b1967153717621b17561757621617575a376b2b57161a5b265b174a65363525371b4909740914052b6527391439043b571403184a743a7b175b17475a3a4715371b49075a3b083a1732173637240313270b387a387a1878173807343717031)) = box27689_9_gram20_run0 := by decide +kernel

private def box27689_9_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram20_run0.bind (run row27689Orientation.signs 32 0x9031913090b6b076b084608363726072763286b176b1b781b49063b9b1766175b174b072763276b19671b261b49063b96175b072763276b19671b261762163b9617575a376b1967153717621b17561757621617575a376b2b57161a5b265b174a6536352))).map Grid.toRows)
private def box27689_9_gram20_run32 : Option (Grid 12) := box27689_9_gram20_run32Rows.map Grid.ofRows
private theorem box27689_9_gram20_run32_eq : (box27689_9_gram20_run0.bind (run row27689Orientation.signs 32 0x9031913090b6b076b084608363726072763286b176b1b781b49063b9b1766175b174b072763276b19671b261b49063b96175b072763276b19671b261762163b9617575a376b1967153717621b17561757621617575a376b2b57161a5b265b174a6536352)) = box27689_9_gram20_run32 := by decide +kernel

private def box27689_9_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram20_run32.bind (run row27689Orientation.signs 18 0x9031913090b6b076b084608363726072763286b176b1b781b49063b9b1766175b174b072))).map Grid.toRows)
private def box27689_9_gram20_run64 : Option (Grid 12) := box27689_9_gram20_run64Rows.map Grid.ofRows
private theorem box27689_9_gram20_run64_eq : (box27689_9_gram20_run32.bind (run row27689Orientation.signs 18 0x9031913090b6b076b084608363726072763286b176b1b781b49063b9b1766175b174b072)) = box27689_9_gram20_run64 := by decide +kernel

private theorem box27689_9_gram20_run : box27689_9_gram19_left.bind (run row27689Orientation.signs 82 0x9031913090b6b076b084608363726072763286b176b1b781b49063b9b1766175b174b072763276b19671b261b49063b96175b072763276b19671b261762163b9617575a376b1967153717621b17561757621617575a376b2b57161a5b265b174a65363525371b4909740914052b6527391439043b571403184a743a7b175b17475a3a4715371b49075a3b083a1732173637240313270b387a387a1878173807343717031) = box27689_9_gram20_run64 :=
  run_from_eq row27689Orientation.signs 32 50 0x9031913090b6b076b084608363726072763286b176b1b781b49063b9b1766175b174b072763276b19671b261b49063b96175b072763276b19671b261762163b9617575a376b1967153717621b17561757621617575a376b2b57161a5b265b174a65363525371b4909740914052b6527391439043b571403184a743a7b175b17475a3a4715371b49075a3b083a1732173637240313270b387a387a1878173807343717031 box27689_9_gram20_run0_eq (run_from_eq row27689Orientation.signs 32 18 0x9031913090b6b076b084608363726072763286b176b1b781b49063b9b1766175b174b072763276b19671b261b49063b96175b072763276b19671b261762163b9617575a376b1967153717621b17561757621617575a376b2b57161a5b265b174a6536352 box27689_9_gram20_run32_eq (box27689_9_gram20_run64_eq))

def box27689_9_gram20 : Tree 12 := .close 82 0x9031913090b6b076b084608363726072763286b176b1b781b49063b9b1766175b174b072763276b19671b261b49063b96175b072763276b19671b261762163b9617575a376b1967153717621b17561757621617575a376b2b57161a5b265b174a65363525371b4909740914052b6527391439043b571403184a743a7b175b17475a3a4715371b49075a3b083a1732173637240313270b387a387a1878173807343717031
private theorem box27689_9_gram20_checked : box27689_9_gram20.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram19_left = true :=
  Tree.checkToFrom_close_eq box27689_9_gram20_run (by decide +kernel)

private def box27689_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram19_right.bind (run row27689Orientation.signs 32 0xb074b0646493968370b26372607286b176b1b281b261b490327063b8b17664856175b084b174b07286b176b1b26186217621b490b1766175b07276b1b261705150317621b175617575a3b083b5738573827321738073857154715371762132709840617575a3b19321735371705150313270914061a575a38073a6539143537170515031403184a743a7637575a36372a47153713270b387a387a18775a38173537143717031))).map Grid.toRows)
private def box27689_9_gram21_run0 : Option (Grid 12) := box27689_9_gram21_run0Rows.map Grid.ofRows
private theorem box27689_9_gram21_run0_eq : (box27689_9_gram19_right.bind (run row27689Orientation.signs 32 0xb074b0646493968370b26372607286b176b1b281b261b490327063b8b17664856175b084b174b07286b176b1b26186217621b490b1766175b07276b1b261705150317621b175617575a3b083b5738573827321738073857154715371762132709840617575a3b19321735371705150313270914061a575a38073a6539143537170515031403184a743a7637575a36372a47153713270b387a387a18775a38173537143717031)) = box27689_9_gram21_run0 := by decide +kernel

private def box27689_9_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram21_run0.bind (run row27689Orientation.signs 32 0xb074b0646493968370b26372607286b176b1b281b261b490327063b8b17664856175b084b174b07286b176b1b26186217621b490b1766175b07276b1b261705150317621b175617575a3b083b5738573827321738073857154715371762132709840617575a3))).map Grid.toRows)
private def box27689_9_gram21_run32 : Option (Grid 12) := box27689_9_gram21_run32Rows.map Grid.ofRows
private theorem box27689_9_gram21_run32_eq : (box27689_9_gram21_run0.bind (run row27689Orientation.signs 32 0xb074b0646493968370b26372607286b176b1b281b261b490327063b8b17664856175b084b174b07286b176b1b26186217621b490b1766175b07276b1b261705150317621b175617575a3b083b5738573827321738073857154715371762132709840617575a3)) = box27689_9_gram21_run32 := by decide +kernel

private def box27689_9_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram21_run32.bind (run row27689Orientation.signs 19 0xb074b0646493968370b26372607286b176b1b281b261b490327063b8b17664856175b084b174))).map Grid.toRows)
private def box27689_9_gram21_run64 : Option (Grid 12) := box27689_9_gram21_run64Rows.map Grid.ofRows
private theorem box27689_9_gram21_run64_eq : (box27689_9_gram21_run32.bind (run row27689Orientation.signs 19 0xb074b0646493968370b26372607286b176b1b281b261b490327063b8b17664856175b084b174)) = box27689_9_gram21_run64 := by decide +kernel

private theorem box27689_9_gram21_run : box27689_9_gram19_right.bind (run row27689Orientation.signs 83 0xb074b0646493968370b26372607286b176b1b281b261b490327063b8b17664856175b084b174b07286b176b1b26186217621b490b1766175b07276b1b261705150317621b175617575a3b083b5738573827321738073857154715371762132709840617575a3b19321735371705150313270914061a575a38073a6539143537170515031403184a743a7637575a36372a47153713270b387a387a18775a38173537143717031) = box27689_9_gram21_run64 :=
  run_from_eq row27689Orientation.signs 32 51 0xb074b0646493968370b26372607286b176b1b281b261b490327063b8b17664856175b084b174b07286b176b1b26186217621b490b1766175b07276b1b261705150317621b175617575a3b083b5738573827321738073857154715371762132709840617575a3b19321735371705150313270914061a575a38073a6539143537170515031403184a743a7637575a36372a47153713270b387a387a18775a38173537143717031 box27689_9_gram21_run0_eq (run_from_eq row27689Orientation.signs 32 19 0xb074b0646493968370b26372607286b176b1b281b261b490327063b8b17664856175b084b174b07286b176b1b26186217621b490b1766175b07276b1b261705150317621b175617575a3b083b5738573827321738073857154715371762132709840617575a3 box27689_9_gram21_run32_eq (box27689_9_gram21_run64_eq))

def box27689_9_gram21 : Tree 12 := .close 83 0xb074b0646493968370b26372607286b176b1b281b261b490327063b8b17664856175b084b174b07286b176b1b26186217621b490b1766175b07276b1b261705150317621b175617575a3b083b5738573827321738073857154715371762132709840617575a3b19321735371705150313270914061a575a38073a6539143537170515031403184a743a7637575a36372a47153713270b387a387a18775a38173537143717031
private theorem box27689_9_gram21_checked : box27689_9_gram21.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram19_right = true :=
  Tree.checkToFrom_close_eq box27689_9_gram21_run (by decide +kernel)

def box27689_9_gram19 : Tree 12 := .split 2 0x97b475a3 3 7 (61307523375048) box27689_9_gram20 box27689_9_gram21
private theorem box27689_9_gram19_checked : box27689_9_gram19.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram15_right = true :=
  Tree.checkToFrom_split_eq box27689_9_gram19_run box27689_9_gram19_left_eq box27689_9_gram19_right_eq box27689_9_gram20_checked box27689_9_gram21_checked

def box27689_9_gram15 : Tree 12 := .split 3 0xa38750737031 1 7 (-80539250930689) box27689_9_gram16 box27689_9_gram19
private theorem box27689_9_gram15_checked : box27689_9_gram15.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram11_right = true :=
  Tree.checkToFrom_split_eq box27689_9_gram15_run box27689_9_gram15_left_eq box27689_9_gram15_right_eq box27689_9_gram16_checked box27689_9_gram19_checked

def box27689_9_gram11 : Tree 12 := .split 3 0x435195415471 3 7 (50063314234064) box27689_9_gram12 box27689_9_gram15
private theorem box27689_9_gram11_checked : box27689_9_gram11.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram7_right = true :=
  Tree.checkToFrom_split_eq box27689_9_gram11_run box27689_9_gram11_left_eq box27689_9_gram11_right_eq box27689_9_gram12_checked box27689_9_gram15_checked

def box27689_9_gram7 : Tree 12 := .split 2 0xb38775a3 1 7 (-91983619744444) box27689_9_gram8 box27689_9_gram11
private theorem box27689_9_gram7_checked : box27689_9_gram7.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box27689_9_gram7_run box27689_9_gram7_left_eq box27689_9_gram7_right_eq box27689_9_gram8_checked box27689_9_gram11_checked

private def box27689_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram6_right.bind (run row27689Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27689_9_gram22_run0 : Option (Grid 12) := box27689_9_gram22_run0Rows.map Grid.ofRows
private theorem box27689_9_gram22_run0_eq : (box27689_9_gram6_right.bind (run row27689Orientation.signs 1 0x3271)) = box27689_9_gram22_run0 := by decide +kernel

private theorem box27689_9_gram22_run : box27689_9_gram6_right.bind (run row27689Orientation.signs 1 0x3271) = box27689_9_gram22_run0 :=
  box27689_9_gram22_run0_eq

private def box27689_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram22_run0 0 0 1 7 (-91983619744444) false).map Grid.toRows)
private def box27689_9_gram22_left : Option (Grid 12) := box27689_9_gram22_leftRows.map Grid.ofRows
private theorem box27689_9_gram22_left_eq : splitChild? row27689Orientation.signs box27689_9_gram22_run0 0 0 1 7 (-91983619744444) false = box27689_9_gram22_left := by decide +kernel

private def box27689_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram22_run0 0 0 1 7 (-91983619744444) true).map Grid.toRows)
private def box27689_9_gram22_right : Option (Grid 12) := box27689_9_gram22_rightRows.map Grid.ofRows
private theorem box27689_9_gram22_right_eq : splitChild? row27689Orientation.signs box27689_9_gram22_run0 0 0 1 7 (-91983619744444) true = box27689_9_gram22_right := by decide +kernel

private def box27689_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram22_left.bind (run row27689Orientation.signs 6 0xa37575a375a885a7a3877531))).map Grid.toRows)
private def box27689_9_gram23_run0 : Option (Grid 12) := box27689_9_gram23_run0Rows.map Grid.ofRows
private theorem box27689_9_gram23_run0_eq : (box27689_9_gram22_left.bind (run row27689Orientation.signs 6 0xa37575a375a885a7a3877531)) = box27689_9_gram23_run0 := by decide +kernel

private theorem box27689_9_gram23_run : box27689_9_gram22_left.bind (run row27689Orientation.signs 6 0xa37575a375a885a7a3877531) = box27689_9_gram23_run0 :=
  box27689_9_gram23_run0_eq

def box27689_9_gram23 : Tree 12 := .close 6 0xa37575a375a885a7a3877531
private theorem box27689_9_gram23_checked : box27689_9_gram23.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram22_left = true :=
  Tree.checkToFrom_close_eq box27689_9_gram23_run (by decide +kernel)

private theorem box27689_9_gram24_run : box27689_9_gram22_right.bind (run row27689Orientation.signs 0 0x0) = box27689_9_gram22_right :=
  run_from_zero row27689Orientation.signs 0 box27689_9_gram22_right

private def box27689_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram22_right 0 0 3 7 (95040150798000) false).map Grid.toRows)
private def box27689_9_gram24_left : Option (Grid 12) := box27689_9_gram24_leftRows.map Grid.ofRows
private theorem box27689_9_gram24_left_eq : splitChild? row27689Orientation.signs box27689_9_gram22_right 0 0 3 7 (95040150798000) false = box27689_9_gram24_left := by decide +kernel

private def box27689_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram22_right 0 0 3 7 (95040150798000) true).map Grid.toRows)
private def box27689_9_gram24_right : Option (Grid 12) := box27689_9_gram24_rightRows.map Grid.ofRows
private theorem box27689_9_gram24_right_eq : splitChild? row27689Orientation.signs box27689_9_gram22_right 0 0 3 7 (95040150798000) true = box27689_9_gram24_right := by decide +kernel

private def box27689_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram24_left.bind (run row27689Orientation.signs 32 0x75a353717351a387637575a37351a38775a353717351a38775a353717351a38775a353717351a38775a353717351a38775a353717351a38775a36372537173513270a38775a3537173517051503175a35073537175a3a387a187))).map Grid.toRows)
private def box27689_9_gram25_run0 : Option (Grid 12) := box27689_9_gram25_run0Rows.map Grid.ofRows
private theorem box27689_9_gram25_run0_eq : (box27689_9_gram24_left.bind (run row27689Orientation.signs 32 0x75a353717351a387637575a37351a38775a353717351a38775a353717351a38775a353717351a38775a353717351a38775a353717351a38775a36372537173513270a38775a3537173517051503175a35073537175a3a387a187)) = box27689_9_gram25_run0 := by decide +kernel

private def box27689_9_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram25_run0.bind (run row27689Orientation.signs 13 0x75a353717351a387637575a37351a38775a353717351a38775a3))).map Grid.toRows)
private def box27689_9_gram25_run32 : Option (Grid 12) := box27689_9_gram25_run32Rows.map Grid.ofRows
private theorem box27689_9_gram25_run32_eq : (box27689_9_gram25_run0.bind (run row27689Orientation.signs 13 0x75a353717351a387637575a37351a38775a353717351a38775a3)) = box27689_9_gram25_run32 := by decide +kernel

private theorem box27689_9_gram25_run : box27689_9_gram24_left.bind (run row27689Orientation.signs 45 0x75a353717351a387637575a37351a38775a353717351a38775a353717351a38775a353717351a38775a353717351a38775a353717351a38775a36372537173513270a38775a3537173517051503175a35073537175a3a387a187) = box27689_9_gram25_run32 :=
  run_from_eq row27689Orientation.signs 32 13 0x75a353717351a387637575a37351a38775a353717351a38775a353717351a38775a353717351a38775a353717351a38775a353717351a38775a36372537173513270a38775a3537173517051503175a35073537175a3a387a187 box27689_9_gram25_run0_eq (box27689_9_gram25_run32_eq)

private def box27689_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram25_run32 0 0 1 7 (-80539250930689) false).map Grid.toRows)
private def box27689_9_gram25_left : Option (Grid 12) := box27689_9_gram25_leftRows.map Grid.ofRows
private theorem box27689_9_gram25_left_eq : splitChild? row27689Orientation.signs box27689_9_gram25_run32 0 0 1 7 (-80539250930689) false = box27689_9_gram25_left := by decide +kernel

private def box27689_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram25_run32 0 0 1 7 (-80539250930689) true).map Grid.toRows)
private def box27689_9_gram25_right : Option (Grid 12) := box27689_9_gram25_rightRows.map Grid.ofRows
private theorem box27689_9_gram25_right_eq : splitChild? row27689Orientation.signs box27689_9_gram25_run32 0 0 1 7 (-80539250930689) true = box27689_9_gram25_right := by decide +kernel

private def box27689_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram25_left.bind (run row27689Orientation.signs 4 0xa753537173517531))).map Grid.toRows)
private def box27689_9_gram26_run0 : Option (Grid 12) := box27689_9_gram26_run0Rows.map Grid.ofRows
private theorem box27689_9_gram26_run0_eq : (box27689_9_gram25_left.bind (run row27689Orientation.signs 4 0xa753537173517531)) = box27689_9_gram26_run0 := by decide +kernel

private theorem box27689_9_gram26_run : box27689_9_gram25_left.bind (run row27689Orientation.signs 4 0xa753537173517531) = box27689_9_gram26_run0 :=
  box27689_9_gram26_run0_eq

def box27689_9_gram26 : Tree 12 := .close 4 0xa753537173517531
private theorem box27689_9_gram26_checked : box27689_9_gram26.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram25_left = true :=
  Tree.checkToFrom_close_eq box27689_9_gram26_run (by decide +kernel)

private def box27689_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram25_right.bind (run row27689Orientation.signs 32 0xb574b562b2815471b2618261b490215052b6b576b1767685617575a3b193b083b573857382735273817380539143b372b07286b1b28185715371b26173514351705150314031862176213270a387b176b175617575a3b19382738173217380739143547153717351435170517031503176213270a387b375617575a3b57321735471537173517051703150313270a38761a5b37575a3a653a153537143717351705170315031))).map Grid.toRows)
private def box27689_9_gram27_run0 : Option (Grid 12) := box27689_9_gram27_run0Rows.map Grid.ofRows
private theorem box27689_9_gram27_run0_eq : (box27689_9_gram25_right.bind (run row27689Orientation.signs 32 0xb574b562b2815471b2618261b490215052b6b576b1767685617575a3b193b083b573857382735273817380539143b372b07286b1b28185715371b26173514351705150314031862176213270a387b176b175617575a3b19382738173217380739143547153717351435170517031503176213270a387b375617575a3b57321735471537173517051703150313270a38761a5b37575a3a653a153537143717351705170315031)) = box27689_9_gram27_run0 := by decide +kernel

private def box27689_9_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram27_run0.bind (run row27689Orientation.signs 32 0xb574b562b2815471b2618261b490215052b6b576b1767685617575a3b193b083b573857382735273817380539143b372b07286b1b28185715371b26173514351705150314031862176213270a387b176b175617575a3b1938273817321738073914354715371))).map Grid.toRows)
private def box27689_9_gram27_run32 : Option (Grid 12) := box27689_9_gram27_run32Rows.map Grid.ofRows
private theorem box27689_9_gram27_run32_eq : (box27689_9_gram27_run0.bind (run row27689Orientation.signs 32 0xb574b562b2815471b2618261b490215052b6b576b1767685617575a3b193b083b573857382735273817380539143b372b07286b1b28185715371b26173514351705150314031862176213270a387b176b175617575a3b1938273817321738073914354715371)) = box27689_9_gram27_run32 := by decide +kernel

private def box27689_9_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram27_run32.bind (run row27689Orientation.signs 19 0xb574b562b2815471b2618261b490215052b6b576b1767685617575a3b193b083b57385738273))).map Grid.toRows)
private def box27689_9_gram27_run64 : Option (Grid 12) := box27689_9_gram27_run64Rows.map Grid.ofRows
private theorem box27689_9_gram27_run64_eq : (box27689_9_gram27_run32.bind (run row27689Orientation.signs 19 0xb574b562b2815471b2618261b490215052b6b576b1767685617575a3b193b083b57385738273)) = box27689_9_gram27_run64 := by decide +kernel

private theorem box27689_9_gram27_run : box27689_9_gram25_right.bind (run row27689Orientation.signs 83 0xb574b562b2815471b2618261b490215052b6b576b1767685617575a3b193b083b573857382735273817380539143b372b07286b1b28185715371b26173514351705150314031862176213270a387b176b175617575a3b19382738173217380739143547153717351435170517031503176213270a387b375617575a3b57321735471537173517051703150313270a38761a5b37575a3a653a153537143717351705170315031) = box27689_9_gram27_run64 :=
  run_from_eq row27689Orientation.signs 32 51 0xb574b562b2815471b2618261b490215052b6b576b1767685617575a3b193b083b573857382735273817380539143b372b07286b1b28185715371b26173514351705150314031862176213270a387b176b175617575a3b19382738173217380739143547153717351435170517031503176213270a387b375617575a3b57321735471537173517051703150313270a38761a5b37575a3a653a153537143717351705170315031 box27689_9_gram27_run0_eq (run_from_eq row27689Orientation.signs 32 19 0xb574b562b2815471b2618261b490215052b6b576b1767685617575a3b193b083b573857382735273817380539143b372b07286b1b28185715371b26173514351705150314031862176213270a387b176b175617575a3b1938273817321738073914354715371 box27689_9_gram27_run32_eq (box27689_9_gram27_run64_eq))

def box27689_9_gram27 : Tree 12 := .close 83 0xb574b562b2815471b2618261b490215052b6b576b1767685617575a3b193b083b573857382735273817380539143b372b07286b1b28185715371b26173514351705150314031862176213270a387b176b175617575a3b19382738173217380739143547153717351435170517031503176213270a387b375617575a3b57321735471537173517051703150313270a38761a5b37575a3a653a153537143717351705170315031
private theorem box27689_9_gram27_checked : box27689_9_gram27.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram25_right = true :=
  Tree.checkToFrom_close_eq box27689_9_gram27_run (by decide +kernel)

def box27689_9_gram25 : Tree 12 := .split 45 0x75a353717351a387637575a37351a38775a353717351a38775a353717351a38775a353717351a38775a353717351a38775a353717351a38775a36372537173513270a38775a3537173517051503175a35073537175a3a387a187 1 7 (-80539250930689) box27689_9_gram26 box27689_9_gram27
private theorem box27689_9_gram25_checked : box27689_9_gram25.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram24_left = true :=
  Tree.checkToFrom_split_eq box27689_9_gram25_run box27689_9_gram25_left_eq box27689_9_gram25_right_eq box27689_9_gram26_checked box27689_9_gram27_checked

private def box27689_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram24_right.bind (run row27689Orientation.signs 6 0xa37575a375a885a7a3877531))).map Grid.toRows)
private def box27689_9_gram28_run0 : Option (Grid 12) := box27689_9_gram28_run0Rows.map Grid.ofRows
private theorem box27689_9_gram28_run0_eq : (box27689_9_gram24_right.bind (run row27689Orientation.signs 6 0xa37575a375a885a7a3877531)) = box27689_9_gram28_run0 := by decide +kernel

private theorem box27689_9_gram28_run : box27689_9_gram24_right.bind (run row27689Orientation.signs 6 0xa37575a375a885a7a3877531) = box27689_9_gram28_run0 :=
  box27689_9_gram28_run0_eq

def box27689_9_gram28 : Tree 12 := .close 6 0xa37575a375a885a7a3877531
private theorem box27689_9_gram28_checked : box27689_9_gram28.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram24_right = true :=
  Tree.checkToFrom_close_eq box27689_9_gram28_run (by decide +kernel)

def box27689_9_gram24 : Tree 12 := .split 0 0x0 3 7 (95040150798000) box27689_9_gram25 box27689_9_gram28
private theorem box27689_9_gram24_checked : box27689_9_gram24.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram22_right = true :=
  Tree.checkToFrom_split_eq box27689_9_gram24_run box27689_9_gram24_left_eq box27689_9_gram24_right_eq box27689_9_gram25_checked box27689_9_gram28_checked

def box27689_9_gram22 : Tree 12 := .split 1 0x3271 1 7 (-91983619744444) box27689_9_gram23 box27689_9_gram24
private theorem box27689_9_gram22_checked : box27689_9_gram22.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box27689_9_gram22_run box27689_9_gram22_left_eq box27689_9_gram22_right_eq box27689_9_gram23_checked box27689_9_gram24_checked

def box27689_9_gram6 : Tree 12 := .split 1 0x8271 3 7 (72551732516032) box27689_9_gram7 box27689_9_gram22
theorem box27689_9_gram6_checked : box27689_9_gram6.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box27689_9_gram6_run box27689_9_gram6_left_eq box27689_9_gram6_right_eq box27689_9_gram7_checked box27689_9_gram22_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
