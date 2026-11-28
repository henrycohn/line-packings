module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box08.Bounds

/-! # Gram checks for row 27689 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27689_8_gram6_run : box27689_8_gram5_left.bind (run row27689Orientation.signs 0 0x0) = box27689_8_gram5_left :=
  run_from_zero row27689Orientation.signs 0 box27689_8_gram5_left

private def box27689_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram5_left 0 0 3 7 (71693881273668) false).map Grid.toRows)
private def box27689_8_gram6_left : Option (Grid 12) := box27689_8_gram6_leftRows.map Grid.ofRows
private theorem box27689_8_gram6_left_eq : splitChild? row27689Orientation.signs box27689_8_gram5_left 0 0 3 7 (71693881273668) false = box27689_8_gram6_left := by decide +kernel

private def box27689_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram5_left 0 0 3 7 (71693881273668) true).map Grid.toRows)
private def box27689_8_gram6_right : Option (Grid 12) := box27689_8_gram6_rightRows.map Grid.ofRows
private theorem box27689_8_gram6_right_eq : splitChild? row27689Orientation.signs box27689_8_gram5_left 0 0 3 7 (71693881273668) true = box27689_8_gram6_right := by decide +kernel

private def box27689_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram6_left.bind (run row27689Orientation.signs 2 0xb38775a3))).map Grid.toRows)
private def box27689_8_gram7_run0 : Option (Grid 12) := box27689_8_gram7_run0Rows.map Grid.ofRows
private theorem box27689_8_gram7_run0_eq : (box27689_8_gram6_left.bind (run row27689Orientation.signs 2 0xb38775a3)) = box27689_8_gram7_run0 := by decide +kernel

private theorem box27689_8_gram7_run : box27689_8_gram6_left.bind (run row27689Orientation.signs 2 0xb38775a3) = box27689_8_gram7_run0 :=
  box27689_8_gram7_run0_eq

private def box27689_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram7_run0 0 0 1 7 (-91561698861648) false).map Grid.toRows)
private def box27689_8_gram7_left : Option (Grid 12) := box27689_8_gram7_leftRows.map Grid.ofRows
private theorem box27689_8_gram7_left_eq : splitChild? row27689Orientation.signs box27689_8_gram7_run0 0 0 1 7 (-91561698861648) false = box27689_8_gram7_left := by decide +kernel

private def box27689_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram7_run0 0 0 1 7 (-91561698861648) true).map Grid.toRows)
private def box27689_8_gram7_right : Option (Grid 12) := box27689_8_gram7_rightRows.map Grid.ofRows
private theorem box27689_8_gram7_right_eq : splitChild? row27689Orientation.signs box27689_8_gram7_run0 0 0 1 7 (-91561698861648) true = box27689_8_gram7_right := by decide +kernel

private def box27689_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram7_left.bind (run row27689Orientation.signs 4 0xb187437586715471))).map Grid.toRows)
private def box27689_8_gram8_run0 : Option (Grid 12) := box27689_8_gram8_run0Rows.map Grid.ofRows
private theorem box27689_8_gram8_run0_eq : (box27689_8_gram7_left.bind (run row27689Orientation.signs 4 0xb187437586715471)) = box27689_8_gram8_run0 := by decide +kernel

private theorem box27689_8_gram8_run : box27689_8_gram7_left.bind (run row27689Orientation.signs 4 0xb187437586715471) = box27689_8_gram8_run0 :=
  box27689_8_gram8_run0_eq

private def box27689_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram8_run0 0 0 3 7 (49124060435795) false).map Grid.toRows)
private def box27689_8_gram8_left : Option (Grid 12) := box27689_8_gram8_leftRows.map Grid.ofRows
private theorem box27689_8_gram8_left_eq : splitChild? row27689Orientation.signs box27689_8_gram8_run0 0 0 3 7 (49124060435795) false = box27689_8_gram8_left := by decide +kernel

private def box27689_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram8_run0 0 0 3 7 (49124060435795) true).map Grid.toRows)
private def box27689_8_gram8_right : Option (Grid 12) := box27689_8_gram8_rightRows.map Grid.ofRows
private theorem box27689_8_gram8_right_eq : splitChild? row27689Orientation.signs box27689_8_gram8_run0 0 0 3 7 (49124060435795) true = box27689_8_gram8_right := by decide +kernel

private def box27689_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram8_left.bind (run row27689Orientation.signs 15 0x43b9b394b471b174b490b083b0738073403143b9b387b493b08343717031))).map Grid.toRows)
private def box27689_8_gram9_run0 : Option (Grid 12) := box27689_8_gram9_run0Rows.map Grid.ofRows
private theorem box27689_8_gram9_run0_eq : (box27689_8_gram8_left.bind (run row27689Orientation.signs 15 0x43b9b394b471b174b490b083b0738073403143b9b387b493b08343717031)) = box27689_8_gram9_run0 := by decide +kernel

private theorem box27689_8_gram9_run : box27689_8_gram8_left.bind (run row27689Orientation.signs 15 0x43b9b394b471b174b490b083b0738073403143b9b387b493b08343717031) = box27689_8_gram9_run0 :=
  box27689_8_gram9_run0_eq

def box27689_8_gram9 : Tree 12 := .close 15 0x43b9b394b471b174b490b083b0738073403143b9b387b493b08343717031
private theorem box27689_8_gram9_checked : box27689_8_gram9.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box27689_8_gram9_run (by decide +kernel)

private def box27689_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram8_right.bind (run row27689Orientation.signs 32 0x43b9b397b475b3754375975475a3b573b7815471537173515431a3b843a7b397b387a38795b6b5869685a375b17475a3a45386b19671547153717351b4909840974085a743a7b097a387768561854375b174705475a3ba93b08385738173a4538053914386b1547153717351543170314031b490a94097409540a9b885a743a7b387a387618575a3b193b083ba739873b573857391738173a0738073a453805391435471537173514351a05170515431703150314031984085a743a7b387a387a47584754375a1758175805475a385735471537173515431403143a761a5a685a475a17575a385a7a38797b4957475a3b493807350735371437175317031))).map Grid.toRows)
private def box27689_8_gram10_run0 : Option (Grid 12) := box27689_8_gram10_run0Rows.map Grid.ofRows
private theorem box27689_8_gram10_run0_eq : (box27689_8_gram8_right.bind (run row27689Orientation.signs 32 0x43b9b397b475b3754375975475a3b573b7815471537173515431a3b843a7b397b387a38795b6b5869685a375b17475a3a45386b19671547153717351b4909840974085a743a7b097a387768561854375b174705475a3ba93b08385738173a4538053914386b1547153717351543170314031b490a94097409540a9b885a743a7b387a387618575a3b193b083ba739873b573857391738173a0738073a453805391435471537173514351a05170515431703150314031984085a743a7b387a387a47584754375a1758175805475a385735471537173515431403143a761a5a685a475a17575a385a7a38797b4957475a3b493807350735371437175317031)) = box27689_8_gram10_run0 := by decide +kernel

private def box27689_8_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram10_run0.bind (run row27689Orientation.signs 32 0x43b9b397b475b3754375975475a3b573b7815471537173515431a3b843a7b397b387a38795b6b5869685a375b17475a3a45386b19671547153717351b4909840974085a743a7b097a387768561854375b174705475a3ba93b08385738173a4538053914386b1547153717351543170314031b490a94097409540a9b885a743a7b387a387618575a3b193b083ba739873b573857391738173a0738073a453805391435471537173514351a05170515431703150314031984085a743a7b387))).map Grid.toRows)
private def box27689_8_gram10_run32 : Option (Grid 12) := box27689_8_gram10_run32Rows.map Grid.ofRows
private theorem box27689_8_gram10_run32_eq : (box27689_8_gram10_run0.bind (run row27689Orientation.signs 32 0x43b9b397b475b3754375975475a3b573b7815471537173515431a3b843a7b397b387a38795b6b5869685a375b17475a3a45386b19671547153717351b4909840974085a743a7b097a387768561854375b174705475a3ba93b08385738173a4538053914386b1547153717351543170314031b490a94097409540a9b885a743a7b387a387618575a3b193b083ba739873b573857391738173a0738073a453805391435471537173514351a05170515431703150314031984085a743a7b387)) = box27689_8_gram10_run32 := by decide +kernel

private def box27689_8_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram10_run32.bind (run row27689Orientation.signs 32 0x43b9b397b475b3754375975475a3b573b7815471537173515431a3b843a7b397b387a38795b6b5869685a375b17475a3a45386b19671547153717351b4909840974085a743a7b097a387768561854375b174705475a3ba93b08385738173a4538053914386b1547153717351543170314031b490a94097409540a9b885a7))).map Grid.toRows)
private def box27689_8_gram10_run64 : Option (Grid 12) := box27689_8_gram10_run64Rows.map Grid.ofRows
private theorem box27689_8_gram10_run64_eq : (box27689_8_gram10_run32.bind (run row27689Orientation.signs 32 0x43b9b397b475b3754375975475a3b573b7815471537173515431a3b843a7b397b387a38795b6b5869685a375b17475a3a45386b19671547153717351b4909840974085a743a7b097a387768561854375b174705475a3ba93b08385738173a4538053914386b1547153717351543170314031b490a94097409540a9b885a7)) = box27689_8_gram10_run64 := by decide +kernel

private def box27689_8_gram10_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram10_run64.bind (run row27689Orientation.signs 31 0x43b9b397b475b3754375975475a3b573b7815471537173515431a3b843a7b397b387a38795b6b5869685a375b17475a3a45386b19671547153717351b490))).map Grid.toRows)
private def box27689_8_gram10_run96 : Option (Grid 12) := box27689_8_gram10_run96Rows.map Grid.ofRows
private theorem box27689_8_gram10_run96_eq : (box27689_8_gram10_run64.bind (run row27689Orientation.signs 31 0x43b9b397b475b3754375975475a3b573b7815471537173515431a3b843a7b397b387a38795b6b5869685a375b17475a3a45386b19671547153717351b490)) = box27689_8_gram10_run96 := by decide +kernel

private theorem box27689_8_gram10_run : box27689_8_gram8_right.bind (run row27689Orientation.signs 127 0x43b9b397b475b3754375975475a3b573b7815471537173515431a3b843a7b397b387a38795b6b5869685a375b17475a3a45386b19671547153717351b4909840974085a743a7b097a387768561854375b174705475a3ba93b08385738173a4538053914386b1547153717351543170314031b490a94097409540a9b885a743a7b387a387618575a3b193b083ba739873b573857391738173a0738073a453805391435471537173514351a05170515431703150314031984085a743a7b387a387a47584754375a1758175805475a385735471537173515431403143a761a5a685a475a17575a385a7a38797b4957475a3b493807350735371437175317031) = box27689_8_gram10_run96 :=
  run_from_eq row27689Orientation.signs 32 95 0x43b9b397b475b3754375975475a3b573b7815471537173515431a3b843a7b397b387a38795b6b5869685a375b17475a3a45386b19671547153717351b4909840974085a743a7b097a387768561854375b174705475a3ba93b08385738173a4538053914386b1547153717351543170314031b490a94097409540a9b885a743a7b387a387618575a3b193b083ba739873b573857391738173a0738073a453805391435471537173514351a05170515431703150314031984085a743a7b387a387a47584754375a1758175805475a385735471537173515431403143a761a5a685a475a17575a385a7a38797b4957475a3b493807350735371437175317031 box27689_8_gram10_run0_eq (run_from_eq row27689Orientation.signs 32 63 0x43b9b397b475b3754375975475a3b573b7815471537173515431a3b843a7b397b387a38795b6b5869685a375b17475a3a45386b19671547153717351b4909840974085a743a7b097a387768561854375b174705475a3ba93b08385738173a4538053914386b1547153717351543170314031b490a94097409540a9b885a743a7b387a387618575a3b193b083ba739873b573857391738173a0738073a453805391435471537173514351a05170515431703150314031984085a743a7b387 box27689_8_gram10_run32_eq (run_from_eq row27689Orientation.signs 32 31 0x43b9b397b475b3754375975475a3b573b7815471537173515431a3b843a7b397b387a38795b6b5869685a375b17475a3a45386b19671547153717351b4909840974085a743a7b097a387768561854375b174705475a3ba93b08385738173a4538053914386b1547153717351543170314031b490a94097409540a9b885a7 box27689_8_gram10_run64_eq (box27689_8_gram10_run96_eq)))

def box27689_8_gram10 : Tree 12 := .close 127 0x43b9b397b475b3754375975475a3b573b7815471537173515431a3b843a7b397b387a38795b6b5869685a375b17475a3a45386b19671547153717351b4909840974085a743a7b097a387768561854375b174705475a3ba93b08385738173a4538053914386b1547153717351543170314031b490a94097409540a9b885a743a7b387a387618575a3b193b083ba739873b573857391738173a0738073a453805391435471537173514351a05170515431703150314031984085a743a7b387a387a47584754375a1758175805475a385735471537173515431403143a761a5a685a475a17575a385a7a38797b4957475a3b493807350735371437175317031
private theorem box27689_8_gram10_checked : box27689_8_gram10.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box27689_8_gram10_run (by decide +kernel)

def box27689_8_gram8 : Tree 12 := .split 4 0xb187437586715471 3 7 (49124060435795) box27689_8_gram9 box27689_8_gram10
private theorem box27689_8_gram8_checked : box27689_8_gram8.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram7_left = true :=
  Tree.checkToFrom_split_eq box27689_8_gram8_run box27689_8_gram8_left_eq box27689_8_gram8_right_eq box27689_8_gram9_checked box27689_8_gram10_checked

private def box27689_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram7_right.bind (run row27689Orientation.signs 3 0x435195415471))).map Grid.toRows)
private def box27689_8_gram11_run0 : Option (Grid 12) := box27689_8_gram11_run0Rows.map Grid.ofRows
private theorem box27689_8_gram11_run0_eq : (box27689_8_gram7_right.bind (run row27689Orientation.signs 3 0x435195415471)) = box27689_8_gram11_run0 := by decide +kernel

private theorem box27689_8_gram11_run : box27689_8_gram7_right.bind (run row27689Orientation.signs 3 0x435195415471) = box27689_8_gram11_run0 :=
  box27689_8_gram11_run0_eq

private def box27689_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram11_run0 0 0 3 7 (49124060435795) false).map Grid.toRows)
private def box27689_8_gram11_left : Option (Grid 12) := box27689_8_gram11_leftRows.map Grid.ofRows
private theorem box27689_8_gram11_left_eq : splitChild? row27689Orientation.signs box27689_8_gram11_run0 0 0 3 7 (49124060435795) false = box27689_8_gram11_left := by decide +kernel

private def box27689_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram11_run0 0 0 3 7 (49124060435795) true).map Grid.toRows)
private def box27689_8_gram11_right : Option (Grid 12) := box27689_8_gram11_rightRows.map Grid.ofRows
private theorem box27689_8_gram11_right_eq : splitChild? row27689Orientation.signs box27689_8_gram11_run0 0 0 3 7 (49124060435795) true = box27689_8_gram11_right := by decide +kernel

private def box27689_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram11_left.bind (run row27689Orientation.signs 11 0x97b4b174b490b083403143b9b387b493807343717031))).map Grid.toRows)
private def box27689_8_gram12_run0 : Option (Grid 12) := box27689_8_gram12_run0Rows.map Grid.ofRows
private theorem box27689_8_gram12_run0_eq : (box27689_8_gram11_left.bind (run row27689Orientation.signs 11 0x97b4b174b490b083403143b9b387b493807343717031)) = box27689_8_gram12_run0 := by decide +kernel

private theorem box27689_8_gram12_run : box27689_8_gram11_left.bind (run row27689Orientation.signs 11 0x97b4b174b490b083403143b9b387b493807343717031) = box27689_8_gram12_run0 :=
  box27689_8_gram12_run0_eq

private def box27689_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram12_run0 0 0 1 7 (-80006588117722) false).map Grid.toRows)
private def box27689_8_gram12_left : Option (Grid 12) := box27689_8_gram12_leftRows.map Grid.ofRows
private theorem box27689_8_gram12_left_eq : splitChild? row27689Orientation.signs box27689_8_gram12_run0 0 0 1 7 (-80006588117722) false = box27689_8_gram12_left := by decide +kernel

private def box27689_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram12_run0 0 0 1 7 (-80006588117722) true).map Grid.toRows)
private def box27689_8_gram12_right : Option (Grid 12) := box27689_8_gram12_rightRows.map Grid.ofRows
private theorem box27689_8_gram12_right_eq : splitChild? row27689Orientation.signs box27689_8_gram12_run0 0 0 1 7 (-80006588117722) true = box27689_8_gram12_right := by decide +kernel

private def box27689_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram12_left.bind (run row27689Orientation.signs 30 0x52b6b265b2735273b57153717341327043b9b397b38752b6b17475a3b781b5717031b4909740a3b8b187b394b174b083ba7380739043437173417031))).map Grid.toRows)
private def box27689_8_gram13_run0 : Option (Grid 12) := box27689_8_gram13_run0Rows.map Grid.ofRows
private theorem box27689_8_gram13_run0_eq : (box27689_8_gram12_left.bind (run row27689Orientation.signs 30 0x52b6b265b2735273b57153717341327043b9b397b38752b6b17475a3b781b5717031b4909740a3b8b187b394b174b083ba7380739043437173417031)) = box27689_8_gram13_run0 := by decide +kernel

private theorem box27689_8_gram13_run : box27689_8_gram12_left.bind (run row27689Orientation.signs 30 0x52b6b265b2735273b57153717341327043b9b397b38752b6b17475a3b781b5717031b4909740a3b8b187b394b174b083ba7380739043437173417031) = box27689_8_gram13_run0 :=
  box27689_8_gram13_run0_eq

def box27689_8_gram13 : Tree 12 := .close 30 0x52b6b265b2735273b57153717341327043b9b397b38752b6b17475a3b781b5717031b4909740a3b8b187b394b174b083ba7380739043437173417031
private theorem box27689_8_gram13_checked : box27689_8_gram13.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box27689_8_gram13_run (by decide +kernel)

private def box27689_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram12_right.bind (run row27689Orientation.signs 32 0x52b6b265b2735273b57153717341327043b9b38752b6b175b394b17475a3b57173417031b49043b9a3b8b387b394b083ba73b173807390435371437173417031))).map Grid.toRows)
private def box27689_8_gram14_run0 : Option (Grid 12) := box27689_8_gram14_run0Rows.map Grid.ofRows
private theorem box27689_8_gram14_run0_eq : (box27689_8_gram12_right.bind (run row27689Orientation.signs 32 0x52b6b265b2735273b57153717341327043b9b38752b6b175b394b17475a3b57173417031b49043b9a3b8b387b394b083ba73b173807390435371437173417031)) = box27689_8_gram14_run0 := by decide +kernel

private theorem box27689_8_gram14_run : box27689_8_gram12_right.bind (run row27689Orientation.signs 32 0x52b6b265b2735273b57153717341327043b9b38752b6b175b394b17475a3b57173417031b49043b9a3b8b387b394b083ba73b173807390435371437173417031) = box27689_8_gram14_run0 :=
  box27689_8_gram14_run0_eq

def box27689_8_gram14 : Tree 12 := .close 32 0x52b6b265b2735273b57153717341327043b9b38752b6b175b394b17475a3b57173417031b49043b9a3b8b387b394b083ba73b173807390435371437173417031
private theorem box27689_8_gram14_checked : box27689_8_gram14.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box27689_8_gram14_run (by decide +kernel)

def box27689_8_gram12 : Tree 12 := .split 11 0x97b4b174b490b083403143b9b387b493807343717031 1 7 (-80006588117722) box27689_8_gram13 box27689_8_gram14
private theorem box27689_8_gram12_checked : box27689_8_gram12.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram11_left = true :=
  Tree.checkToFrom_split_eq box27689_8_gram12_run box27689_8_gram12_left_eq box27689_8_gram12_right_eq box27689_8_gram13_checked box27689_8_gram14_checked

private def box27689_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram11_right.bind (run row27689Orientation.signs 3 0xa38750737031))).map Grid.toRows)
private def box27689_8_gram15_run0 : Option (Grid 12) := box27689_8_gram15_run0Rows.map Grid.ofRows
private theorem box27689_8_gram15_run0_eq : (box27689_8_gram11_right.bind (run row27689Orientation.signs 3 0xa38750737031)) = box27689_8_gram15_run0 := by decide +kernel

private theorem box27689_8_gram15_run : box27689_8_gram11_right.bind (run row27689Orientation.signs 3 0xa38750737031) = box27689_8_gram15_run0 :=
  box27689_8_gram15_run0_eq

private def box27689_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram15_run0 0 0 1 7 (-80006588117722) false).map Grid.toRows)
private def box27689_8_gram15_left : Option (Grid 12) := box27689_8_gram15_leftRows.map Grid.ofRows
private theorem box27689_8_gram15_left_eq : splitChild? row27689Orientation.signs box27689_8_gram15_run0 0 0 1 7 (-80006588117722) false = box27689_8_gram15_left := by decide +kernel

private def box27689_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram15_run0 0 0 1 7 (-80006588117722) true).map Grid.toRows)
private def box27689_8_gram15_right : Option (Grid 12) := box27689_8_gram15_rightRows.map Grid.ofRows
private theorem box27689_8_gram15_right_eq : splitChild? row27689Orientation.signs box27689_8_gram15_run0 0 0 1 7 (-80006588117722) true = box27689_8_gram15_right := by decide +kernel

private def box27689_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram15_left.bind (run row27689Orientation.signs 12 0x5031857175a3a47184715371a18797b475a3817386715371))).map Grid.toRows)
private def box27689_8_gram16_run0 : Option (Grid 12) := box27689_8_gram16_run0Rows.map Grid.ofRows
private theorem box27689_8_gram16_run0_eq : (box27689_8_gram15_left.bind (run row27689Orientation.signs 12 0x5031857175a3a47184715371a18797b475a3817386715371)) = box27689_8_gram16_run0 := by decide +kernel

private theorem box27689_8_gram16_run : box27689_8_gram15_left.bind (run row27689Orientation.signs 12 0x5031857175a3a47184715371a18797b475a3817386715371) = box27689_8_gram16_run0 :=
  box27689_8_gram16_run0_eq

private def box27689_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram16_run0 0 0 3 7 (60408970854731) false).map Grid.toRows)
private def box27689_8_gram16_left : Option (Grid 12) := box27689_8_gram16_leftRows.map Grid.ofRows
private theorem box27689_8_gram16_left_eq : splitChild? row27689Orientation.signs box27689_8_gram16_run0 0 0 3 7 (60408970854731) false = box27689_8_gram16_left := by decide +kernel

private def box27689_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram16_run0 0 0 3 7 (60408970854731) true).map Grid.toRows)
private def box27689_8_gram16_right : Option (Grid 12) := box27689_8_gram16_rightRows.map Grid.ofRows
private theorem box27689_8_gram16_right_eq : splitChild? row27689Orientation.signs box27689_8_gram16_run0 0 0 3 7 (60408970854731) true = box27689_8_gram16_right := by decide +kernel

private def box27689_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram16_left.bind (run row27689Orientation.signs 12 0x52b6b573b2735273b39797404031327043a7a38743717031))).map Grid.toRows)
private def box27689_8_gram17_run0 : Option (Grid 12) := box27689_8_gram17_run0Rows.map Grid.ofRows
private theorem box27689_8_gram17_run0_eq : (box27689_8_gram16_left.bind (run row27689Orientation.signs 12 0x52b6b573b2735273b39797404031327043a7a38743717031)) = box27689_8_gram17_run0 := by decide +kernel

private theorem box27689_8_gram17_run : box27689_8_gram16_left.bind (run row27689Orientation.signs 12 0x52b6b573b2735273b39797404031327043a7a38743717031) = box27689_8_gram17_run0 :=
  box27689_8_gram17_run0_eq

def box27689_8_gram17 : Tree 12 := .close 12 0x52b6b573b2735273b39797404031327043a7a38743717031
private theorem box27689_8_gram17_checked : box27689_8_gram17.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram16_left = true :=
  Tree.checkToFrom_close_eq box27689_8_gram17_run (by decide +kernel)

private def box27689_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram16_right.bind (run row27689Orientation.signs 32 0x765376325371327063b996b7b3979675b375637575a3b5739671537170515031762197406175618475a32173847153714031327043a7a387648575a395738573817395439143637254715371437132717051753170313270))).map Grid.toRows)
private def box27689_8_gram18_run0 : Option (Grid 12) := box27689_8_gram18_run0Rows.map Grid.ofRows
private theorem box27689_8_gram18_run0_eq : (box27689_8_gram16_right.bind (run row27689Orientation.signs 32 0x765376325371327063b996b7b3979675b375637575a3b5739671537170515031762197406175618475a32173847153714031327043a7a387648575a395738573817395439143637254715371437132717051753170313270)) = box27689_8_gram18_run0 := by decide +kernel

private def box27689_8_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram18_run0.bind (run row27689Orientation.signs 12 0x765376325371327063b996b7b3979675b375637575a3b573))).map Grid.toRows)
private def box27689_8_gram18_run32 : Option (Grid 12) := box27689_8_gram18_run32Rows.map Grid.ofRows
private theorem box27689_8_gram18_run32_eq : (box27689_8_gram18_run0.bind (run row27689Orientation.signs 12 0x765376325371327063b996b7b3979675b375637575a3b573)) = box27689_8_gram18_run32 := by decide +kernel

private theorem box27689_8_gram18_run : box27689_8_gram16_right.bind (run row27689Orientation.signs 44 0x765376325371327063b996b7b3979675b375637575a3b5739671537170515031762197406175618475a32173847153714031327043a7a387648575a395738573817395439143637254715371437132717051753170313270) = box27689_8_gram18_run32 :=
  run_from_eq row27689Orientation.signs 32 12 0x765376325371327063b996b7b3979675b375637575a3b5739671537170515031762197406175618475a32173847153714031327043a7a387648575a395738573817395439143637254715371437132717051753170313270 box27689_8_gram18_run0_eq (box27689_8_gram18_run32_eq)

def box27689_8_gram18 : Tree 12 := .close 44 0x765376325371327063b996b7b3979675b375637575a3b5739671537170515031762197406175618475a32173847153714031327043a7a387648575a395738573817395439143637254715371437132717051753170313270
private theorem box27689_8_gram18_checked : box27689_8_gram18.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram16_right = true :=
  Tree.checkToFrom_close_eq box27689_8_gram18_run (by decide +kernel)

def box27689_8_gram16 : Tree 12 := .split 12 0x5031857175a3a47184715371a18797b475a3817386715371 3 7 (60408970854731) box27689_8_gram17 box27689_8_gram18
private theorem box27689_8_gram16_checked : box27689_8_gram16.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram15_left = true :=
  Tree.checkToFrom_split_eq box27689_8_gram16_run box27689_8_gram16_left_eq box27689_8_gram16_right_eq box27689_8_gram17_checked box27689_8_gram18_checked

private def box27689_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram15_right.bind (run row27689Orientation.signs 4 0x97b4a471a1877031))).map Grid.toRows)
private def box27689_8_gram19_run0 : Option (Grid 12) := box27689_8_gram19_run0Rows.map Grid.ofRows
private theorem box27689_8_gram19_run0_eq : (box27689_8_gram15_right.bind (run row27689Orientation.signs 4 0x97b4a471a1877031)) = box27689_8_gram19_run0 := by decide +kernel

private theorem box27689_8_gram19_run : box27689_8_gram15_right.bind (run row27689Orientation.signs 4 0x97b4a471a1877031) = box27689_8_gram19_run0 :=
  box27689_8_gram19_run0_eq

private def box27689_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram19_run0 0 0 3 7 (60408970854731) false).map Grid.toRows)
private def box27689_8_gram19_left : Option (Grid 12) := box27689_8_gram19_leftRows.map Grid.ofRows
private theorem box27689_8_gram19_left_eq : splitChild? row27689Orientation.signs box27689_8_gram19_run0 0 0 3 7 (60408970854731) false = box27689_8_gram19_left := by decide +kernel

private def box27689_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram19_run0 0 0 3 7 (60408970854731) true).map Grid.toRows)
private def box27689_8_gram19_right : Option (Grid 12) := box27689_8_gram19_rightRows.map Grid.ofRows
private theorem box27689_8_gram19_right_eq : splitChild? row27689Orientation.signs box27689_8_gram19_run0 0 0 3 7 (60408970854731) true = box27689_8_gram19_right := by decide +kernel

private def box27689_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram19_left.bind (run row27689Orientation.signs 32 0x321032b721b721a5b375b175b265b394b574b174b562b49052b6b265b2735273b072b562b781b5715471b261b38752b6b1756175b17475a35273b781b57153717621b4906175b17475a3904376b2615253714031b49043a752b675a352a3b083b273a273a1732173b571a47153714031327043a7b387a387a187b17575a3b193b57381738073914343717031))).map Grid.toRows)
private def box27689_8_gram20_run0 : Option (Grid 12) := box27689_8_gram20_run0Rows.map Grid.ofRows
private theorem box27689_8_gram20_run0_eq : (box27689_8_gram19_left.bind (run row27689Orientation.signs 32 0x321032b721b721a5b375b175b265b394b574b174b562b49052b6b265b2735273b072b562b781b5715471b261b38752b6b1756175b17475a35273b781b57153717621b4906175b17475a3904376b2615253714031b49043a752b675a352a3b083b273a273a1732173b571a47153714031327043a7b387a387a187b17575a3b193b57381738073914343717031)) = box27689_8_gram20_run0 := by decide +kernel

private def box27689_8_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram20_run0.bind (run row27689Orientation.signs 32 0x321032b721b721a5b375b175b265b394b574b174b562b49052b6b265b2735273b072b562b781b5715471b261b38752b6b1756175b17475a35273b781b57153717621b4906175b17475a39043))).map Grid.toRows)
private def box27689_8_gram20_run32 : Option (Grid 12) := box27689_8_gram20_run32Rows.map Grid.ofRows
private theorem box27689_8_gram20_run32_eq : (box27689_8_gram20_run0.bind (run row27689Orientation.signs 32 0x321032b721b721a5b375b175b265b394b574b174b562b49052b6b265b2735273b072b562b781b5715471b261b38752b6b1756175b17475a35273b781b57153717621b4906175b17475a39043)) = box27689_8_gram20_run32 := by decide +kernel

private def box27689_8_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram20_run32.bind (run row27689Orientation.signs 6 0x321032b721b721a5b375b175))).map Grid.toRows)
private def box27689_8_gram20_run64 : Option (Grid 12) := box27689_8_gram20_run64Rows.map Grid.ofRows
private theorem box27689_8_gram20_run64_eq : (box27689_8_gram20_run32.bind (run row27689Orientation.signs 6 0x321032b721b721a5b375b175)) = box27689_8_gram20_run64 := by decide +kernel

private theorem box27689_8_gram20_run : box27689_8_gram19_left.bind (run row27689Orientation.signs 70 0x321032b721b721a5b375b175b265b394b574b174b562b49052b6b265b2735273b072b562b781b5715471b261b38752b6b1756175b17475a35273b781b57153717621b4906175b17475a3904376b2615253714031b49043a752b675a352a3b083b273a273a1732173b571a47153714031327043a7b387a387a187b17575a3b193b57381738073914343717031) = box27689_8_gram20_run64 :=
  run_from_eq row27689Orientation.signs 32 38 0x321032b721b721a5b375b175b265b394b574b174b562b49052b6b265b2735273b072b562b781b5715471b261b38752b6b1756175b17475a35273b781b57153717621b4906175b17475a3904376b2615253714031b49043a752b675a352a3b083b273a273a1732173b571a47153714031327043a7b387a387a187b17575a3b193b57381738073914343717031 box27689_8_gram20_run0_eq (run_from_eq row27689Orientation.signs 32 6 0x321032b721b721a5b375b175b265b394b574b174b562b49052b6b265b2735273b072b562b781b5715471b261b38752b6b1756175b17475a35273b781b57153717621b4906175b17475a39043 box27689_8_gram20_run32_eq (box27689_8_gram20_run64_eq))

def box27689_8_gram20 : Tree 12 := .close 70 0x321032b721b721a5b375b175b265b394b574b174b562b49052b6b265b2735273b072b562b781b5715471b261b38752b6b1756175b17475a35273b781b57153717621b4906175b17475a3904376b2615253714031b49043a752b675a352a3b083b273a273a1732173b571a47153714031327043a7b387a387a187b17575a3b193b57381738073914343717031
private theorem box27689_8_gram20_checked : box27689_8_gram20.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram19_left = true :=
  Tree.checkToFrom_close_eq box27689_8_gram20_run (by decide +kernel)

private def box27689_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram19_right.bind (run row27689Orientation.signs 32 0xb186b1766175b174763286b176b18621b490327063b8b176617582732173b072763286b176b1b261705150318621327063b9b17696756375b175617575a3954396715471537170515431762197409540617575a3b193b0835031914061a58073a65391435471537143a7637575a382732173a471537140313270b387a387a18775a3817363725371437170313270))).map Grid.toRows)
private def box27689_8_gram21_run0 : Option (Grid 12) := box27689_8_gram21_run0Rows.map Grid.ofRows
private theorem box27689_8_gram21_run0_eq : (box27689_8_gram19_right.bind (run row27689Orientation.signs 32 0xb186b1766175b174763286b176b18621b490327063b8b176617582732173b072763286b176b1b261705150318621327063b9b17696756375b175617575a3954396715471537170515431762197409540617575a3b193b0835031914061a58073a65391435471537143a7637575a382732173a471537140313270b387a387a18775a3817363725371437170313270)) = box27689_8_gram21_run0 := by decide +kernel

private def box27689_8_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram21_run0.bind (run row27689Orientation.signs 32 0xb186b1766175b174763286b176b18621b490327063b8b176617582732173b072763286b176b1b261705150318621327063b9b17696756375b175617575a395439671547153717051543176219740))).map Grid.toRows)
private def box27689_8_gram21_run32 : Option (Grid 12) := box27689_8_gram21_run32Rows.map Grid.ofRows
private theorem box27689_8_gram21_run32_eq : (box27689_8_gram21_run0.bind (run row27689Orientation.signs 32 0xb186b1766175b174763286b176b18621b490327063b8b176617582732173b072763286b176b1b261705150318621327063b9b17696756375b175617575a395439671547153717051543176219740)) = box27689_8_gram21_run32 := by decide +kernel

private def box27689_8_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram21_run32.bind (run row27689Orientation.signs 7 0xb186b1766175b174763286b176b1))).map Grid.toRows)
private def box27689_8_gram21_run64 : Option (Grid 12) := box27689_8_gram21_run64Rows.map Grid.ofRows
private theorem box27689_8_gram21_run64_eq : (box27689_8_gram21_run32.bind (run row27689Orientation.signs 7 0xb186b1766175b174763286b176b1)) = box27689_8_gram21_run64 := by decide +kernel

private theorem box27689_8_gram21_run : box27689_8_gram19_right.bind (run row27689Orientation.signs 71 0xb186b1766175b174763286b176b18621b490327063b8b176617582732173b072763286b176b1b261705150318621327063b9b17696756375b175617575a3954396715471537170515431762197409540617575a3b193b0835031914061a58073a65391435471537143a7637575a382732173a471537140313270b387a387a18775a3817363725371437170313270) = box27689_8_gram21_run64 :=
  run_from_eq row27689Orientation.signs 32 39 0xb186b1766175b174763286b176b18621b490327063b8b176617582732173b072763286b176b1b261705150318621327063b9b17696756375b175617575a3954396715471537170515431762197409540617575a3b193b0835031914061a58073a65391435471537143a7637575a382732173a471537140313270b387a387a18775a3817363725371437170313270 box27689_8_gram21_run0_eq (run_from_eq row27689Orientation.signs 32 7 0xb186b1766175b174763286b176b18621b490327063b8b176617582732173b072763286b176b1b261705150318621327063b9b17696756375b175617575a395439671547153717051543176219740 box27689_8_gram21_run32_eq (box27689_8_gram21_run64_eq))

def box27689_8_gram21 : Tree 12 := .close 71 0xb186b1766175b174763286b176b18621b490327063b8b176617582732173b072763286b176b1b261705150318621327063b9b17696756375b175617575a3954396715471537170515431762197409540617575a3b193b0835031914061a58073a65391435471537143a7637575a382732173a471537140313270b387a387a18775a3817363725371437170313270
private theorem box27689_8_gram21_checked : box27689_8_gram21.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram19_right = true :=
  Tree.checkToFrom_close_eq box27689_8_gram21_run (by decide +kernel)

def box27689_8_gram19 : Tree 12 := .split 4 0x97b4a471a1877031 3 7 (60408970854731) box27689_8_gram20 box27689_8_gram21
private theorem box27689_8_gram19_checked : box27689_8_gram19.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram15_right = true :=
  Tree.checkToFrom_split_eq box27689_8_gram19_run box27689_8_gram19_left_eq box27689_8_gram19_right_eq box27689_8_gram20_checked box27689_8_gram21_checked

def box27689_8_gram15 : Tree 12 := .split 3 0xa38750737031 1 7 (-80006588117722) box27689_8_gram16 box27689_8_gram19
private theorem box27689_8_gram15_checked : box27689_8_gram15.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram11_right = true :=
  Tree.checkToFrom_split_eq box27689_8_gram15_run box27689_8_gram15_left_eq box27689_8_gram15_right_eq box27689_8_gram16_checked box27689_8_gram19_checked

def box27689_8_gram11 : Tree 12 := .split 3 0x435195415471 3 7 (49124060435795) box27689_8_gram12 box27689_8_gram15
private theorem box27689_8_gram11_checked : box27689_8_gram11.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram7_right = true :=
  Tree.checkToFrom_split_eq box27689_8_gram11_run box27689_8_gram11_left_eq box27689_8_gram11_right_eq box27689_8_gram12_checked box27689_8_gram15_checked

def box27689_8_gram7 : Tree 12 := .split 2 0xb38775a3 1 7 (-91561698861648) box27689_8_gram8 box27689_8_gram11
private theorem box27689_8_gram7_checked : box27689_8_gram7.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box27689_8_gram7_run box27689_8_gram7_left_eq box27689_8_gram7_right_eq box27689_8_gram8_checked box27689_8_gram11_checked

private theorem box27689_8_gram22_run : box27689_8_gram6_right.bind (run row27689Orientation.signs 0 0x0) = box27689_8_gram6_right :=
  run_from_zero row27689Orientation.signs 0 box27689_8_gram6_right

private def box27689_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram6_right 0 0 1 7 (-91561698861648) false).map Grid.toRows)
private def box27689_8_gram22_left : Option (Grid 12) := box27689_8_gram22_leftRows.map Grid.ofRows
private theorem box27689_8_gram22_left_eq : splitChild? row27689Orientation.signs box27689_8_gram6_right 0 0 1 7 (-91561698861648) false = box27689_8_gram22_left := by decide +kernel

private def box27689_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram6_right 0 0 1 7 (-91561698861648) true).map Grid.toRows)
private def box27689_8_gram22_right : Option (Grid 12) := box27689_8_gram22_rightRows.map Grid.ofRows
private theorem box27689_8_gram22_right_eq : splitChild? row27689Orientation.signs box27689_8_gram6_right 0 0 1 7 (-91561698861648) true = box27689_8_gram22_right := by decide +kernel

private def box27689_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram22_left.bind (run row27689Orientation.signs 6 0xa37575a375a885a7a3877531))).map Grid.toRows)
private def box27689_8_gram23_run0 : Option (Grid 12) := box27689_8_gram23_run0Rows.map Grid.ofRows
private theorem box27689_8_gram23_run0_eq : (box27689_8_gram22_left.bind (run row27689Orientation.signs 6 0xa37575a375a885a7a3877531)) = box27689_8_gram23_run0 := by decide +kernel

private theorem box27689_8_gram23_run : box27689_8_gram22_left.bind (run row27689Orientation.signs 6 0xa37575a375a885a7a3877531) = box27689_8_gram23_run0 :=
  box27689_8_gram23_run0_eq

def box27689_8_gram23 : Tree 12 := .close 6 0xa37575a375a885a7a3877531
private theorem box27689_8_gram23_checked : box27689_8_gram23.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram22_left = true :=
  Tree.checkToFrom_close_eq box27689_8_gram23_run (by decide +kernel)

private theorem box27689_8_gram24_run : box27689_8_gram22_right.bind (run row27689Orientation.signs 0 0x0) = box27689_8_gram22_right :=
  run_from_zero row27689Orientation.signs 0 box27689_8_gram22_right

private def box27689_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram22_right 0 0 3 7 (94263702111541) false).map Grid.toRows)
private def box27689_8_gram24_left : Option (Grid 12) := box27689_8_gram24_leftRows.map Grid.ofRows
private theorem box27689_8_gram24_left_eq : splitChild? row27689Orientation.signs box27689_8_gram22_right 0 0 3 7 (94263702111541) false = box27689_8_gram24_left := by decide +kernel

private def box27689_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram22_right 0 0 3 7 (94263702111541) true).map Grid.toRows)
private def box27689_8_gram24_right : Option (Grid 12) := box27689_8_gram24_rightRows.map Grid.ofRows
private theorem box27689_8_gram24_right_eq : splitChild? row27689Orientation.signs box27689_8_gram22_right 0 0 3 7 (94263702111541) true = box27689_8_gram24_right := by decide +kernel

private def box27689_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram24_left.bind (run row27689Orientation.signs 32 0xa38775a353717351a38775a353717351a38775a353717351a38775a353717351a38775a37351a38775a353717351a38775a353717351a38775a37351a38775a35371735197b475a35073537175a3a387))).map Grid.toRows)
private def box27689_8_gram25_run0 : Option (Grid 12) := box27689_8_gram25_run0Rows.map Grid.ofRows
private theorem box27689_8_gram25_run0_eq : (box27689_8_gram24_left.bind (run row27689Orientation.signs 32 0xa38775a353717351a38775a353717351a38775a353717351a38775a353717351a38775a37351a38775a353717351a38775a353717351a38775a37351a38775a35371735197b475a35073537175a3a387)) = box27689_8_gram25_run0 := by decide +kernel

private def box27689_8_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram25_run0.bind (run row27689Orientation.signs 8 0xa38775a353717351a38775a353717351))).map Grid.toRows)
private def box27689_8_gram25_run32 : Option (Grid 12) := box27689_8_gram25_run32Rows.map Grid.ofRows
private theorem box27689_8_gram25_run32_eq : (box27689_8_gram25_run0.bind (run row27689Orientation.signs 8 0xa38775a353717351a38775a353717351)) = box27689_8_gram25_run32 := by decide +kernel

private theorem box27689_8_gram25_run : box27689_8_gram24_left.bind (run row27689Orientation.signs 40 0xa38775a353717351a38775a353717351a38775a353717351a38775a353717351a38775a37351a38775a353717351a38775a353717351a38775a37351a38775a35371735197b475a35073537175a3a387) = box27689_8_gram25_run32 :=
  run_from_eq row27689Orientation.signs 32 8 0xa38775a353717351a38775a353717351a38775a353717351a38775a353717351a38775a37351a38775a353717351a38775a353717351a38775a37351a38775a35371735197b475a35073537175a3a387 box27689_8_gram25_run0_eq (box27689_8_gram25_run32_eq)

private def box27689_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram25_run32 0 0 1 7 (-80006588117722) false).map Grid.toRows)
private def box27689_8_gram25_left : Option (Grid 12) := box27689_8_gram25_leftRows.map Grid.ofRows
private theorem box27689_8_gram25_left_eq : splitChild? row27689Orientation.signs box27689_8_gram25_run32 0 0 1 7 (-80006588117722) false = box27689_8_gram25_left := by decide +kernel

private def box27689_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram25_run32 0 0 1 7 (-80006588117722) true).map Grid.toRows)
private def box27689_8_gram25_right : Option (Grid 12) := box27689_8_gram25_rightRows.map Grid.ofRows
private theorem box27689_8_gram25_right_eq : splitChild? row27689Orientation.signs box27689_8_gram25_run32 0 0 1 7 (-80006588117722) true = box27689_8_gram25_right := by decide +kernel

private def box27689_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram25_left.bind (run row27689Orientation.signs 4 0xa573537173517531))).map Grid.toRows)
private def box27689_8_gram26_run0 : Option (Grid 12) := box27689_8_gram26_run0Rows.map Grid.ofRows
private theorem box27689_8_gram26_run0_eq : (box27689_8_gram25_left.bind (run row27689Orientation.signs 4 0xa573537173517531)) = box27689_8_gram26_run0 := by decide +kernel

private theorem box27689_8_gram26_run : box27689_8_gram25_left.bind (run row27689Orientation.signs 4 0xa573537173517531) = box27689_8_gram26_run0 :=
  box27689_8_gram26_run0_eq

def box27689_8_gram26 : Tree 12 := .close 4 0xa573537173517531
private theorem box27689_8_gram26_checked : box27689_8_gram26.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram25_left = true :=
  Tree.checkToFrom_close_eq box27689_8_gram26_run (by decide +kernel)

private def box27689_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram25_right.bind (run row27689Orientation.signs 32 0xb186b176617576b4b17475a3763286b16481537173518621b490327063b884a7a387b176768564856375617575a3b193b08385738273817321738073a4539143b372b07286b1b281857154715371b26173514351705170315031403186217621327063b984a7a387b176b175617575a3b19382738173217391439671a471547153717351435170517031503176213270a387b3756175618475a3b5732173a153914354715371735143517051703150313270a3876485b37575a3857384715471537173517051543170315031a387a18775a3817386718571537143717351))).map Grid.toRows)
private def box27689_8_gram27_run0 : Option (Grid 12) := box27689_8_gram27_run0Rows.map Grid.ofRows
private theorem box27689_8_gram27_run0_eq : (box27689_8_gram25_right.bind (run row27689Orientation.signs 32 0xb186b176617576b4b17475a3763286b16481537173518621b490327063b884a7a387b176768564856375617575a3b193b08385738273817321738073a4539143b372b07286b1b281857154715371b26173514351705170315031403186217621327063b984a7a387b176b175617575a3b19382738173217391439671a471547153717351435170517031503176213270a387b3756175618475a3b5732173a153914354715371735143517051703150313270a3876485b37575a3857384715471537173517051543170315031a387a18775a3817386718571537143717351)) = box27689_8_gram27_run0 := by decide +kernel

private def box27689_8_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram27_run0.bind (run row27689Orientation.signs 32 0xb186b176617576b4b17475a3763286b16481537173518621b490327063b884a7a387b176768564856375617575a3b193b08385738273817321738073a4539143b372b07286b1b281857154715371b26173514351705170315031403186217621327063b984a7a387b176b175617575a3b19382738173217391439671a471547153717351435170517031503176213270a387b3756175618475a3b5732173))).map Grid.toRows)
private def box27689_8_gram27_run32 : Option (Grid 12) := box27689_8_gram27_run32Rows.map Grid.ofRows
private theorem box27689_8_gram27_run32_eq : (box27689_8_gram27_run0.bind (run row27689Orientation.signs 32 0xb186b176617576b4b17475a3763286b16481537173518621b490327063b884a7a387b176768564856375617575a3b193b08385738273817321738073a4539143b372b07286b1b281857154715371b26173514351705170315031403186217621327063b984a7a387b176b175617575a3b19382738173217391439671a471547153717351435170517031503176213270a387b3756175618475a3b5732173)) = box27689_8_gram27_run32 := by decide +kernel

private def box27689_8_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram27_run32.bind (run row27689Orientation.signs 32 0xb186b176617576b4b17475a3763286b16481537173518621b490327063b884a7a387b176768564856375617575a3b193b08385738273817321738073a4539143b372b07286b1b281857154715371b2617351435170517031503140318621))).map Grid.toRows)
private def box27689_8_gram27_run64 : Option (Grid 12) := box27689_8_gram27_run64Rows.map Grid.ofRows
private theorem box27689_8_gram27_run64_eq : (box27689_8_gram27_run32.bind (run row27689Orientation.signs 32 0xb186b176617576b4b17475a3763286b16481537173518621b490327063b884a7a387b176768564856375617575a3b193b08385738273817321738073a4539143b372b07286b1b281857154715371b2617351435170517031503140318621)) = box27689_8_gram27_run64 := by decide +kernel

private def box27689_8_gram27_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram27_run64.bind (run row27689Orientation.signs 15 0xb186b176617576b4b17475a3763286b16481537173518621b490327063b8))).map Grid.toRows)
private def box27689_8_gram27_run96 : Option (Grid 12) := box27689_8_gram27_run96Rows.map Grid.ofRows
private theorem box27689_8_gram27_run96_eq : (box27689_8_gram27_run64.bind (run row27689Orientation.signs 15 0xb186b176617576b4b17475a3763286b16481537173518621b490327063b8)) = box27689_8_gram27_run96 := by decide +kernel

private theorem box27689_8_gram27_run : box27689_8_gram25_right.bind (run row27689Orientation.signs 111 0xb186b176617576b4b17475a3763286b16481537173518621b490327063b884a7a387b176768564856375617575a3b193b08385738273817321738073a4539143b372b07286b1b281857154715371b26173514351705170315031403186217621327063b984a7a387b176b175617575a3b19382738173217391439671a471547153717351435170517031503176213270a387b3756175618475a3b5732173a153914354715371735143517051703150313270a3876485b37575a3857384715471537173517051543170315031a387a18775a3817386718571537143717351) = box27689_8_gram27_run96 :=
  run_from_eq row27689Orientation.signs 32 79 0xb186b176617576b4b17475a3763286b16481537173518621b490327063b884a7a387b176768564856375617575a3b193b08385738273817321738073a4539143b372b07286b1b281857154715371b26173514351705170315031403186217621327063b984a7a387b176b175617575a3b19382738173217391439671a471547153717351435170517031503176213270a387b3756175618475a3b5732173a153914354715371735143517051703150313270a3876485b37575a3857384715471537173517051543170315031a387a18775a3817386718571537143717351 box27689_8_gram27_run0_eq (run_from_eq row27689Orientation.signs 32 47 0xb186b176617576b4b17475a3763286b16481537173518621b490327063b884a7a387b176768564856375617575a3b193b08385738273817321738073a4539143b372b07286b1b281857154715371b26173514351705170315031403186217621327063b984a7a387b176b175617575a3b19382738173217391439671a471547153717351435170517031503176213270a387b3756175618475a3b5732173 box27689_8_gram27_run32_eq (run_from_eq row27689Orientation.signs 32 15 0xb186b176617576b4b17475a3763286b16481537173518621b490327063b884a7a387b176768564856375617575a3b193b08385738273817321738073a4539143b372b07286b1b281857154715371b2617351435170517031503140318621 box27689_8_gram27_run64_eq (box27689_8_gram27_run96_eq)))

def box27689_8_gram27 : Tree 12 := .close 111 0xb186b176617576b4b17475a3763286b16481537173518621b490327063b884a7a387b176768564856375617575a3b193b08385738273817321738073a4539143b372b07286b1b281857154715371b26173514351705170315031403186217621327063b984a7a387b176b175617575a3b19382738173217391439671a471547153717351435170517031503176213270a387b3756175618475a3b5732173a153914354715371735143517051703150313270a3876485b37575a3857384715471537173517051543170315031a387a18775a3817386718571537143717351
private theorem box27689_8_gram27_checked : box27689_8_gram27.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram25_right = true :=
  Tree.checkToFrom_close_eq box27689_8_gram27_run (by decide +kernel)

def box27689_8_gram25 : Tree 12 := .split 40 0xa38775a353717351a38775a353717351a38775a353717351a38775a353717351a38775a37351a38775a353717351a38775a353717351a38775a37351a38775a35371735197b475a35073537175a3a387 1 7 (-80006588117722) box27689_8_gram26 box27689_8_gram27
private theorem box27689_8_gram25_checked : box27689_8_gram25.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram24_left = true :=
  Tree.checkToFrom_split_eq box27689_8_gram25_run box27689_8_gram25_left_eq box27689_8_gram25_right_eq box27689_8_gram26_checked box27689_8_gram27_checked

private def box27689_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram24_right.bind (run row27689Orientation.signs 6 0xa37575a375a885a7a3877531))).map Grid.toRows)
private def box27689_8_gram28_run0 : Option (Grid 12) := box27689_8_gram28_run0Rows.map Grid.ofRows
private theorem box27689_8_gram28_run0_eq : (box27689_8_gram24_right.bind (run row27689Orientation.signs 6 0xa37575a375a885a7a3877531)) = box27689_8_gram28_run0 := by decide +kernel

private theorem box27689_8_gram28_run : box27689_8_gram24_right.bind (run row27689Orientation.signs 6 0xa37575a375a885a7a3877531) = box27689_8_gram28_run0 :=
  box27689_8_gram28_run0_eq

def box27689_8_gram28 : Tree 12 := .close 6 0xa37575a375a885a7a3877531
private theorem box27689_8_gram28_checked : box27689_8_gram28.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram24_right = true :=
  Tree.checkToFrom_close_eq box27689_8_gram28_run (by decide +kernel)

def box27689_8_gram24 : Tree 12 := .split 0 0x0 3 7 (94263702111541) box27689_8_gram25 box27689_8_gram28
private theorem box27689_8_gram24_checked : box27689_8_gram24.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram22_right = true :=
  Tree.checkToFrom_split_eq box27689_8_gram24_run box27689_8_gram24_left_eq box27689_8_gram24_right_eq box27689_8_gram25_checked box27689_8_gram28_checked

def box27689_8_gram22 : Tree 12 := .split 0 0x0 1 7 (-91561698861648) box27689_8_gram23 box27689_8_gram24
private theorem box27689_8_gram22_checked : box27689_8_gram22.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box27689_8_gram22_run box27689_8_gram22_left_eq box27689_8_gram22_right_eq box27689_8_gram23_checked box27689_8_gram24_checked

def box27689_8_gram6 : Tree 12 := .split 0 0x0 3 7 (71693881273668) box27689_8_gram7 box27689_8_gram22
theorem box27689_8_gram6_checked : box27689_8_gram6.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram5_left = true :=
  Tree.checkToFrom_split_eq box27689_8_gram6_run box27689_8_gram6_left_eq box27689_8_gram6_right_eq box27689_8_gram7_checked box27689_8_gram22_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
