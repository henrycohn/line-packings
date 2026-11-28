module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

/-! # Gram checks for row 27686 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_13_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram677_right.bind (run row27686Orientation.signs 2 0x84934371))).map Grid.toRows)
private def box27686_13_gram699_run0 : Option (Grid 12) := box27686_13_gram699_run0Rows.map Grid.ofRows
private theorem box27686_13_gram699_run0_eq : (box27686_13_gram677_right.bind (run row27686Orientation.signs 2 0x84934371)) = box27686_13_gram699_run0 := by decide +kernel

private theorem box27686_13_gram699_run : box27686_13_gram677_right.bind (run row27686Orientation.signs 2 0x84934371) = box27686_13_gram699_run0 :=
  box27686_13_gram699_run0_eq

private def box27686_13_gram699_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram699_run0 0 0 1 7 (-43826215105810) false).map Grid.toRows)
private def box27686_13_gram699_left : Option (Grid 12) := box27686_13_gram699_leftRows.map Grid.ofRows
private theorem box27686_13_gram699_left_eq : splitChild? row27686Orientation.signs box27686_13_gram699_run0 0 0 1 7 (-43826215105810) false = box27686_13_gram699_left := by decide +kernel

private def box27686_13_gram699_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram699_run0 0 0 1 7 (-43826215105810) true).map Grid.toRows)
private def box27686_13_gram699_right : Option (Grid 12) := box27686_13_gram699_rightRows.map Grid.ofRows
private theorem box27686_13_gram699_right_eq : splitChild? row27686Orientation.signs box27686_13_gram699_run0 0 0 1 7 (-43826215105810) true = box27686_13_gram699_right := by decide +kernel

private def box27686_13_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram699_left.bind (run row27686Orientation.signs 12 0x8731817487a187418490983084a78173807387a1a4717031))).map Grid.toRows)
private def box27686_13_gram700_run0 : Option (Grid 12) := box27686_13_gram700_run0Rows.map Grid.ofRows
private theorem box27686_13_gram700_run0_eq : (box27686_13_gram699_left.bind (run row27686Orientation.signs 12 0x8731817487a187418490983084a78173807387a1a4717031)) = box27686_13_gram700_run0 := by decide +kernel

private theorem box27686_13_gram700_run : box27686_13_gram699_left.bind (run row27686Orientation.signs 12 0x8731817487a187418490983084a78173807387a1a4717031) = box27686_13_gram700_run0 :=
  box27686_13_gram700_run0_eq

def box27686_13_gram700 : Tree 12 := .close 12 0x8731817487a187418490983084a78173807387a1a4717031
private theorem box27686_13_gram700_checked : box27686_13_gram700.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram699_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram700_run (by decide +kernel)

private theorem box27686_13_gram701_run : box27686_13_gram699_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram699_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram699_right

private def box27686_13_gram701_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram699_right 0 0 1 10 (43826215105809) false).map Grid.toRows)
private def box27686_13_gram701_left : Option (Grid 12) := box27686_13_gram701_leftRows.map Grid.ofRows
private theorem box27686_13_gram701_left_eq : splitChild? row27686Orientation.signs box27686_13_gram699_right 0 0 1 10 (43826215105809) false = box27686_13_gram701_left := by decide +kernel

private def box27686_13_gram701_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram699_right 0 0 1 10 (43826215105809) true).map Grid.toRows)
private def box27686_13_gram701_right : Option (Grid 12) := box27686_13_gram701_rightRows.map Grid.ofRows
private theorem box27686_13_gram701_right_eq : splitChild? row27686Orientation.signs box27686_13_gram699_right 0 0 1 10 (43826215105809) true = box27686_13_gram701_right := by decide +kernel

private def box27686_13_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram701_left.bind (run row27686Orientation.signs 7 0x708176518173807387a175a1a471))).map Grid.toRows)
private def box27686_13_gram702_run0 : Option (Grid 12) := box27686_13_gram702_run0Rows.map Grid.ofRows
private theorem box27686_13_gram702_run0_eq : (box27686_13_gram701_left.bind (run row27686Orientation.signs 7 0x708176518173807387a175a1a471)) = box27686_13_gram702_run0 := by decide +kernel

private theorem box27686_13_gram702_run : box27686_13_gram701_left.bind (run row27686Orientation.signs 7 0x708176518173807387a175a1a471) = box27686_13_gram702_run0 :=
  box27686_13_gram702_run0_eq

private def box27686_13_gram702_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram702_run0 0 0 3 7 (98555108548923) false).map Grid.toRows)
private def box27686_13_gram702_left : Option (Grid 12) := box27686_13_gram702_leftRows.map Grid.ofRows
private theorem box27686_13_gram702_left_eq : splitChild? row27686Orientation.signs box27686_13_gram702_run0 0 0 3 7 (98555108548923) false = box27686_13_gram702_left := by decide +kernel

private def box27686_13_gram702_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram702_run0 0 0 3 7 (98555108548923) true).map Grid.toRows)
private def box27686_13_gram702_right : Option (Grid 12) := box27686_13_gram702_rightRows.map Grid.ofRows
private theorem box27686_13_gram702_right_eq : splitChild? row27686Orientation.signs box27686_13_gram702_run0 0 0 3 7 (98555108548923) true = box27686_13_gram702_right := by decide +kernel

private def box27686_13_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram702_left.bind (run row27686Orientation.signs 12 0x918363729180327098308473817380737653637270313270))).map Grid.toRows)
private def box27686_13_gram703_run0 : Option (Grid 12) := box27686_13_gram703_run0Rows.map Grid.ofRows
private theorem box27686_13_gram703_run0_eq : (box27686_13_gram702_left.bind (run row27686Orientation.signs 12 0x918363729180327098308473817380737653637270313270)) = box27686_13_gram703_run0 := by decide +kernel

private theorem box27686_13_gram703_run : box27686_13_gram702_left.bind (run row27686Orientation.signs 12 0x918363729180327098308473817380737653637270313270) = box27686_13_gram703_run0 :=
  box27686_13_gram703_run0_eq

private def box27686_13_gram703_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram703_run0 0 0 1 7 (-32215663721436) false).map Grid.toRows)
private def box27686_13_gram703_left : Option (Grid 12) := box27686_13_gram703_leftRows.map Grid.ofRows
private theorem box27686_13_gram703_left_eq : splitChild? row27686Orientation.signs box27686_13_gram703_run0 0 0 1 7 (-32215663721436) false = box27686_13_gram703_left := by decide +kernel

private def box27686_13_gram703_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram703_run0 0 0 1 7 (-32215663721436) true).map Grid.toRows)
private def box27686_13_gram703_right : Option (Grid 12) := box27686_13_gram703_rightRows.map Grid.ofRows
private theorem box27686_13_gram703_right_eq : splitChild? row27686Orientation.signs box27686_13_gram703_run0 0 0 1 7 (-32215663721436) true = box27686_13_gram703_right := by decide +kernel

private def box27686_13_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram703_left.bind (run row27686Orientation.signs 7 0x917497839183817387a198719741))).map Grid.toRows)
private def box27686_13_gram704_run0 : Option (Grid 12) := box27686_13_gram704_run0Rows.map Grid.ofRows
private theorem box27686_13_gram704_run0_eq : (box27686_13_gram703_left.bind (run row27686Orientation.signs 7 0x917497839183817387a198719741)) = box27686_13_gram704_run0 := by decide +kernel

private theorem box27686_13_gram704_run : box27686_13_gram703_left.bind (run row27686Orientation.signs 7 0x917497839183817387a198719741) = box27686_13_gram704_run0 :=
  box27686_13_gram704_run0_eq

def box27686_13_gram704 : Tree 12 := .close 7 0x917497839183817387a198719741
private theorem box27686_13_gram704_checked : box27686_13_gram704.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram703_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram704_run (by decide +kernel)

private def box27686_13_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram703_right.bind (run row27686Orientation.signs 32 0x31203287218782b6b253b3a8b58652868573827352738640608764a58073a653765340815471537185418490637032707653607287a175a184a1a4715471a371537175417031))).map Grid.toRows)
private def box27686_13_gram705_run0 : Option (Grid 12) := box27686_13_gram705_run0Rows.map Grid.ofRows
private theorem box27686_13_gram705_run0_eq : (box27686_13_gram703_right.bind (run row27686Orientation.signs 32 0x31203287218782b6b253b3a8b58652868573827352738640608764a58073a653765340815471537185418490637032707653607287a175a184a1a4715471a371537175417031)) = box27686_13_gram705_run0 := by decide +kernel

private def box27686_13_gram705_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram705_run0.bind (run row27686Orientation.signs 3 0x312032872187))).map Grid.toRows)
private def box27686_13_gram705_run32 : Option (Grid 12) := box27686_13_gram705_run32Rows.map Grid.ofRows
private theorem box27686_13_gram705_run32_eq : (box27686_13_gram705_run0.bind (run row27686Orientation.signs 3 0x312032872187)) = box27686_13_gram705_run32 := by decide +kernel

private theorem box27686_13_gram705_run : box27686_13_gram703_right.bind (run row27686Orientation.signs 35 0x31203287218782b6b253b3a8b58652868573827352738640608764a58073a653765340815471537185418490637032707653607287a175a184a1a4715471a371537175417031) = box27686_13_gram705_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x31203287218782b6b253b3a8b58652868573827352738640608764a58073a653765340815471537185418490637032707653607287a175a184a1a4715471a371537175417031 box27686_13_gram705_run0_eq (box27686_13_gram705_run32_eq)

def box27686_13_gram705 : Tree 12 := .close 35 0x31203287218782b6b253b3a8b58652868573827352738640608764a58073a653765340815471537185418490637032707653607287a175a184a1a4715471a371537175417031
private theorem box27686_13_gram705_checked : box27686_13_gram705.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram703_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram705_run (by decide +kernel)

def box27686_13_gram703 : Tree 12 := .split 12 0x918363729180327098308473817380737653637270313270 1 7 (-32215663721436) box27686_13_gram704 box27686_13_gram705
private theorem box27686_13_gram703_checked : box27686_13_gram703.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram702_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram703_run box27686_13_gram703_left_eq box27686_13_gram703_right_eq box27686_13_gram704_checked box27686_13_gram705_checked

private def box27686_13_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram702_right.bind (run row27686Orientation.signs 32 0x82b6b253b062b781b1906087b5865286b253b0627632864063876087b5865286b25376326451864063876187b586528664a5a65376326370864063b996b864a5a653763263708640608764a5b18382735273a653763254a1a4818490637063b996b8b0986087763284a163703270864063b996b8b39864a5a6537653a4814081854198319031803184906370864064a59183857364738173a6537653607287a184a154a182a1a4817081408180318490439063704387817376536372607287a184a170814081983190318031849032709183b083817380737653637287a184a1708140818490918032709830b3a8b78384738173807376536372a37170313270))).map Grid.toRows)
private def box27686_13_gram706_run0 : Option (Grid 12) := box27686_13_gram706_run0Rows.map Grid.ofRows
private theorem box27686_13_gram706_run0_eq : (box27686_13_gram702_right.bind (run row27686Orientation.signs 32 0x82b6b253b062b781b1906087b5865286b253b0627632864063876087b5865286b25376326451864063876187b586528664a5a65376326370864063b996b864a5a653763263708640608764a5b18382735273a653763254a1a4818490637063b996b8b0986087763284a163703270864063b996b8b39864a5a6537653a4814081854198319031803184906370864064a59183857364738173a6537653607287a184a154a182a1a4817081408180318490439063704387817376536372607287a184a170814081983190318031849032709183b083817380737653637287a184a1708140818490918032709830b3a8b78384738173807376536372a37170313270)) = box27686_13_gram706_run0 := by decide +kernel

private def box27686_13_gram706_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram706_run0.bind (run row27686Orientation.signs 32 0x82b6b253b062b781b1906087b5865286b253b0627632864063876087b5865286b25376326451864063876187b586528664a5a65376326370864063b996b864a5a653763263708640608764a5b18382735273a653763254a1a4818490637063b996b8b0986087763284a163703270864063b996b8b39864a5a6537653a4814081854198319031803184906370864064a59183857364738173a6537653607287a184a154a182a1a4817081408180318490439063704387817376536372607287a1))).map Grid.toRows)
private def box27686_13_gram706_run32 : Option (Grid 12) := box27686_13_gram706_run32Rows.map Grid.ofRows
private theorem box27686_13_gram706_run32_eq : (box27686_13_gram706_run0.bind (run row27686Orientation.signs 32 0x82b6b253b062b781b1906087b5865286b253b0627632864063876087b5865286b25376326451864063876187b586528664a5a65376326370864063b996b864a5a653763263708640608764a5b18382735273a653763254a1a4818490637063b996b8b0986087763284a163703270864063b996b8b39864a5a6537653a4814081854198319031803184906370864064a59183857364738173a6537653607287a184a154a182a1a4817081408180318490439063704387817376536372607287a1)) = box27686_13_gram706_run32 := by decide +kernel

private def box27686_13_gram706_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram706_run32.bind (run row27686Orientation.signs 32 0x82b6b253b062b781b1906087b5865286b253b0627632864063876087b5865286b25376326451864063876187b586528664a5a65376326370864063b996b864a5a653763263708640608764a5b18382735273a653763254a1a4818490637063b996b8b0986087763284a163703270864063b996b8b39864a5a6537653a4814081))).map Grid.toRows)
private def box27686_13_gram706_run64 : Option (Grid 12) := box27686_13_gram706_run64Rows.map Grid.ofRows
private theorem box27686_13_gram706_run64_eq : (box27686_13_gram706_run32.bind (run row27686Orientation.signs 32 0x82b6b253b062b781b1906087b5865286b253b0627632864063876087b5865286b25376326451864063876187b586528664a5a65376326370864063b996b864a5a653763263708640608764a5b18382735273a653763254a1a4818490637063b996b8b0986087763284a163703270864063b996b8b39864a5a6537653a4814081)) = box27686_13_gram706_run64 := by decide +kernel

private def box27686_13_gram706_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram706_run64.bind (run row27686Orientation.signs 32 0x82b6b253b062b781b1906087b5865286b253b0627632864063876087b5865286b25376326451864063876187b586528664a5a65376326370864063b996b864a5))).map Grid.toRows)
private def box27686_13_gram706_run96 : Option (Grid 12) := box27686_13_gram706_run96Rows.map Grid.ofRows
private theorem box27686_13_gram706_run96_eq : (box27686_13_gram706_run64.bind (run row27686Orientation.signs 32 0x82b6b253b062b781b1906087b5865286b253b0627632864063876087b5865286b25376326451864063876187b586528664a5a65376326370864063b996b864a5)) = box27686_13_gram706_run96 := by decide +kernel

private theorem box27686_13_gram706_run : box27686_13_gram702_right.bind (run row27686Orientation.signs 128 0x82b6b253b062b781b1906087b5865286b253b0627632864063876087b5865286b25376326451864063876187b586528664a5a65376326370864063b996b864a5a653763263708640608764a5b18382735273a653763254a1a4818490637063b996b8b0986087763284a163703270864063b996b8b39864a5a6537653a4814081854198319031803184906370864064a59183857364738173a6537653607287a184a154a182a1a4817081408180318490439063704387817376536372607287a184a170814081983190318031849032709183b083817380737653637287a184a1708140818490918032709830b3a8b78384738173807376536372a37170313270) = box27686_13_gram706_run96 :=
  run_from_eq row27686Orientation.signs 32 96 0x82b6b253b062b781b1906087b5865286b253b0627632864063876087b5865286b25376326451864063876187b586528664a5a65376326370864063b996b864a5a653763263708640608764a5b18382735273a653763254a1a4818490637063b996b8b0986087763284a163703270864063b996b8b39864a5a6537653a4814081854198319031803184906370864064a59183857364738173a6537653607287a184a154a182a1a4817081408180318490439063704387817376536372607287a184a170814081983190318031849032709183b083817380737653637287a184a1708140818490918032709830b3a8b78384738173807376536372a37170313270 box27686_13_gram706_run0_eq (run_from_eq row27686Orientation.signs 32 64 0x82b6b253b062b781b1906087b5865286b253b0627632864063876087b5865286b25376326451864063876187b586528664a5a65376326370864063b996b864a5a653763263708640608764a5b18382735273a653763254a1a4818490637063b996b8b0986087763284a163703270864063b996b8b39864a5a6537653a4814081854198319031803184906370864064a59183857364738173a6537653607287a184a154a182a1a4817081408180318490439063704387817376536372607287a1 box27686_13_gram706_run32_eq (run_from_eq row27686Orientation.signs 32 32 0x82b6b253b062b781b1906087b5865286b253b0627632864063876087b5865286b25376326451864063876187b586528664a5a65376326370864063b996b864a5a653763263708640608764a5b18382735273a653763254a1a4818490637063b996b8b0986087763284a163703270864063b996b8b39864a5a6537653a4814081 box27686_13_gram706_run64_eq (box27686_13_gram706_run96_eq)))

private def box27686_13_gram706_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram706_run96 0 0 1 7 (-32215663721436) false).map Grid.toRows)
private def box27686_13_gram706_left : Option (Grid 12) := box27686_13_gram706_leftRows.map Grid.ofRows
private theorem box27686_13_gram706_left_eq : splitChild? row27686Orientation.signs box27686_13_gram706_run96 0 0 1 7 (-32215663721436) false = box27686_13_gram706_left := by decide +kernel

private def box27686_13_gram706_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram706_run96 0 0 1 7 (-32215663721436) true).map Grid.toRows)
private def box27686_13_gram706_right : Option (Grid 12) := box27686_13_gram706_rightRows.map Grid.ofRows
private theorem box27686_13_gram706_right_eq : splitChild? row27686Orientation.signs box27686_13_gram706_run96 0 0 1 7 (-32215663721436) true = box27686_13_gram706_right := by decide +kernel

private def box27686_13_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram706_left.bind (run row27686Orientation.signs 3 0xa481a4718471))).map Grid.toRows)
private def box27686_13_gram707_run0 : Option (Grid 12) := box27686_13_gram707_run0Rows.map Grid.ofRows
private theorem box27686_13_gram707_run0_eq : (box27686_13_gram706_left.bind (run row27686Orientation.signs 3 0xa481a4718471)) = box27686_13_gram707_run0 := by decide +kernel

private theorem box27686_13_gram707_run : box27686_13_gram706_left.bind (run row27686Orientation.signs 3 0xa481a4718471) = box27686_13_gram707_run0 :=
  box27686_13_gram707_run0_eq

def box27686_13_gram707 : Tree 12 := .close 3 0xa481a4718471
private theorem box27686_13_gram707_checked : box27686_13_gram707.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram706_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram707_run (by decide +kernel)

private def box27686_13_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram706_right.bind (run row27686Orientation.signs 10 0x90b88073b062b2a1ba81ba71a2717031b1902180))).map Grid.toRows)
private def box27686_13_gram708_run0 : Option (Grid 12) := box27686_13_gram708_run0Rows.map Grid.ofRows
private theorem box27686_13_gram708_run0_eq : (box27686_13_gram706_right.bind (run row27686Orientation.signs 10 0x90b88073b062b2a1ba81ba71a2717031b1902180)) = box27686_13_gram708_run0 := by decide +kernel

private theorem box27686_13_gram708_run : box27686_13_gram706_right.bind (run row27686Orientation.signs 10 0x90b88073b062b2a1ba81ba71a2717031b1902180) = box27686_13_gram708_run0 :=
  box27686_13_gram708_run0_eq

def box27686_13_gram708 : Tree 12 := .close 10 0x90b88073b062b2a1ba81ba71a2717031b1902180
private theorem box27686_13_gram708_checked : box27686_13_gram708.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram706_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram708_run (by decide +kernel)

def box27686_13_gram706 : Tree 12 := .split 128 0x82b6b253b062b781b1906087b5865286b253b0627632864063876087b5865286b25376326451864063876187b586528664a5a65376326370864063b996b864a5a653763263708640608764a5b18382735273a653763254a1a4818490637063b996b8b0986087763284a163703270864063b996b8b39864a5a6537653a4814081854198319031803184906370864064a59183857364738173a6537653607287a184a154a182a1a4817081408180318490439063704387817376536372607287a184a170814081983190318031849032709183b083817380737653637287a184a1708140818490918032709830b3a8b78384738173807376536372a37170313270 1 7 (-32215663721436) box27686_13_gram707 box27686_13_gram708
private theorem box27686_13_gram706_checked : box27686_13_gram706.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram702_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram706_run box27686_13_gram706_left_eq box27686_13_gram706_right_eq box27686_13_gram707_checked box27686_13_gram708_checked

def box27686_13_gram702 : Tree 12 := .split 7 0x708176518173807387a175a1a471 3 7 (98555108548923) box27686_13_gram703 box27686_13_gram706
private theorem box27686_13_gram702_checked : box27686_13_gram702.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram701_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram702_run box27686_13_gram702_left_eq box27686_13_gram702_right_eq box27686_13_gram703_checked box27686_13_gram706_checked

private def box27686_13_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram701_right.bind (run row27686Orientation.signs 2 0x87a175a1))).map Grid.toRows)
private def box27686_13_gram709_run0 : Option (Grid 12) := box27686_13_gram709_run0Rows.map Grid.ofRows
private theorem box27686_13_gram709_run0_eq : (box27686_13_gram701_right.bind (run row27686Orientation.signs 2 0x87a175a1)) = box27686_13_gram709_run0 := by decide +kernel

private theorem box27686_13_gram709_run : box27686_13_gram701_right.bind (run row27686Orientation.signs 2 0x87a175a1) = box27686_13_gram709_run0 :=
  box27686_13_gram709_run0_eq

private def box27686_13_gram709_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram709_run0 0 0 3 7 (98555108548923) false).map Grid.toRows)
private def box27686_13_gram709_left : Option (Grid 12) := box27686_13_gram709_leftRows.map Grid.ofRows
private theorem box27686_13_gram709_left_eq : splitChild? row27686Orientation.signs box27686_13_gram709_run0 0 0 3 7 (98555108548923) false = box27686_13_gram709_left := by decide +kernel

private def box27686_13_gram709_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram709_run0 0 0 3 7 (98555108548923) true).map Grid.toRows)
private def box27686_13_gram709_right : Option (Grid 12) := box27686_13_gram709_rightRows.map Grid.ofRows
private theorem box27686_13_gram709_right_eq : splitChild? row27686Orientation.signs box27686_13_gram709_run0 0 0 3 7 (98555108548923) true = box27686_13_gram709_right := by decide +kernel

private def box27686_13_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram709_left.bind (run row27686Orientation.signs 6 0x978392733270983080737031))).map Grid.toRows)
private def box27686_13_gram710_run0 : Option (Grid 12) := box27686_13_gram710_run0Rows.map Grid.ofRows
private theorem box27686_13_gram710_run0_eq : (box27686_13_gram709_left.bind (run row27686Orientation.signs 6 0x978392733270983080737031)) = box27686_13_gram710_run0 := by decide +kernel

private theorem box27686_13_gram710_run : box27686_13_gram709_left.bind (run row27686Orientation.signs 6 0x978392733270983080737031) = box27686_13_gram710_run0 :=
  box27686_13_gram710_run0_eq

private def box27686_13_gram710_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram710_run0 0 0 1 7 (-32215663721436) false).map Grid.toRows)
private def box27686_13_gram710_left : Option (Grid 12) := box27686_13_gram710_leftRows.map Grid.ofRows
private theorem box27686_13_gram710_left_eq : splitChild? row27686Orientation.signs box27686_13_gram710_run0 0 0 1 7 (-32215663721436) false = box27686_13_gram710_left := by decide +kernel

private def box27686_13_gram710_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram710_run0 0 0 1 7 (-32215663721436) true).map Grid.toRows)
private def box27686_13_gram710_right : Option (Grid 12) := box27686_13_gram710_rightRows.map Grid.ofRows
private theorem box27686_13_gram710_right_eq : splitChild? row27686Orientation.signs box27686_13_gram710_run0 0 0 1 7 (-32215663721436) true = box27686_13_gram710_right := by decide +kernel

private def box27686_13_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram710_left.bind (run row27686Orientation.signs 25 0x81748493817387a143914371719491748193978391838173984387a184a1987143719731918084a743a791748173a471a371))).map Grid.toRows)
private def box27686_13_gram711_run0 : Option (Grid 12) := box27686_13_gram711_run0Rows.map Grid.ofRows
private theorem box27686_13_gram711_run0_eq : (box27686_13_gram710_left.bind (run row27686Orientation.signs 25 0x81748493817387a143914371719491748193978391838173984387a184a1987143719731918084a743a791748173a471a371)) = box27686_13_gram711_run0 := by decide +kernel

private theorem box27686_13_gram711_run : box27686_13_gram710_left.bind (run row27686Orientation.signs 25 0x81748493817387a143914371719491748193978391838173984387a184a1987143719731918084a743a791748173a471a371) = box27686_13_gram711_run0 :=
  box27686_13_gram711_run0_eq

def box27686_13_gram711 : Tree 12 := .close 25 0x81748493817387a143914371719491748193978391838173984387a184a1987143719731918084a743a791748173a471a371
private theorem box27686_13_gram711_checked : box27686_13_gram711.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram710_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram711_run (by decide +kernel)

private def box27686_13_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram710_right.bind (run row27686Orientation.signs 18 0x76536320607276536320607284908473a27381734390327075a1a3715371407176517031))).map Grid.toRows)
private def box27686_13_gram712_run0 : Option (Grid 12) := box27686_13_gram712_run0Rows.map Grid.ofRows
private theorem box27686_13_gram712_run0_eq : (box27686_13_gram710_right.bind (run row27686Orientation.signs 18 0x76536320607276536320607284908473a27381734390327075a1a3715371407176517031)) = box27686_13_gram712_run0 := by decide +kernel

private theorem box27686_13_gram712_run : box27686_13_gram710_right.bind (run row27686Orientation.signs 18 0x76536320607276536320607284908473a27381734390327075a1a3715371407176517031) = box27686_13_gram712_run0 :=
  box27686_13_gram712_run0_eq

private def box27686_13_gram712_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram712_run0 0 0 1 10 (55436766490183) false).map Grid.toRows)
private def box27686_13_gram712_left : Option (Grid 12) := box27686_13_gram712_leftRows.map Grid.ofRows
private theorem box27686_13_gram712_left_eq : splitChild? row27686Orientation.signs box27686_13_gram712_run0 0 0 1 10 (55436766490183) false = box27686_13_gram712_left := by decide +kernel

private def box27686_13_gram712_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram712_run0 0 0 1 10 (55436766490183) true).map Grid.toRows)
private def box27686_13_gram712_right : Option (Grid 12) := box27686_13_gram712_rightRows.map Grid.ofRows
private theorem box27686_13_gram712_right_eq : splitChild? row27686Orientation.signs box27686_13_gram712_run0 0 0 1 10 (55436766490183) true = box27686_13_gram712_right := by decide +kernel

private def box27686_13_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram712_left.bind (run row27686Orientation.signs 32 0x21a992b8b2989187218798b682b6b2858265a974978352639653b25392538671954192a09840631096b8638761876087b586528661758265a974978391838673763285a184a1637063875286763287a163709840864063a860878073a65376326451849063709840864063a861a5a6858573827352738173a6537653607287a185a184a1a081408154715371918063708640b3a864a5a98385738173a0738073a6537653607287a175a184a154a1a471a371))).map Grid.toRows)
private def box27686_13_gram713_run0 : Option (Grid 12) := box27686_13_gram713_run0Rows.map Grid.ofRows
private theorem box27686_13_gram713_run0_eq : (box27686_13_gram712_left.bind (run row27686Orientation.signs 32 0x21a992b8b2989187218798b682b6b2858265a974978352639653b25392538671954192a09840631096b8638761876087b586528661758265a974978391838673763285a184a1637063875286763287a163709840864063a860878073a65376326451849063709840864063a861a5a6858573827352738173a6537653607287a185a184a1a081408154715371918063708640b3a864a5a98385738173a0738073a6537653607287a175a184a154a1a471a371)) = box27686_13_gram713_run0 := by decide +kernel

private def box27686_13_gram713_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram713_run0.bind (run row27686Orientation.signs 32 0x21a992b8b2989187218798b682b6b2858265a974978352639653b25392538671954192a09840631096b8638761876087b586528661758265a974978391838673763285a184a1637063875286763287a163709840864063a860878073a65376326451849063709840864063a861a5a6858573))).map Grid.toRows)
private def box27686_13_gram713_run32 : Option (Grid 12) := box27686_13_gram713_run32Rows.map Grid.ofRows
private theorem box27686_13_gram713_run32_eq : (box27686_13_gram713_run0.bind (run row27686Orientation.signs 32 0x21a992b8b2989187218798b682b6b2858265a974978352639653b25392538671954192a09840631096b8638761876087b586528661758265a974978391838673763285a184a1637063875286763287a163709840864063a860878073a65376326451849063709840864063a861a5a6858573)) = box27686_13_gram713_run32 := by decide +kernel

private def box27686_13_gram713_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram713_run32.bind (run row27686Orientation.signs 25 0x21a992b8b2989187218798b682b6b2858265a974978352639653b25392538671954192a09840631096b8638761876087b586))).map Grid.toRows)
private def box27686_13_gram713_run64 : Option (Grid 12) := box27686_13_gram713_run64Rows.map Grid.ofRows
private theorem box27686_13_gram713_run64_eq : (box27686_13_gram713_run32.bind (run row27686Orientation.signs 25 0x21a992b8b2989187218798b682b6b2858265a974978352639653b25392538671954192a09840631096b8638761876087b586)) = box27686_13_gram713_run64 := by decide +kernel

private theorem box27686_13_gram713_run : box27686_13_gram712_left.bind (run row27686Orientation.signs 89 0x21a992b8b2989187218798b682b6b2858265a974978352639653b25392538671954192a09840631096b8638761876087b586528661758265a974978391838673763285a184a1637063875286763287a163709840864063a860878073a65376326451849063709840864063a861a5a6858573827352738173a6537653607287a185a184a1a081408154715371918063708640b3a864a5a98385738173a0738073a6537653607287a175a184a154a1a471a371) = box27686_13_gram713_run64 :=
  run_from_eq row27686Orientation.signs 32 57 0x21a992b8b2989187218798b682b6b2858265a974978352639653b25392538671954192a09840631096b8638761876087b586528661758265a974978391838673763285a184a1637063875286763287a163709840864063a860878073a65376326451849063709840864063a861a5a6858573827352738173a6537653607287a185a184a1a081408154715371918063708640b3a864a5a98385738173a0738073a6537653607287a175a184a154a1a471a371 box27686_13_gram713_run0_eq (run_from_eq row27686Orientation.signs 32 25 0x21a992b8b2989187218798b682b6b2858265a974978352639653b25392538671954192a09840631096b8638761876087b586528661758265a974978391838673763285a184a1637063875286763287a163709840864063a860878073a65376326451849063709840864063a861a5a6858573 box27686_13_gram713_run32_eq (box27686_13_gram713_run64_eq))

def box27686_13_gram713 : Tree 12 := .close 89 0x21a992b8b2989187218798b682b6b2858265a974978352639653b25392538671954192a09840631096b8638761876087b586528661758265a974978391838673763285a184a1637063875286763287a163709840864063a860878073a65376326451849063709840864063a861a5a6858573827352738173a6537653607287a185a184a1a081408154715371918063708640b3a864a5a98385738173a0738073a6537653607287a175a184a154a1a471a371
private theorem box27686_13_gram713_checked : box27686_13_gram713.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram712_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram713_run (by decide +kernel)

private def box27686_13_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram712_right.bind (run row27686Orientation.signs 12 0x9783408164518073765384a1547184a7817387a175a1a471))).map Grid.toRows)
private def box27686_13_gram714_run0 : Option (Grid 12) := box27686_13_gram714_run0Rows.map Grid.ofRows
private theorem box27686_13_gram714_run0_eq : (box27686_13_gram712_right.bind (run row27686Orientation.signs 12 0x9783408164518073765384a1547184a7817387a175a1a471)) = box27686_13_gram714_run0 := by decide +kernel

private theorem box27686_13_gram714_run : box27686_13_gram712_right.bind (run row27686Orientation.signs 12 0x9783408164518073765384a1547184a7817387a175a1a471) = box27686_13_gram714_run0 :=
  box27686_13_gram714_run0_eq

private def box27686_13_gram714_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram714_run0 0 0 3 7 (92565173774583) false).map Grid.toRows)
private def box27686_13_gram714_left : Option (Grid 12) := box27686_13_gram714_leftRows.map Grid.ofRows
private theorem box27686_13_gram714_left_eq : splitChild? row27686Orientation.signs box27686_13_gram714_run0 0 0 3 7 (92565173774583) false = box27686_13_gram714_left := by decide +kernel

private def box27686_13_gram714_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram714_run0 0 0 3 7 (92565173774583) true).map Grid.toRows)
private def box27686_13_gram714_right : Option (Grid 12) := box27686_13_gram714_rightRows.map Grid.ofRows
private theorem box27686_13_gram714_right_eq : splitChild? row27686Orientation.signs box27686_13_gram714_run0 0 0 3 7 (92565173774583) true = box27686_13_gram714_right := by decide +kernel

private def box27686_13_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram714_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375978386736352763287a1954196b863a8528686a5a6859183857382738173a653635287a185a18571327098405273917381738073a371537170313270))).map Grid.toRows)
private def box27686_13_gram715_run0 : Option (Grid 12) := box27686_13_gram715_run0Rows.map Grid.ofRows
private theorem box27686_13_gram715_run0_eq : (box27686_13_gram714_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375978386736352763287a1954196b863a8528686a5a6859183857382738173a653635287a185a18571327098405273917381738073a371537170313270)) = box27686_13_gram715_run0 := by decide +kernel

private def box27686_13_gram715_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram715_run0.bind (run row27686Orientation.signs 4 0x63b996b8b39898b6))).map Grid.toRows)
private def box27686_13_gram715_run32 : Option (Grid 12) := box27686_13_gram715_run32Rows.map Grid.ofRows
private theorem box27686_13_gram715_run32_eq : (box27686_13_gram715_run0.bind (run row27686Orientation.signs 4 0x63b996b8b39898b6)) = box27686_13_gram715_run32 := by decide +kernel

private theorem box27686_13_gram715_run : box27686_13_gram714_left.bind (run row27686Orientation.signs 36 0x63b996b8b39898b696756375978386736352763287a1954196b863a8528686a5a6859183857382738173a653635287a185a18571327098405273917381738073a371537170313270) = box27686_13_gram715_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x63b996b8b39898b696756375978386736352763287a1954196b863a8528686a5a6859183857382738173a653635287a185a18571327098405273917381738073a371537170313270 box27686_13_gram715_run0_eq (box27686_13_gram715_run32_eq)

def box27686_13_gram715 : Tree 12 := .close 36 0x63b996b8b39898b696756375978386736352763287a1954196b863a8528686a5a6859183857382738173a653635287a185a18571327098405273917381738073a371537170313270
private theorem box27686_13_gram715_checked : box27686_13_gram715.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram714_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram715_run (by decide +kernel)

private def box27686_13_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram714_right.bind (run row27686Orientation.signs 32 0x409898b69675978386736352763284a195416370984096b8638760875286826591838673827360726352763287a14081984063a8a6858573527381738073a653635287a185a184a1408184903270864064a585735273917381738073a6536072a37153717031))).map Grid.toRows)
private def box27686_13_gram716_run0 : Option (Grid 12) := box27686_13_gram716_run0Rows.map Grid.ofRows
private theorem box27686_13_gram716_run0_eq : (box27686_13_gram714_right.bind (run row27686Orientation.signs 32 0x409898b69675978386736352763284a195416370984096b8638760875286826591838673827360726352763287a14081984063a8a6858573527381738073a653635287a185a184a1408184903270864064a585735273917381738073a6536072a37153717031)) = box27686_13_gram716_run0 := by decide +kernel

private def box27686_13_gram716_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram716_run0.bind (run row27686Orientation.signs 19 0x409898b69675978386736352763284a195416370984096b86387608752868265918386738273))).map Grid.toRows)
private def box27686_13_gram716_run32 : Option (Grid 12) := box27686_13_gram716_run32Rows.map Grid.ofRows
private theorem box27686_13_gram716_run32_eq : (box27686_13_gram716_run0.bind (run row27686Orientation.signs 19 0x409898b69675978386736352763284a195416370984096b86387608752868265918386738273)) = box27686_13_gram716_run32 := by decide +kernel

private theorem box27686_13_gram716_run : box27686_13_gram714_right.bind (run row27686Orientation.signs 51 0x409898b69675978386736352763284a195416370984096b8638760875286826591838673827360726352763287a14081984063a8a6858573527381738073a653635287a185a184a1408184903270864064a585735273917381738073a6536072a37153717031) = box27686_13_gram716_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x409898b69675978386736352763284a195416370984096b8638760875286826591838673827360726352763287a14081984063a8a6858573527381738073a653635287a185a184a1408184903270864064a585735273917381738073a6536072a37153717031 box27686_13_gram716_run0_eq (box27686_13_gram716_run32_eq)

def box27686_13_gram716 : Tree 12 := .close 51 0x409898b69675978386736352763284a195416370984096b8638760875286826591838673827360726352763287a14081984063a8a6858573527381738073a653635287a185a184a1408184903270864064a585735273917381738073a6536072a37153717031
private theorem box27686_13_gram716_checked : box27686_13_gram716.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram714_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram716_run (by decide +kernel)

def box27686_13_gram714 : Tree 12 := .split 12 0x9783408164518073765384a1547184a7817387a175a1a471 3 7 (92565173774583) box27686_13_gram715 box27686_13_gram716
private theorem box27686_13_gram714_checked : box27686_13_gram714.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram712_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram714_run box27686_13_gram714_left_eq box27686_13_gram714_right_eq box27686_13_gram715_checked box27686_13_gram716_checked

def box27686_13_gram712 : Tree 12 := .split 18 0x76536320607276536320607284908473a27381734390327075a1a3715371407176517031 1 10 (55436766490183) box27686_13_gram713 box27686_13_gram714
private theorem box27686_13_gram712_checked : box27686_13_gram712.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram710_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram712_run box27686_13_gram712_left_eq box27686_13_gram712_right_eq box27686_13_gram713_checked box27686_13_gram714_checked

def box27686_13_gram710 : Tree 12 := .split 6 0x978392733270983080737031 1 7 (-32215663721436) box27686_13_gram711 box27686_13_gram712
private theorem box27686_13_gram710_checked : box27686_13_gram710.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram709_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram710_run box27686_13_gram710_left_eq box27686_13_gram710_right_eq box27686_13_gram711_checked box27686_13_gram712_checked

private def box27686_13_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram709_right.bind (run row27686Orientation.signs 18 0xb398b78398319183847392738173807387a1408184909180327098308473817380737031))).map Grid.toRows)
private def box27686_13_gram717_run0 : Option (Grid 12) := box27686_13_gram717_run0Rows.map Grid.ofRows
private theorem box27686_13_gram717_run0_eq : (box27686_13_gram709_right.bind (run row27686Orientation.signs 18 0xb398b78398319183847392738173807387a1408184909180327098308473817380737031)) = box27686_13_gram717_run0 := by decide +kernel

private theorem box27686_13_gram717_run : box27686_13_gram709_right.bind (run row27686Orientation.signs 18 0xb398b78398319183847392738173807387a1408184909180327098308473817380737031) = box27686_13_gram717_run0 :=
  box27686_13_gram717_run0_eq

private def box27686_13_gram717_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram717_run0 0 0 1 7 (-32215663721436) false).map Grid.toRows)
private def box27686_13_gram717_left : Option (Grid 12) := box27686_13_gram717_leftRows.map Grid.ofRows
private theorem box27686_13_gram717_left_eq : splitChild? row27686Orientation.signs box27686_13_gram717_run0 0 0 1 7 (-32215663721436) false = box27686_13_gram717_left := by decide +kernel

private def box27686_13_gram717_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram717_run0 0 0 1 7 (-32215663721436) true).map Grid.toRows)
private def box27686_13_gram717_right : Option (Grid 12) := box27686_13_gram717_rightRows.map Grid.ofRows
private theorem box27686_13_gram717_right_eq : splitChild? row27686Orientation.signs box27686_13_gram717_run0 0 0 1 7 (-32215663721436) true = box27686_13_gram717_right := by decide +kernel

private def box27686_13_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram717_left.bind (run row27686Orientation.signs 25 0x917497839183817387a19871974187418490984091748174978391838173807387a184a140819871a4719741873170318490))).map Grid.toRows)
private def box27686_13_gram718_run0 : Option (Grid 12) := box27686_13_gram718_run0Rows.map Grid.ofRows
private theorem box27686_13_gram718_run0_eq : (box27686_13_gram717_left.bind (run row27686Orientation.signs 25 0x917497839183817387a19871974187418490984091748174978391838173807387a184a140819871a4719741873170318490)) = box27686_13_gram718_run0 := by decide +kernel

private theorem box27686_13_gram718_run : box27686_13_gram717_left.bind (run row27686Orientation.signs 25 0x917497839183817387a19871974187418490984091748174978391838173807387a184a140819871a4719741873170318490) = box27686_13_gram718_run0 :=
  box27686_13_gram718_run0_eq

def box27686_13_gram718 : Tree 12 := .close 25 0x917497839183817387a19871974187418490984091748174978391838173807387a184a140819871a4719741873170318490
private theorem box27686_13_gram718_checked : box27686_13_gram718.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram717_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram718_run (by decide +kernel)

private def box27686_13_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram717_right.bind (run row27686Orientation.signs 8 0x6320217385713270b083607276517031))).map Grid.toRows)
private def box27686_13_gram719_run0 : Option (Grid 12) := box27686_13_gram719_run0Rows.map Grid.ofRows
private theorem box27686_13_gram719_run0_eq : (box27686_13_gram717_right.bind (run row27686Orientation.signs 8 0x6320217385713270b083607276517031)) = box27686_13_gram719_run0 := by decide +kernel

private theorem box27686_13_gram719_run : box27686_13_gram717_right.bind (run row27686Orientation.signs 8 0x6320217385713270b083607276517031) = box27686_13_gram719_run0 :=
  box27686_13_gram719_run0_eq

private def box27686_13_gram719_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram719_run0 0 0 1 10 (55436766490183) false).map Grid.toRows)
private def box27686_13_gram719_left : Option (Grid 12) := box27686_13_gram719_leftRows.map Grid.ofRows
private theorem box27686_13_gram719_left_eq : splitChild? row27686Orientation.signs box27686_13_gram719_run0 0 0 1 10 (55436766490183) false = box27686_13_gram719_left := by decide +kernel

private def box27686_13_gram719_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram719_run0 0 0 1 10 (55436766490183) true).map Grid.toRows)
private def box27686_13_gram719_right : Option (Grid 12) := box27686_13_gram719_rightRows.map Grid.ofRows
private theorem box27686_13_gram719_right_eq : splitChild? row27686Orientation.signs box27686_13_gram719_run0 0 0 1 10 (55436766490183) true = box27686_13_gram719_right := by decide +kernel

private def box27686_13_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram719_left.bind (run row27686Orientation.signs 32 0x31203287218782b6b25332708640b398b586528660847081408164518490864064a561a5a6858273527381738073a653607287a185a184a182a17081408154715371645198318490637061a5a6859183857381738073765387a185a175a184a154a1a471a371))).map Grid.toRows)
private def box27686_13_gram720_run0 : Option (Grid 12) := box27686_13_gram720_run0Rows.map Grid.ofRows
private theorem box27686_13_gram720_run0_eq : (box27686_13_gram719_left.bind (run row27686Orientation.signs 32 0x31203287218782b6b25332708640b398b586528660847081408164518490864064a561a5a6858273527381738073a653607287a185a184a182a17081408154715371645198318490637061a5a6859183857381738073765387a185a175a184a154a1a471a371)) = box27686_13_gram720_run0 := by decide +kernel

private def box27686_13_gram720_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram720_run0.bind (run row27686Orientation.signs 19 0x31203287218782b6b25332708640b398b586528660847081408164518490864064a561a5a685))).map Grid.toRows)
private def box27686_13_gram720_run32 : Option (Grid 12) := box27686_13_gram720_run32Rows.map Grid.ofRows
private theorem box27686_13_gram720_run32_eq : (box27686_13_gram720_run0.bind (run row27686Orientation.signs 19 0x31203287218782b6b25332708640b398b586528660847081408164518490864064a561a5a685)) = box27686_13_gram720_run32 := by decide +kernel

private theorem box27686_13_gram720_run : box27686_13_gram719_left.bind (run row27686Orientation.signs 51 0x31203287218782b6b25332708640b398b586528660847081408164518490864064a561a5a6858273527381738073a653607287a185a184a182a17081408154715371645198318490637061a5a6859183857381738073765387a185a175a184a154a1a471a371) = box27686_13_gram720_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x31203287218782b6b25332708640b398b586528660847081408164518490864064a561a5a6858273527381738073a653607287a185a184a182a17081408154715371645198318490637061a5a6859183857381738073765387a185a175a184a154a1a471a371 box27686_13_gram720_run0_eq (box27686_13_gram720_run32_eq)

def box27686_13_gram720 : Tree 12 := .close 51 0x31203287218782b6b25332708640b398b586528660847081408164518490864064a561a5a6858273527381738073a653607287a185a184a182a17081408154715371645198318490637061a5a6859183857381738073765387a185a175a184a154a1a471a371
private theorem box27686_13_gram720_checked : box27686_13_gram720.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram719_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram720_run (by decide +kernel)

private def box27686_13_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram719_right.bind (run row27686Orientation.signs 27 0x8490765384a1b781a08140816451b180b09861a5a685b1939783857354715371983190318173a073807387a185a175a184a1a471a271))).map Grid.toRows)
private def box27686_13_gram721_run0 : Option (Grid 12) := box27686_13_gram721_run0Rows.map Grid.ofRows
private theorem box27686_13_gram721_run0_eq : (box27686_13_gram719_right.bind (run row27686Orientation.signs 27 0x8490765384a1b781a08140816451b180b09861a5a685b1939783857354715371983190318173a073807387a185a175a184a1a471a271)) = box27686_13_gram721_run0 := by decide +kernel

private theorem box27686_13_gram721_run : box27686_13_gram719_right.bind (run row27686Orientation.signs 27 0x8490765384a1b781a08140816451b180b09861a5a685b1939783857354715371983190318173a073807387a185a175a184a1a471a271) = box27686_13_gram721_run0 :=
  box27686_13_gram721_run0_eq

private def box27686_13_gram721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram721_run0 0 0 3 7 (104545043323263) false).map Grid.toRows)
private def box27686_13_gram721_left : Option (Grid 12) := box27686_13_gram721_leftRows.map Grid.ofRows
private theorem box27686_13_gram721_left_eq : splitChild? row27686Orientation.signs box27686_13_gram721_run0 0 0 3 7 (104545043323263) false = box27686_13_gram721_left := by decide +kernel

private def box27686_13_gram721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram721_run0 0 0 3 7 (104545043323263) true).map Grid.toRows)
private def box27686_13_gram721_right : Option (Grid 12) := box27686_13_gram721_rightRows.map Grid.ofRows
private theorem box27686_13_gram721_right_eq : splitChild? row27686Orientation.signs box27686_13_gram721_run0 0 0 3 7 (104545043323263) true = box27686_13_gram721_right := by decide +kernel

private def box27686_13_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram721_left.bind (run row27686Orientation.signs 32 0x98b696759783763286719541983176212180637096b863a86187608782b661759183867381738073a653635261527632637060a996b863a8b2975286a97497838273a65376536072635287a182a1b781983192a0b180637032708640b098b19764a5a685a974a983978391838573527381732173a0738073a65376536072a371537170313270))).map Grid.toRows)
private def box27686_13_gram722_run0 : Option (Grid 12) := box27686_13_gram722_run0Rows.map Grid.ofRows
private theorem box27686_13_gram722_run0_eq : (box27686_13_gram721_left.bind (run row27686Orientation.signs 32 0x98b696759783763286719541983176212180637096b863a86187608782b661759183867381738073a653635261527632637060a996b863a8b2975286a97497838273a65376536072635287a182a1b781983192a0b180637032708640b098b19764a5a685a974a983978391838573527381732173a0738073a65376536072a371537170313270)) = box27686_13_gram722_run0 := by decide +kernel

private def box27686_13_gram722_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram722_run0.bind (run row27686Orientation.signs 32 0x98b696759783763286719541983176212180637096b863a86187608782b661759183867381738073a653635261527632637060a996b863a8b2975286a97497838273a6537653))).map Grid.toRows)
private def box27686_13_gram722_run32 : Option (Grid 12) := box27686_13_gram722_run32Rows.map Grid.ofRows
private theorem box27686_13_gram722_run32_eq : (box27686_13_gram722_run0.bind (run row27686Orientation.signs 32 0x98b696759783763286719541983176212180637096b863a86187608782b661759183867381738073a653635261527632637060a996b863a8b2975286a97497838273a6537653)) = box27686_13_gram722_run32 := by decide +kernel

private def box27686_13_gram722_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram722_run32.bind (run row27686Orientation.signs 3 0x98b696759783))).map Grid.toRows)
private def box27686_13_gram722_run64 : Option (Grid 12) := box27686_13_gram722_run64Rows.map Grid.ofRows
private theorem box27686_13_gram722_run64_eq : (box27686_13_gram722_run32.bind (run row27686Orientation.signs 3 0x98b696759783)) = box27686_13_gram722_run64 := by decide +kernel

private theorem box27686_13_gram722_run : box27686_13_gram721_left.bind (run row27686Orientation.signs 67 0x98b696759783763286719541983176212180637096b863a86187608782b661759183867381738073a653635261527632637060a996b863a8b2975286a97497838273a65376536072635287a182a1b781983192a0b180637032708640b098b19764a5a685a974a983978391838573527381732173a0738073a65376536072a371537170313270) = box27686_13_gram722_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x98b696759783763286719541983176212180637096b863a86187608782b661759183867381738073a653635261527632637060a996b863a8b2975286a97497838273a65376536072635287a182a1b781983192a0b180637032708640b098b19764a5a685a974a983978391838573527381732173a0738073a65376536072a371537170313270 box27686_13_gram722_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x98b696759783763286719541983176212180637096b863a86187608782b661759183867381738073a653635261527632637060a996b863a8b2975286a97497838273a6537653 box27686_13_gram722_run32_eq (box27686_13_gram722_run64_eq))

def box27686_13_gram722 : Tree 12 := .close 67 0x98b696759783763286719541983176212180637096b863a86187608782b661759183867381738073a653635261527632637060a996b863a8b2975286a97497838273a65376536072635287a182a1b781983192a0b180637032708640b098b19764a5a685a974a983978391838573527381732173a0738073a65376536072a371537170313270
private theorem box27686_13_gram722_checked : box27686_13_gram722.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram721_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram722_run (by decide +kernel)

private def box27686_13_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram721_right.bind (run row27686Orientation.signs 32 0x9672976292a07680864086b960a996b8a685a97497838073967287a185a184a1645198319731903192a0864064a561a5a685a974a983918385738173a0738073a65364536072a371637153714371973170316370))).map Grid.toRows)
private def box27686_13_gram723_run0 : Option (Grid 12) := box27686_13_gram723_run0Rows.map Grid.ofRows
private theorem box27686_13_gram723_run0_eq : (box27686_13_gram721_right.bind (run row27686Orientation.signs 32 0x9672976292a07680864086b960a996b8a685a97497838073967287a185a184a1645198319731903192a0864064a561a5a685a974a983918385738173a0738073a65364536072a371637153714371973170316370)) = box27686_13_gram723_run0 := by decide +kernel

private def box27686_13_gram723_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram723_run0.bind (run row27686Orientation.signs 10 0x9672976292a07680864086b960a996b8a685a974))).map Grid.toRows)
private def box27686_13_gram723_run32 : Option (Grid 12) := box27686_13_gram723_run32Rows.map Grid.ofRows
private theorem box27686_13_gram723_run32_eq : (box27686_13_gram723_run0.bind (run row27686Orientation.signs 10 0x9672976292a07680864086b960a996b8a685a974)) = box27686_13_gram723_run32 := by decide +kernel

private theorem box27686_13_gram723_run : box27686_13_gram721_right.bind (run row27686Orientation.signs 42 0x9672976292a07680864086b960a996b8a685a97497838073967287a185a184a1645198319731903192a0864064a561a5a685a974a983918385738173a0738073a65364536072a371637153714371973170316370) = box27686_13_gram723_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x9672976292a07680864086b960a996b8a685a97497838073967287a185a184a1645198319731903192a0864064a561a5a685a974a983918385738173a0738073a65364536072a371637153714371973170316370 box27686_13_gram723_run0_eq (box27686_13_gram723_run32_eq)

def box27686_13_gram723 : Tree 12 := .close 42 0x9672976292a07680864086b960a996b8a685a97497838073967287a185a184a1645198319731903192a0864064a561a5a685a974a983918385738173a0738073a65364536072a371637153714371973170316370
private theorem box27686_13_gram723_checked : box27686_13_gram723.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram721_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram723_run (by decide +kernel)

def box27686_13_gram721 : Tree 12 := .split 27 0x8490765384a1b781a08140816451b180b09861a5a685b1939783857354715371983190318173a073807387a185a175a184a1a471a271 3 7 (104545043323263) box27686_13_gram722 box27686_13_gram723
private theorem box27686_13_gram721_checked : box27686_13_gram721.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram719_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram721_run box27686_13_gram721_left_eq box27686_13_gram721_right_eq box27686_13_gram722_checked box27686_13_gram723_checked

def box27686_13_gram719 : Tree 12 := .split 8 0x6320217385713270b083607276517031 1 10 (55436766490183) box27686_13_gram720 box27686_13_gram721
private theorem box27686_13_gram719_checked : box27686_13_gram719.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram717_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram719_run box27686_13_gram719_left_eq box27686_13_gram719_right_eq box27686_13_gram720_checked box27686_13_gram721_checked

def box27686_13_gram717 : Tree 12 := .split 18 0xb398b78398319183847392738173807387a1408184909180327098308473817380737031 1 7 (-32215663721436) box27686_13_gram718 box27686_13_gram719
private theorem box27686_13_gram717_checked : box27686_13_gram717.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram709_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram717_run box27686_13_gram717_left_eq box27686_13_gram717_right_eq box27686_13_gram718_checked box27686_13_gram719_checked

def box27686_13_gram709 : Tree 12 := .split 2 0x87a175a1 3 7 (98555108548923) box27686_13_gram710 box27686_13_gram717
private theorem box27686_13_gram709_checked : box27686_13_gram709.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram701_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram709_run box27686_13_gram709_left_eq box27686_13_gram709_right_eq box27686_13_gram710_checked box27686_13_gram717_checked

def box27686_13_gram701 : Tree 12 := .split 0 0x0 1 10 (43826215105809) box27686_13_gram702 box27686_13_gram709
private theorem box27686_13_gram701_checked : box27686_13_gram701.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram699_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram701_run box27686_13_gram701_left_eq box27686_13_gram701_right_eq box27686_13_gram702_checked box27686_13_gram709_checked

def box27686_13_gram699 : Tree 12 := .split 2 0x84934371 1 7 (-43826215105810) box27686_13_gram700 box27686_13_gram701
theorem box27686_13_gram699_checked : box27686_13_gram699.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram677_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram699_run box27686_13_gram699_left_eq box27686_13_gram699_right_eq box27686_13_gram700_checked box27686_13_gram701_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
