module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_15_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram812_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_15_gram813_run0 : Option (Grid 12) := box27686_15_gram813_run0Rows.map Grid.ofRows
private theorem box27686_15_gram813_run0_eq : (box27686_15_gram812_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_15_gram813_run0 := by decide +kernel

private theorem box27686_15_gram813_run : box27686_15_gram812_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_15_gram813_run0 :=
  box27686_15_gram813_run0_eq

private def box27686_15_gram813_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram813_run0 0 0 1 10 (91084123580941) false).map Grid.toRows)
private def box27686_15_gram813_left : Option (Grid 12) := box27686_15_gram813_leftRows.map Grid.ofRows
private theorem box27686_15_gram813_left_eq : splitChild? row27686Orientation.signs box27686_15_gram813_run0 0 0 1 10 (91084123580941) false = box27686_15_gram813_left := by decide +kernel

private def box27686_15_gram813_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram813_run0 0 0 1 10 (91084123580941) true).map Grid.toRows)
private def box27686_15_gram813_right : Option (Grid 12) := box27686_15_gram813_rightRows.map Grid.ofRows
private theorem box27686_15_gram813_right_eq : splitChild? row27686Orientation.signs box27686_15_gram813_run0 0 0 1 10 (91084123580941) true = box27686_15_gram813_right := by decide +kernel

private def box27686_15_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram813_left.bind (run row27686Orientation.signs 32 0x87a1874184909840718481748173807387a1408184718741849098408173807387a184a1a4814081873184a08193a081408184a084909180917497838173807387a1a081a051983081738073507387a175a1a471))).map Grid.toRows)
private def box27686_15_gram814_run0 : Option (Grid 12) := box27686_15_gram814_run0Rows.map Grid.ofRows
private theorem box27686_15_gram814_run0_eq : (box27686_15_gram813_left.bind (run row27686Orientation.signs 32 0x87a1874184909840718481748173807387a1408184718741849098408173807387a184a1a4814081873184a08193a081408184a084909180917497838173807387a1a081a051983081738073507387a175a1a471)) = box27686_15_gram814_run0 := by decide +kernel

private def box27686_15_gram814_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram814_run0.bind (run row27686Orientation.signs 10 0x87a1874184909840718481748173807387a14081))).map Grid.toRows)
private def box27686_15_gram814_run32 : Option (Grid 12) := box27686_15_gram814_run32Rows.map Grid.ofRows
private theorem box27686_15_gram814_run32_eq : (box27686_15_gram814_run0.bind (run row27686Orientation.signs 10 0x87a1874184909840718481748173807387a14081)) = box27686_15_gram814_run32 := by decide +kernel

private theorem box27686_15_gram814_run : box27686_15_gram813_left.bind (run row27686Orientation.signs 42 0x87a1874184909840718481748173807387a1408184718741849098408173807387a184a1a4814081873184a08193a081408184a084909180917497838173807387a1a081a051983081738073507387a175a1a471) = box27686_15_gram814_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x87a1874184909840718481748173807387a1408184718741849098408173807387a184a1a4814081873184a08193a081408184a084909180917497838173807387a1a081a051983081738073507387a175a1a471 box27686_15_gram814_run0_eq (box27686_15_gram814_run32_eq)

def box27686_15_gram814 : Tree 12 := .close 42 0x87a1874184909840718481748173807387a1408184718741849098408173807387a184a1a4814081873184a08193a081408184a084909180917497838173807387a1a081a051983081738073507387a175a1a471
private theorem box27686_15_gram814_checked : box27686_15_gram814.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram813_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram814_run (by decide +kernel)

private def box27686_15_gram815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram813_right.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_15_gram815_run0 : Option (Grid 12) := box27686_15_gram815_run0Rows.map Grid.ofRows
private theorem box27686_15_gram815_run0_eq : (box27686_15_gram813_right.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_15_gram815_run0 := by decide +kernel

private theorem box27686_15_gram815_run : box27686_15_gram813_right.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_15_gram815_run0 :=
  box27686_15_gram815_run0_eq

private def box27686_15_gram815_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram815_run0 0 0 3 7 (99178382928233) false).map Grid.toRows)
private def box27686_15_gram815_left : Option (Grid 12) := box27686_15_gram815_leftRows.map Grid.ofRows
private theorem box27686_15_gram815_left_eq : splitChild? row27686Orientation.signs box27686_15_gram815_run0 0 0 3 7 (99178382928233) false = box27686_15_gram815_left := by decide +kernel

private def box27686_15_gram815_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram815_run0 0 0 3 7 (99178382928233) true).map Grid.toRows)
private def box27686_15_gram815_right : Option (Grid 12) := box27686_15_gram815_rightRows.map Grid.ofRows
private theorem box27686_15_gram815_right_eq : splitChild? row27686Orientation.signs box27686_15_gram815_run0 0 0 3 7 (99178382928233) true = box27686_15_gram815_right := by decide +kernel

private def box27686_15_gram816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram815_left.bind (run row27686Orientation.signs 10 0xa941403192304371a05143a787a35073a3713270))).map Grid.toRows)
private def box27686_15_gram816_run0 : Option (Grid 12) := box27686_15_gram816_run0Rows.map Grid.ofRows
private theorem box27686_15_gram816_run0_eq : (box27686_15_gram815_left.bind (run row27686Orientation.signs 10 0xa941403192304371a05143a787a35073a3713270)) = box27686_15_gram816_run0 := by decide +kernel

private theorem box27686_15_gram816_run : box27686_15_gram815_left.bind (run row27686Orientation.signs 10 0xa941403192304371a05143a787a35073a3713270) = box27686_15_gram816_run0 :=
  box27686_15_gram816_run0_eq

private def box27686_15_gram816_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram816_run0 0 0 1 7 (-56386349537031) false).map Grid.toRows)
private def box27686_15_gram816_left : Option (Grid 12) := box27686_15_gram816_leftRows.map Grid.ofRows
private theorem box27686_15_gram816_left_eq : splitChild? row27686Orientation.signs box27686_15_gram816_run0 0 0 1 7 (-56386349537031) false = box27686_15_gram816_left := by decide +kernel

private def box27686_15_gram816_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram816_run0 0 0 1 7 (-56386349537031) true).map Grid.toRows)
private def box27686_15_gram816_right : Option (Grid 12) := box27686_15_gram816_rightRows.map Grid.ofRows
private theorem box27686_15_gram816_right_eq : splitChild? row27686Orientation.signs box27686_15_gram816_run0 0 0 1 7 (-56386349537031) true = box27686_15_gram816_right := by decide +kernel

private def box27686_15_gram817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram816_left.bind (run row27686Orientation.signs 16 0x87a18731819391739174978387a198a0a940983087a3a0738073a471a3717031))).map Grid.toRows)
private def box27686_15_gram817_run0 : Option (Grid 12) := box27686_15_gram817_run0Rows.map Grid.ofRows
private theorem box27686_15_gram817_run0_eq : (box27686_15_gram816_left.bind (run row27686Orientation.signs 16 0x87a18731819391739174978387a198a0a940983087a3a0738073a471a3717031)) = box27686_15_gram817_run0 := by decide +kernel

private theorem box27686_15_gram817_run : box27686_15_gram816_left.bind (run row27686Orientation.signs 16 0x87a18731819391739174978387a198a0a940983087a3a0738073a471a3717031) = box27686_15_gram817_run0 :=
  box27686_15_gram817_run0_eq

def box27686_15_gram817 : Tree 12 := .close 16 0x87a18731819391739174978387a198a0a940983087a3a0738073a471a3717031
private theorem box27686_15_gram817_checked : box27686_15_gram817.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram816_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram817_run (by decide +kernel)

private def box27686_15_gram818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram816_right.bind (run row27686Orientation.signs 32 0xb072b762b2817081827187318031218076b9b798b198b09882a7b1977184917481939783917381738073967287a1b78198718471973187319031803192a08490a9809840b19884a7a487b184a974917481939783b1839173817380737653637287a1a081973187319031b398917481939783917380737653637287a184909840b794917481939783b08380737653637287a18471a271534184a09174849381939783a2732173403198a03270a940a0738073914387a175a15471a37143717031))).map Grid.toRows)
private def box27686_15_gram818_run0 : Option (Grid 12) := box27686_15_gram818_run0Rows.map Grid.ofRows
private theorem box27686_15_gram818_run0_eq : (box27686_15_gram816_right.bind (run row27686Orientation.signs 32 0xb072b762b2817081827187318031218076b9b798b198b09882a7b1977184917481939783917381738073967287a1b78198718471973187319031803192a08490a9809840b19884a7a487b184a974917481939783b1839173817380737653637287a1a081973187319031b398917481939783917380737653637287a184909840b794917481939783b08380737653637287a18471a271534184a09174849381939783a2732173403198a03270a940a0738073914387a175a15471a37143717031)) = box27686_15_gram818_run0 := by decide +kernel

private def box27686_15_gram818_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram818_run0.bind (run row27686Orientation.signs 32 0xb072b762b2817081827187318031218076b9b798b198b09882a7b1977184917481939783917381738073967287a1b78198718471973187319031803192a08490a9809840b19884a7a487b184a974917481939783b1839173817380737653637287a1a081973187319031b398917481939783917380737653637287a184909840))).map Grid.toRows)
private def box27686_15_gram818_run32 : Option (Grid 12) := box27686_15_gram818_run32Rows.map Grid.ofRows
private theorem box27686_15_gram818_run32_eq : (box27686_15_gram818_run0.bind (run row27686Orientation.signs 32 0xb072b762b2817081827187318031218076b9b798b198b09882a7b1977184917481939783917381738073967287a1b78198718471973187319031803192a08490a9809840b19884a7a487b184a974917481939783b1839173817380737653637287a1a081973187319031b398917481939783917380737653637287a184909840)) = box27686_15_gram818_run32 := by decide +kernel

private def box27686_15_gram818_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram818_run32.bind (run row27686Orientation.signs 32 0xb072b762b2817081827187318031218076b9b798b198b09882a7b1977184917481939783917381738073967287a1b78198718471973187319031803192a08490))).map Grid.toRows)
private def box27686_15_gram818_run64 : Option (Grid 12) := box27686_15_gram818_run64Rows.map Grid.ofRows
private theorem box27686_15_gram818_run64_eq : (box27686_15_gram818_run32.bind (run row27686Orientation.signs 32 0xb072b762b2817081827187318031218076b9b798b198b09882a7b1977184917481939783917381738073967287a1b78198718471973187319031803192a08490)) = box27686_15_gram818_run64 := by decide +kernel

private theorem box27686_15_gram818_run : box27686_15_gram816_right.bind (run row27686Orientation.signs 96 0xb072b762b2817081827187318031218076b9b798b198b09882a7b1977184917481939783917381738073967287a1b78198718471973187319031803192a08490a9809840b19884a7a487b184a974917481939783b1839173817380737653637287a1a081973187319031b398917481939783917380737653637287a184909840b794917481939783b08380737653637287a18471a271534184a09174849381939783a2732173403198a03270a940a0738073914387a175a15471a37143717031) = box27686_15_gram818_run64 :=
  run_from_eq row27686Orientation.signs 32 64 0xb072b762b2817081827187318031218076b9b798b198b09882a7b1977184917481939783917381738073967287a1b78198718471973187319031803192a08490a9809840b19884a7a487b184a974917481939783b1839173817380737653637287a1a081973187319031b398917481939783917380737653637287a184909840b794917481939783b08380737653637287a18471a271534184a09174849381939783a2732173403198a03270a940a0738073914387a175a15471a37143717031 box27686_15_gram818_run0_eq (run_from_eq row27686Orientation.signs 32 32 0xb072b762b2817081827187318031218076b9b798b198b09882a7b1977184917481939783917381738073967287a1b78198718471973187319031803192a08490a9809840b19884a7a487b184a974917481939783b1839173817380737653637287a1a081973187319031b398917481939783917380737653637287a184909840 box27686_15_gram818_run32_eq (box27686_15_gram818_run64_eq))

def box27686_15_gram818 : Tree 12 := .close 96 0xb072b762b2817081827187318031218076b9b798b198b09882a7b1977184917481939783917381738073967287a1b78198718471973187319031803192a08490a9809840b19884a7a487b184a974917481939783b1839173817380737653637287a1a081973187319031b398917481939783917380737653637287a184909840b794917481939783b08380737653637287a18471a271534184a09174849381939783a2732173403198a03270a940a0738073914387a175a15471a37143717031
private theorem box27686_15_gram818_checked : box27686_15_gram818.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram816_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram818_run (by decide +kernel)

def box27686_15_gram816 : Tree 12 := .split 10 0xa941403192304371a05143a787a35073a3713270 1 7 (-56386349537031) box27686_15_gram817 box27686_15_gram818
private theorem box27686_15_gram816_checked : box27686_15_gram816.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram815_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram816_run box27686_15_gram816_left_eq box27686_15_gram816_right_eq box27686_15_gram817_checked box27686_15_gram818_checked

private def box27686_15_gram819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram815_right.bind (run row27686Orientation.signs 3 0xa051a9415073))).map Grid.toRows)
private def box27686_15_gram819_run0 : Option (Grid 12) := box27686_15_gram819_run0Rows.map Grid.ofRows
private theorem box27686_15_gram819_run0_eq : (box27686_15_gram815_right.bind (run row27686Orientation.signs 3 0xa051a9415073)) = box27686_15_gram819_run0 := by decide +kernel

private theorem box27686_15_gram819_run : box27686_15_gram815_right.bind (run row27686Orientation.signs 3 0xa051a9415073) = box27686_15_gram819_run0 :=
  box27686_15_gram819_run0_eq

private def box27686_15_gram819_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram819_run0 0 0 1 7 (-56386349537031) false).map Grid.toRows)
private def box27686_15_gram819_left : Option (Grid 12) := box27686_15_gram819_leftRows.map Grid.ofRows
private theorem box27686_15_gram819_left_eq : splitChild? row27686Orientation.signs box27686_15_gram819_run0 0 0 1 7 (-56386349537031) false = box27686_15_gram819_left := by decide +kernel

private def box27686_15_gram819_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram819_run0 0 0 1 7 (-56386349537031) true).map Grid.toRows)
private def box27686_15_gram819_right : Option (Grid 12) := box27686_15_gram819_rightRows.map Grid.ofRows
private theorem box27686_15_gram819_right_eq : splitChild? row27686Orientation.signs box27686_15_gram819_run0 0 0 1 7 (-56386349537031) true = box27686_15_gram819_right := by decide +kernel

private def box27686_15_gram820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram819_left.bind (run row27686Orientation.signs 28 0x10a881a480a4a184a0848193917384a08490a480917484939783807387a1403198a0a940984084a787a3a0738073a471a371437187317031))).map Grid.toRows)
private def box27686_15_gram820_run0 : Option (Grid 12) := box27686_15_gram820_run0Rows.map Grid.ofRows
private theorem box27686_15_gram820_run0_eq : (box27686_15_gram819_left.bind (run row27686Orientation.signs 28 0x10a881a480a4a184a0848193917384a08490a480917484939783807387a1403198a0a940984084a787a3a0738073a471a371437187317031)) = box27686_15_gram820_run0 := by decide +kernel

private theorem box27686_15_gram820_run : box27686_15_gram819_left.bind (run row27686Orientation.signs 28 0x10a881a480a4a184a0848193917384a08490a480917484939783807387a1403198a0a940984084a787a3a0738073a471a371437187317031) = box27686_15_gram820_run0 :=
  box27686_15_gram820_run0_eq

def box27686_15_gram820 : Tree 12 := .close 28 0x10a881a480a4a184a0848193917384a08490a480917484939783807387a1403198a0a940984084a787a3a0738073a471a371437187317031
private theorem box27686_15_gram820_checked : box27686_15_gram820.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram819_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram820_run (by decide +kernel)

private def box27686_15_gram821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram819_right.bind (run row27686Orientation.signs 32 0x52b6b562b28182715271218082a7b597b197819397839173807387a1b781957197318731b18491749783b18391838273817387a1b7938193b39891749783817387a1819391738741849098409174978384a0983084a7807387a1403187a3a07375a1a471a37143717031))).map Grid.toRows)
private def box27686_15_gram821_run0 : Option (Grid 12) := box27686_15_gram821_run0Rows.map Grid.ofRows
private theorem box27686_15_gram821_run0_eq : (box27686_15_gram819_right.bind (run row27686Orientation.signs 32 0x52b6b562b28182715271218082a7b597b197819397839173807387a1b781957197318731b18491749783b18391838273817387a1b7938193b39891749783817387a1819391738741849098409174978384a0983084a7807387a1403187a3a07375a1a471a37143717031)) = box27686_15_gram821_run0 := by decide +kernel

private def box27686_15_gram821_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram821_run0.bind (run row27686Orientation.signs 21 0x52b6b562b28182715271218082a7b597b197819397839173807387a1b781957197318731b18491749783))).map Grid.toRows)
private def box27686_15_gram821_run32 : Option (Grid 12) := box27686_15_gram821_run32Rows.map Grid.ofRows
private theorem box27686_15_gram821_run32_eq : (box27686_15_gram821_run0.bind (run row27686Orientation.signs 21 0x52b6b562b28182715271218082a7b597b197819397839173807387a1b781957197318731b18491749783)) = box27686_15_gram821_run32 := by decide +kernel

private theorem box27686_15_gram821_run : box27686_15_gram819_right.bind (run row27686Orientation.signs 53 0x52b6b562b28182715271218082a7b597b197819397839173807387a1b781957197318731b18491749783b18391838273817387a1b7938193b39891749783817387a1819391738741849098409174978384a0983084a7807387a1403187a3a07375a1a471a37143717031) = box27686_15_gram821_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x52b6b562b28182715271218082a7b597b197819397839173807387a1b781957197318731b18491749783b18391838273817387a1b7938193b39891749783817387a1819391738741849098409174978384a0983084a7807387a1403187a3a07375a1a471a37143717031 box27686_15_gram821_run0_eq (box27686_15_gram821_run32_eq)

def box27686_15_gram821 : Tree 12 := .close 53 0x52b6b562b28182715271218082a7b597b197819397839173807387a1b781957197318731b18491749783b18391838273817387a1b7938193b39891749783817387a1819391738741849098409174978384a0983084a7807387a1403187a3a07375a1a471a37143717031
private theorem box27686_15_gram821_checked : box27686_15_gram821.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram819_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram821_run (by decide +kernel)

def box27686_15_gram819 : Tree 12 := .split 3 0xa051a9415073 1 7 (-56386349537031) box27686_15_gram820 box27686_15_gram821
private theorem box27686_15_gram819_checked : box27686_15_gram819.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram815_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram819_run box27686_15_gram819_left_eq box27686_15_gram819_right_eq box27686_15_gram820_checked box27686_15_gram821_checked

def box27686_15_gram815 : Tree 12 := .split 2 0x75a1a471 3 7 (99178382928233) box27686_15_gram816 box27686_15_gram819
private theorem box27686_15_gram815_checked : box27686_15_gram815.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram813_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram815_run box27686_15_gram815_left_eq box27686_15_gram815_right_eq box27686_15_gram816_checked box27686_15_gram819_checked

def box27686_15_gram813 : Tree 12 := .split 2 0x84717031 1 10 (91084123580941) box27686_15_gram814 box27686_15_gram815
theorem box27686_15_gram813_checked : box27686_15_gram813.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram812_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram813_run box27686_15_gram813_left_eq box27686_15_gram813_right_eq box27686_15_gram814_checked box27686_15_gram815_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
