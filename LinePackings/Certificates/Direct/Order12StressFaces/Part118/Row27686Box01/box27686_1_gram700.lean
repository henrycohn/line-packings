module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

/-! # Gram checks for row 27686 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_1_gram700_run : box27686_1_gram674_right.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram674_right :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram674_right

private def box27686_1_gram700_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram674_right 0 0 1 7 (-37896595626460) false).map Grid.toRows)
private def box27686_1_gram700_left : Option (Grid 12) := box27686_1_gram700_leftRows.map Grid.ofRows
private theorem box27686_1_gram700_left_eq : splitChild? row27686Orientation.signs box27686_1_gram674_right 0 0 1 7 (-37896595626460) false = box27686_1_gram700_left := by decide +kernel

private def box27686_1_gram700_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram674_right 0 0 1 7 (-37896595626460) true).map Grid.toRows)
private def box27686_1_gram700_right : Option (Grid 12) := box27686_1_gram700_rightRows.map Grid.ofRows
private theorem box27686_1_gram700_right_eq : splitChild? row27686Orientation.signs box27686_1_gram674_right 0 0 1 7 (-37896595626460) true = box27686_1_gram700_right := by decide +kernel

private def box27686_1_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram700_left.bind (run row27686Orientation.signs 2 0x95419173))).map Grid.toRows)
private def box27686_1_gram701_run0 : Option (Grid 12) := box27686_1_gram701_run0Rows.map Grid.ofRows
private theorem box27686_1_gram701_run0_eq : (box27686_1_gram700_left.bind (run row27686Orientation.signs 2 0x95419173)) = box27686_1_gram701_run0 := by decide +kernel

private theorem box27686_1_gram701_run : box27686_1_gram700_left.bind (run row27686Orientation.signs 2 0x95419173) = box27686_1_gram701_run0 :=
  box27686_1_gram701_run0_eq

private def box27686_1_gram701_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram701_run0 0 0 1 10 (132902723294452) false).map Grid.toRows)
private def box27686_1_gram701_left : Option (Grid 12) := box27686_1_gram701_leftRows.map Grid.ofRows
private theorem box27686_1_gram701_left_eq : splitChild? row27686Orientation.signs box27686_1_gram701_run0 0 0 1 10 (132902723294452) false = box27686_1_gram701_left := by decide +kernel

private def box27686_1_gram701_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram701_run0 0 0 1 10 (132902723294452) true).map Grid.toRows)
private def box27686_1_gram701_right : Option (Grid 12) := box27686_1_gram701_rightRows.map Grid.ofRows
private theorem box27686_1_gram701_right_eq : splitChild? row27686Orientation.signs box27686_1_gram701_run0 0 0 1 10 (132902723294452) true = box27686_1_gram701_right := by decide +kernel

private def box27686_1_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram701_left.bind (run row27686Orientation.signs 5 0x43a775a1a471a371a941))).map Grid.toRows)
private def box27686_1_gram702_run0 : Option (Grid 12) := box27686_1_gram702_run0Rows.map Grid.ofRows
private theorem box27686_1_gram702_run0_eq : (box27686_1_gram701_left.bind (run row27686Orientation.signs 5 0x43a775a1a471a371a941)) = box27686_1_gram702_run0 := by decide +kernel

private theorem box27686_1_gram702_run : box27686_1_gram701_left.bind (run row27686Orientation.signs 5 0x43a775a1a471a371a941) = box27686_1_gram702_run0 :=
  box27686_1_gram702_run0_eq

private def box27686_1_gram702_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram702_run0 0 0 3 7 (94865629216979) false).map Grid.toRows)
private def box27686_1_gram702_left : Option (Grid 12) := box27686_1_gram702_leftRows.map Grid.ofRows
private theorem box27686_1_gram702_left_eq : splitChild? row27686Orientation.signs box27686_1_gram702_run0 0 0 3 7 (94865629216979) false = box27686_1_gram702_left := by decide +kernel

private def box27686_1_gram702_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram702_run0 0 0 3 7 (94865629216979) true).map Grid.toRows)
private def box27686_1_gram702_right : Option (Grid 12) := box27686_1_gram702_rightRows.map Grid.ofRows
private theorem box27686_1_gram702_right_eq : splitChild? row27686Orientation.signs box27686_1_gram702_run0 0 0 3 7 (94865629216979) true = box27686_1_gram702_right := by decide +kernel

private def box27686_1_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram702_left.bind (run row27686Orientation.signs 2 0x40314371))).map Grid.toRows)
private def box27686_1_gram703_run0 : Option (Grid 12) := box27686_1_gram703_run0Rows.map Grid.ofRows
private theorem box27686_1_gram703_run0_eq : (box27686_1_gram702_left.bind (run row27686Orientation.signs 2 0x40314371)) = box27686_1_gram703_run0 := by decide +kernel

private theorem box27686_1_gram703_run : box27686_1_gram702_left.bind (run row27686Orientation.signs 2 0x40314371) = box27686_1_gram703_run0 :=
  box27686_1_gram703_run0_eq

private def box27686_1_gram703_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram703_run0 0 0 1 7 (-49772361584959) false).map Grid.toRows)
private def box27686_1_gram703_left : Option (Grid 12) := box27686_1_gram703_leftRows.map Grid.ofRows
private theorem box27686_1_gram703_left_eq : splitChild? row27686Orientation.signs box27686_1_gram703_run0 0 0 1 7 (-49772361584959) false = box27686_1_gram703_left := by decide +kernel

private def box27686_1_gram703_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram703_run0 0 0 1 7 (-49772361584959) true).map Grid.toRows)
private def box27686_1_gram703_right : Option (Grid 12) := box27686_1_gram703_rightRows.map Grid.ofRows
private theorem box27686_1_gram703_right_eq : splitChild? row27686Orientation.signs box27686_1_gram703_run0 0 0 1 7 (-49772361584959) true = box27686_1_gram703_right := by decide +kernel

private def box27686_1_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram703_left.bind (run row27686Orientation.signs 32 0x87a18741849081939173807387a190319180984084a79174819397838073984387a1874184a0849381939843403198a084a08490a940984084a787a380a38493a0739143a072a471a37143717031))).map Grid.toRows)
private def box27686_1_gram704_run0 : Option (Grid 12) := box27686_1_gram704_run0Rows.map Grid.ofRows
private theorem box27686_1_gram704_run0_eq : (box27686_1_gram703_left.bind (run row27686Orientation.signs 32 0x87a18741849081939173807387a190319180984084a79174819397838073984387a1874184a0849381939843403198a084a08490a940984084a787a380a38493a0739143a072a471a37143717031)) = box27686_1_gram704_run0 := by decide +kernel

private def box27686_1_gram704_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram704_run0.bind (run row27686Orientation.signs 7 0x87a18741849081939173807387a1))).map Grid.toRows)
private def box27686_1_gram704_run32 : Option (Grid 12) := box27686_1_gram704_run32Rows.map Grid.ofRows
private theorem box27686_1_gram704_run32_eq : (box27686_1_gram704_run0.bind (run row27686Orientation.signs 7 0x87a18741849081939173807387a1)) = box27686_1_gram704_run32 := by decide +kernel

private theorem box27686_1_gram704_run : box27686_1_gram703_left.bind (run row27686Orientation.signs 39 0x87a18741849081939173807387a190319180984084a79174819397838073984387a1874184a0849381939843403198a084a08490a940984084a787a380a38493a0739143a072a471a37143717031) = box27686_1_gram704_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x87a18741849081939173807387a190319180984084a79174819397838073984387a1874184a0849381939843403198a084a08490a940984084a787a380a38493a0739143a072a471a37143717031 box27686_1_gram704_run0_eq (box27686_1_gram704_run32_eq)

def box27686_1_gram704 : Tree 12 := .close 39 0x87a18741849081939173807387a190319180984084a79174819397838073984387a1874184a0849381939843403198a084a08490a940984084a787a380a38493a0739143a072a471a37143717031
private theorem box27686_1_gram704_checked : box27686_1_gram704.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram703_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram704_run (by decide +kernel)

private def box27686_1_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram703_right.bind (run row27686Orientation.signs 32 0xb265b253b562b59752b6b265b2a3ba81b78195719731b398b198b59791749783b57387a1b781957187419840b198b1848193b18391738471973190318490b39891749783807387a1984081939173847184a0b79491749783807387a1819398a08493a983a273527380739143403198a03270a94043a787a380a3a073a07275a1a471a37143717031))).map Grid.toRows)
private def box27686_1_gram705_run0 : Option (Grid 12) := box27686_1_gram705_run0Rows.map Grid.ofRows
private theorem box27686_1_gram705_run0_eq : (box27686_1_gram703_right.bind (run row27686Orientation.signs 32 0xb265b253b562b59752b6b265b2a3ba81b78195719731b398b198b59791749783b57387a1b781957187419840b198b1848193b18391738471973190318490b39891749783807387a1984081939173847184a0b79491749783807387a1819398a08493a983a273527380739143403198a03270a94043a787a380a3a073a07275a1a471a37143717031)) = box27686_1_gram705_run0 := by decide +kernel

private def box27686_1_gram705_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram705_run0.bind (run row27686Orientation.signs 32 0xb265b253b562b59752b6b265b2a3ba81b78195719731b398b198b59791749783b57387a1b781957187419840b198b1848193b18391738471973190318490b39891749783807387a1))).map Grid.toRows)
private def box27686_1_gram705_run32 : Option (Grid 12) := box27686_1_gram705_run32Rows.map Grid.ofRows
private theorem box27686_1_gram705_run32_eq : (box27686_1_gram705_run0.bind (run row27686Orientation.signs 32 0xb265b253b562b59752b6b265b2a3ba81b78195719731b398b198b59791749783b57387a1b781957187419840b198b1848193b18391738471973190318490b39891749783807387a1)) = box27686_1_gram705_run32 := by decide +kernel

private def box27686_1_gram705_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram705_run32.bind (run row27686Orientation.signs 4 0xb265b253b562b597))).map Grid.toRows)
private def box27686_1_gram705_run64 : Option (Grid 12) := box27686_1_gram705_run64Rows.map Grid.ofRows
private theorem box27686_1_gram705_run64_eq : (box27686_1_gram705_run32.bind (run row27686Orientation.signs 4 0xb265b253b562b597)) = box27686_1_gram705_run64 := by decide +kernel

private theorem box27686_1_gram705_run : box27686_1_gram703_right.bind (run row27686Orientation.signs 68 0xb265b253b562b59752b6b265b2a3ba81b78195719731b398b198b59791749783b57387a1b781957187419840b198b1848193b18391738471973190318490b39891749783807387a1984081939173847184a0b79491749783807387a1819398a08493a983a273527380739143403198a03270a94043a787a380a3a073a07275a1a471a37143717031) = box27686_1_gram705_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0xb265b253b562b59752b6b265b2a3ba81b78195719731b398b198b59791749783b57387a1b781957187419840b198b1848193b18391738471973190318490b39891749783807387a1984081939173847184a0b79491749783807387a1819398a08493a983a273527380739143403198a03270a94043a787a380a3a073a07275a1a471a37143717031 box27686_1_gram705_run0_eq (run_from_eq row27686Orientation.signs 32 4 0xb265b253b562b59752b6b265b2a3ba81b78195719731b398b198b59791749783b57387a1b781957187419840b198b1848193b18391738471973190318490b39891749783807387a1 box27686_1_gram705_run32_eq (box27686_1_gram705_run64_eq))

def box27686_1_gram705 : Tree 12 := .close 68 0xb265b253b562b59752b6b265b2a3ba81b78195719731b398b198b59791749783b57387a1b781957187419840b198b1848193b18391738471973190318490b39891749783807387a1984081939173847184a0b79491749783807387a1819398a08493a983a273527380739143403198a03270a94043a787a380a3a073a07275a1a471a37143717031
private theorem box27686_1_gram705_checked : box27686_1_gram705.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram703_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram705_run (by decide +kernel)

def box27686_1_gram703 : Tree 12 := .split 2 0x40314371 1 7 (-49772361584959) box27686_1_gram704 box27686_1_gram705
private theorem box27686_1_gram703_checked : box27686_1_gram703.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram702_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram703_run box27686_1_gram703_left_eq box27686_1_gram703_right_eq box27686_1_gram704_checked box27686_1_gram705_checked

private def box27686_1_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram702_right.bind (run row27686Orientation.signs 4 0xa051923050737031))).map Grid.toRows)
private def box27686_1_gram706_run0 : Option (Grid 12) := box27686_1_gram706_run0Rows.map Grid.ofRows
private theorem box27686_1_gram706_run0_eq : (box27686_1_gram702_right.bind (run row27686Orientation.signs 4 0xa051923050737031)) = box27686_1_gram706_run0 := by decide +kernel

private theorem box27686_1_gram706_run : box27686_1_gram702_right.bind (run row27686Orientation.signs 4 0xa051923050737031) = box27686_1_gram706_run0 :=
  box27686_1_gram706_run0_eq

private def box27686_1_gram706_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram706_run0 0 0 1 7 (-49772361584959) false).map Grid.toRows)
private def box27686_1_gram706_left : Option (Grid 12) := box27686_1_gram706_leftRows.map Grid.ofRows
private theorem box27686_1_gram706_left_eq : splitChild? row27686Orientation.signs box27686_1_gram706_run0 0 0 1 7 (-49772361584959) false = box27686_1_gram706_left := by decide +kernel

private def box27686_1_gram706_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram706_run0 0 0 1 7 (-49772361584959) true).map Grid.toRows)
private def box27686_1_gram706_right : Option (Grid 12) := box27686_1_gram706_rightRows.map Grid.ofRows
private theorem box27686_1_gram706_right_eq : splitChild? row27686Orientation.signs box27686_1_gram706_run0 0 0 1 7 (-49772361584959) true = box27686_1_gram706_right := by decide +kernel

private def box27686_1_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram706_left.bind (run row27686Orientation.signs 32 0x93a8a398a974978387a19731a980a480984084a79174819397839173807387a1874184a08490917481939783807387a1403198a084a0a940983087a380a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_1_gram707_run0 : Option (Grid 12) := box27686_1_gram707_run0Rows.map Grid.ofRows
private theorem box27686_1_gram707_run0_eq : (box27686_1_gram706_left.bind (run row27686Orientation.signs 32 0x93a8a398a974978387a19731a980a480984084a79174819397839173807387a1874184a08490917481939783807387a1403198a084a0a940983087a380a3a0739143a471a37143717031)) = box27686_1_gram707_run0 := by decide +kernel

private def box27686_1_gram707_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram707_run0.bind (run row27686Orientation.signs 5 0x93a8a398a974978387a1))).map Grid.toRows)
private def box27686_1_gram707_run32 : Option (Grid 12) := box27686_1_gram707_run32Rows.map Grid.ofRows
private theorem box27686_1_gram707_run32_eq : (box27686_1_gram707_run0.bind (run row27686Orientation.signs 5 0x93a8a398a974978387a1)) = box27686_1_gram707_run32 := by decide +kernel

private theorem box27686_1_gram707_run : box27686_1_gram706_left.bind (run row27686Orientation.signs 37 0x93a8a398a974978387a19731a980a480984084a79174819397839173807387a1874184a08490917481939783807387a1403198a084a0a940983087a380a3a0739143a471a37143717031) = box27686_1_gram707_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x93a8a398a974978387a19731a980a480984084a79174819397839173807387a1874184a08490917481939783807387a1403198a084a0a940983087a380a3a0739143a471a37143717031 box27686_1_gram707_run0_eq (box27686_1_gram707_run32_eq)

def box27686_1_gram707 : Tree 12 := .close 37 0x93a8a398a974978387a19731a980a480984084a79174819397839173807387a1874184a08490917481939783807387a1403198a084a0a940983087a380a3a0739143a471a37143717031
private theorem box27686_1_gram707_checked : box27686_1_gram707.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram706_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram707_run (by decide +kernel)

private def box27686_1_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram706_right.bind (run row27686Orientation.signs 32 0x2165618286b982a72174819382739143967287a1874184a092a042a08490a980984043a742a7819391437692967297319031403184a092a0a980a480984043a791749783807387a18490a480819384a091749783807387a1a271213084938193a27352739143403198a03270a94043a732a780a3a073a07275a1a471a371537143717031))).map Grid.toRows)
private def box27686_1_gram708_run0 : Option (Grid 12) := box27686_1_gram708_run0Rows.map Grid.ofRows
private theorem box27686_1_gram708_run0_eq : (box27686_1_gram706_right.bind (run row27686Orientation.signs 32 0x2165618286b982a72174819382739143967287a1874184a092a042a08490a980984043a742a7819391437692967297319031403184a092a0a980a480984043a791749783807387a18490a480819384a091749783807387a1a271213084938193a27352739143403198a03270a94043a732a780a3a073a07275a1a471a371537143717031)) = box27686_1_gram708_run0 := by decide +kernel

private def box27686_1_gram708_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram708_run0.bind (run row27686Orientation.signs 32 0x2165618286b982a72174819382739143967287a1874184a092a042a08490a980984043a742a7819391437692967297319031403184a092a0a980a480984043a791749783))).map Grid.toRows)
private def box27686_1_gram708_run32 : Option (Grid 12) := box27686_1_gram708_run32Rows.map Grid.ofRows
private theorem box27686_1_gram708_run32_eq : (box27686_1_gram708_run0.bind (run row27686Orientation.signs 32 0x2165618286b982a72174819382739143967287a1874184a092a042a08490a980984043a742a7819391437692967297319031403184a092a0a980a480984043a791749783)) = box27686_1_gram708_run32 := by decide +kernel

private def box27686_1_gram708_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram708_run32.bind (run row27686Orientation.signs 2 0x21656182))).map Grid.toRows)
private def box27686_1_gram708_run64 : Option (Grid 12) := box27686_1_gram708_run64Rows.map Grid.ofRows
private theorem box27686_1_gram708_run64_eq : (box27686_1_gram708_run32.bind (run row27686Orientation.signs 2 0x21656182)) = box27686_1_gram708_run64 := by decide +kernel

private theorem box27686_1_gram708_run : box27686_1_gram706_right.bind (run row27686Orientation.signs 66 0x2165618286b982a72174819382739143967287a1874184a092a042a08490a980984043a742a7819391437692967297319031403184a092a0a980a480984043a791749783807387a18490a480819384a091749783807387a1a271213084938193a27352739143403198a03270a94043a732a780a3a073a07275a1a471a371537143717031) = box27686_1_gram708_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x2165618286b982a72174819382739143967287a1874184a092a042a08490a980984043a742a7819391437692967297319031403184a092a0a980a480984043a791749783807387a18490a480819384a091749783807387a1a271213084938193a27352739143403198a03270a94043a732a780a3a073a07275a1a471a371537143717031 box27686_1_gram708_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x2165618286b982a72174819382739143967287a1874184a092a042a08490a980984043a742a7819391437692967297319031403184a092a0a980a480984043a791749783 box27686_1_gram708_run32_eq (box27686_1_gram708_run64_eq))

def box27686_1_gram708 : Tree 12 := .close 66 0x2165618286b982a72174819382739143967287a1874184a092a042a08490a980984043a742a7819391437692967297319031403184a092a0a980a480984043a791749783807387a18490a480819384a091749783807387a1a271213084938193a27352739143403198a03270a94043a732a780a3a073a07275a1a471a371537143717031
private theorem box27686_1_gram708_checked : box27686_1_gram708.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram706_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram708_run (by decide +kernel)

def box27686_1_gram706 : Tree 12 := .split 4 0xa051923050737031 1 7 (-49772361584959) box27686_1_gram707 box27686_1_gram708
private theorem box27686_1_gram706_checked : box27686_1_gram706.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram702_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram706_run box27686_1_gram706_left_eq box27686_1_gram706_right_eq box27686_1_gram707_checked box27686_1_gram708_checked

def box27686_1_gram702 : Tree 12 := .split 5 0x43a775a1a471a371a941 3 7 (94865629216979) box27686_1_gram703 box27686_1_gram706
private theorem box27686_1_gram702_checked : box27686_1_gram702.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram701_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram702_run box27686_1_gram702_left_eq box27686_1_gram702_right_eq box27686_1_gram703_checked box27686_1_gram706_checked

private def box27686_1_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram701_right.bind (run row27686Orientation.signs 6 0x43a742a761a5a273a471a371))).map Grid.toRows)
private def box27686_1_gram709_run0 : Option (Grid 12) := box27686_1_gram709_run0Rows.map Grid.ofRows
private theorem box27686_1_gram709_run0_eq : (box27686_1_gram701_right.bind (run row27686Orientation.signs 6 0x43a742a761a5a273a471a371)) = box27686_1_gram709_run0 := by decide +kernel

private theorem box27686_1_gram709_run : box27686_1_gram701_right.bind (run row27686Orientation.signs 6 0x43a742a761a5a273a471a371) = box27686_1_gram709_run0 :=
  box27686_1_gram709_run0_eq

private def box27686_1_gram709_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram709_run0 0 0 3 7 (94865629216979) false).map Grid.toRows)
private def box27686_1_gram709_left : Option (Grid 12) := box27686_1_gram709_leftRows.map Grid.ofRows
private theorem box27686_1_gram709_left_eq : splitChild? row27686Orientation.signs box27686_1_gram709_run0 0 0 3 7 (94865629216979) false = box27686_1_gram709_left := by decide +kernel

private def box27686_1_gram709_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram709_run0 0 0 3 7 (94865629216979) true).map Grid.toRows)
private def box27686_1_gram709_right : Option (Grid 12) := box27686_1_gram709_rightRows.map Grid.ofRows
private theorem box27686_1_gram709_right_eq : splitChild? row27686Orientation.signs box27686_1_gram709_run0 0 0 3 7 (94865629216979) true = box27686_1_gram709_right := by decide +kernel

private def box27686_1_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram709_left.bind (run row27686Orientation.signs 5 0x2130327032a7a3717031))).map Grid.toRows)
private def box27686_1_gram710_run0 : Option (Grid 12) := box27686_1_gram710_run0Rows.map Grid.ofRows
private theorem box27686_1_gram710_run0_eq : (box27686_1_gram709_left.bind (run row27686Orientation.signs 5 0x2130327032a7a3717031)) = box27686_1_gram710_run0 := by decide +kernel

private theorem box27686_1_gram710_run : box27686_1_gram709_left.bind (run row27686Orientation.signs 5 0x2130327032a7a3717031) = box27686_1_gram710_run0 :=
  box27686_1_gram710_run0_eq

private def box27686_1_gram710_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram710_run0 0 0 1 7 (-49772361584959) false).map Grid.toRows)
private def box27686_1_gram710_left : Option (Grid 12) := box27686_1_gram710_leftRows.map Grid.ofRows
private theorem box27686_1_gram710_left_eq : splitChild? row27686Orientation.signs box27686_1_gram710_run0 0 0 1 7 (-49772361584959) false = box27686_1_gram710_left := by decide +kernel

private def box27686_1_gram710_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram710_run0 0 0 1 7 (-49772361584959) true).map Grid.toRows)
private def box27686_1_gram710_right : Option (Grid 12) := box27686_1_gram710_rightRows.map Grid.ofRows
private theorem box27686_1_gram710_right_eq : splitChild? row27686Orientation.signs box27686_1_gram710_run0 0 0 1 7 (-49772361584959) true = box27686_1_gram710_right := by decide +kernel

private def box27686_1_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram710_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563759543967186719571762198a0a94043a761a5217487a38193a9838073914376a2a3724271a051543150314031a621984097402130632043a7217487a38493a273a37254715371427197314231403184a032709840213084a743a742a732a787a3a273a07380735073a07275a1a471a37143717031))).map Grid.toRows)
private def box27686_1_gram711_run0 : Option (Grid 12) := box27686_1_gram711_run0Rows.map Grid.ofRows
private theorem box27686_1_gram711_run0_eq : (box27686_1_gram710_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563759543967186719571762198a0a94043a761a5217487a38193a9838073914376a2a3724271a051543150314031a621984097402130632043a7217487a38493a273a37254715371427197314231403184a032709840213084a743a742a732a787a3a273a07380735073a07275a1a471a37143717031)) = box27686_1_gram711_run0 := by decide +kernel

private def box27686_1_gram711_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram711_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563759543967186719571762198a0a94043a761a5217487a38193a9838073914376a2a3724271a051543150314031a621984097402130))).map Grid.toRows)
private def box27686_1_gram711_run32 : Option (Grid 12) := box27686_1_gram711_run32Rows.map Grid.ofRows
private theorem box27686_1_gram711_run32_eq : (box27686_1_gram711_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563759543967186719571762198a0a94043a761a5217487a38193a9838073914376a2a3724271a051543150314031a621984097402130)) = box27686_1_gram711_run32 := by decide +kernel

private theorem box27686_1_gram711_run : box27686_1_gram710_left.bind (run row27686Orientation.signs 64 0x63b996b8b39898b6967563759543967186719571762198a0a94043a761a5217487a38193a9838073914376a2a3724271a051543150314031a621984097402130632043a7217487a38493a273a37254715371427197314231403184a032709840213084a743a742a732a787a3a273a07380735073a07275a1a471a37143717031) = box27686_1_gram711_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x63b996b8b39898b6967563759543967186719571762198a0a94043a761a5217487a38193a9838073914376a2a3724271a051543150314031a621984097402130632043a7217487a38493a273a37254715371427197314231403184a032709840213084a743a742a732a787a3a273a07380735073a07275a1a471a37143717031 box27686_1_gram711_run0_eq (box27686_1_gram711_run32_eq)

def box27686_1_gram711 : Tree 12 := .close 64 0x63b996b8b39898b6967563759543967186719571762198a0a94043a761a5217487a38193a9838073914376a2a3724271a051543150314031a621984097402130632043a7217487a38493a273a37254715371427197314231403184a032709840213084a743a742a732a787a3a273a07380735073a07275a1a471a37143717031
private theorem box27686_1_gram711_checked : box27686_1_gram711.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram710_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram711_run (by decide +kernel)

private def box27686_1_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram710_right.bind (run row27686Orientation.signs 12 0x312021a7a273a372a27132712130321032a721a7a273a371))).map Grid.toRows)
private def box27686_1_gram712_run0 : Option (Grid 12) := box27686_1_gram712_run0Rows.map Grid.ofRows
private theorem box27686_1_gram712_run0_eq : (box27686_1_gram710_right.bind (run row27686Orientation.signs 12 0x312021a7a273a372a27132712130321032a721a7a273a371)) = box27686_1_gram712_run0 := by decide +kernel

private theorem box27686_1_gram712_run : box27686_1_gram710_right.bind (run row27686Orientation.signs 12 0x312021a7a273a372a27132712130321032a721a7a273a371) = box27686_1_gram712_run0 :=
  box27686_1_gram712_run0_eq

def box27686_1_gram712 : Tree 12 := .close 12 0x312021a7a273a372a27132712130321032a721a7a273a371
private theorem box27686_1_gram712_checked : box27686_1_gram712.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram710_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram712_run (by decide +kernel)

def box27686_1_gram710 : Tree 12 := .split 5 0x2130327032a7a3717031 1 7 (-49772361584959) box27686_1_gram711 box27686_1_gram712
private theorem box27686_1_gram710_checked : box27686_1_gram710.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram709_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram710_run box27686_1_gram710_left_eq box27686_1_gram710_right_eq box27686_1_gram711_checked box27686_1_gram712_checked

private def box27686_1_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram709_right.bind (run row27686Orientation.signs 7 0x42312130327032a7a37143717031))).map Grid.toRows)
private def box27686_1_gram713_run0 : Option (Grid 12) := box27686_1_gram713_run0Rows.map Grid.ofRows
private theorem box27686_1_gram713_run0_eq : (box27686_1_gram709_right.bind (run row27686Orientation.signs 7 0x42312130327032a7a37143717031)) = box27686_1_gram713_run0 := by decide +kernel

private theorem box27686_1_gram713_run : box27686_1_gram709_right.bind (run row27686Orientation.signs 7 0x42312130327032a7a37143717031) = box27686_1_gram713_run0 :=
  box27686_1_gram713_run0_eq

private def box27686_1_gram713_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram713_run0 0 0 1 7 (-49772361584959) false).map Grid.toRows)
private def box27686_1_gram713_left : Option (Grid 12) := box27686_1_gram713_leftRows.map Grid.ofRows
private theorem box27686_1_gram713_left_eq : splitChild? row27686Orientation.signs box27686_1_gram713_run0 0 0 1 7 (-49772361584959) false = box27686_1_gram713_left := by decide +kernel

private def box27686_1_gram713_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram713_run0 0 0 1 7 (-49772361584959) true).map Grid.toRows)
private def box27686_1_gram713_right : Option (Grid 12) := box27686_1_gram713_rightRows.map Grid.ofRows
private theorem box27686_1_gram713_right_eq : splitChild? row27686Orientation.signs box27686_1_gram713_run0 0 0 1 7 (-49772361584959) true = box27686_1_gram713_right := by decide +kernel

private def box27686_1_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram713_left.bind (run row27686Orientation.signs 32 0x218661a5867587a382a381938573a2739143a672a37286217621a32198a082a0a9402130321061a521748571a2714271a0514031a6212130321042a732a7217487a38073507375a1a471a3714371a27142717031))).map Grid.toRows)
private def box27686_1_gram714_run0 : Option (Grid 12) := box27686_1_gram714_run0Rows.map Grid.ofRows
private theorem box27686_1_gram714_run0_eq : (box27686_1_gram713_left.bind (run row27686Orientation.signs 32 0x218661a5867587a382a381938573a2739143a672a37286217621a32198a082a0a9402130321061a521748571a2714271a0514031a6212130321042a732a7217487a38073507375a1a471a3714371a27142717031)) = box27686_1_gram714_run0 := by decide +kernel

private def box27686_1_gram714_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram714_run0.bind (run row27686Orientation.signs 10 0x218661a5867587a382a381938573a2739143a672))).map Grid.toRows)
private def box27686_1_gram714_run32 : Option (Grid 12) := box27686_1_gram714_run32Rows.map Grid.ofRows
private theorem box27686_1_gram714_run32_eq : (box27686_1_gram714_run0.bind (run row27686Orientation.signs 10 0x218661a5867587a382a381938573a2739143a672)) = box27686_1_gram714_run32 := by decide +kernel

private theorem box27686_1_gram714_run : box27686_1_gram713_left.bind (run row27686Orientation.signs 42 0x218661a5867587a382a381938573a2739143a672a37286217621a32198a082a0a9402130321061a521748571a2714271a0514031a6212130321042a732a7217487a38073507375a1a471a3714371a27142717031) = box27686_1_gram714_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x218661a5867587a382a381938573a2739143a672a37286217621a32198a082a0a9402130321061a521748571a2714271a0514031a6212130321042a732a7217487a38073507375a1a471a3714371a27142717031 box27686_1_gram714_run0_eq (box27686_1_gram714_run32_eq)

def box27686_1_gram714 : Tree 12 := .close 42 0x218661a5867587a382a381938573a2739143a672a37286217621a32198a082a0a9402130321061a521748571a2714271a0514031a6212130321042a732a7217487a38073507375a1a471a3714371a27142717031
private theorem box27686_1_gram714_checked : box27686_1_gram714.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram713_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram714_run (by decide +kernel)

private def box27686_1_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram713_right.bind (run row27686Orientation.signs 5 0x312032a721a7a371a271))).map Grid.toRows)
private def box27686_1_gram715_run0 : Option (Grid 12) := box27686_1_gram715_run0Rows.map Grid.ofRows
private theorem box27686_1_gram715_run0_eq : (box27686_1_gram713_right.bind (run row27686Orientation.signs 5 0x312032a721a7a371a271)) = box27686_1_gram715_run0 := by decide +kernel

private theorem box27686_1_gram715_run : box27686_1_gram713_right.bind (run row27686Orientation.signs 5 0x312032a721a7a371a271) = box27686_1_gram715_run0 :=
  box27686_1_gram715_run0_eq

def box27686_1_gram715 : Tree 12 := .close 5 0x312032a721a7a371a271
private theorem box27686_1_gram715_checked : box27686_1_gram715.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram713_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram715_run (by decide +kernel)

def box27686_1_gram713 : Tree 12 := .split 7 0x42312130327032a7a37143717031 1 7 (-49772361584959) box27686_1_gram714 box27686_1_gram715
private theorem box27686_1_gram713_checked : box27686_1_gram713.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram709_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram713_run box27686_1_gram713_left_eq box27686_1_gram713_right_eq box27686_1_gram714_checked box27686_1_gram715_checked

def box27686_1_gram709 : Tree 12 := .split 6 0x43a742a761a5a273a471a371 3 7 (94865629216979) box27686_1_gram710 box27686_1_gram713
private theorem box27686_1_gram709_checked : box27686_1_gram709.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram701_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram709_run box27686_1_gram709_left_eq box27686_1_gram709_right_eq box27686_1_gram710_checked box27686_1_gram713_checked

def box27686_1_gram701 : Tree 12 := .split 2 0x95419173 1 10 (132902723294452) box27686_1_gram702 box27686_1_gram709
private theorem box27686_1_gram701_checked : box27686_1_gram701.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram700_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram701_run box27686_1_gram701_left_eq box27686_1_gram701_right_eq box27686_1_gram702_checked box27686_1_gram709_checked

private def box27686_1_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram700_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_1_gram716_run0 : Option (Grid 12) := box27686_1_gram716_run0Rows.map Grid.ofRows
private theorem box27686_1_gram716_run0_eq : (box27686_1_gram700_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_1_gram716_run0 := by decide +kernel

private theorem box27686_1_gram716_run : box27686_1_gram700_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_1_gram716_run0 :=
  box27686_1_gram716_run0_eq

private def box27686_1_gram716_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram716_run0 0 0 1 10 (132902723294452) false).map Grid.toRows)
private def box27686_1_gram716_left : Option (Grid 12) := box27686_1_gram716_leftRows.map Grid.ofRows
private theorem box27686_1_gram716_left_eq : splitChild? row27686Orientation.signs box27686_1_gram716_run0 0 0 1 10 (132902723294452) false = box27686_1_gram716_left := by decide +kernel

private def box27686_1_gram716_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram716_run0 0 0 1 10 (132902723294452) true).map Grid.toRows)
private def box27686_1_gram716_right : Option (Grid 12) := box27686_1_gram716_rightRows.map Grid.ofRows
private theorem box27686_1_gram716_right_eq : splitChild? row27686Orientation.signs box27686_1_gram716_run0 0 0 1 10 (132902723294452) true = box27686_1_gram716_right := by decide +kernel

private def box27686_1_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram716_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_1_gram717_run0 : Option (Grid 12) := box27686_1_gram717_run0Rows.map Grid.ofRows
private theorem box27686_1_gram717_run0_eq : (box27686_1_gram716_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_1_gram717_run0 := by decide +kernel

private theorem box27686_1_gram717_run : box27686_1_gram716_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_1_gram717_run0 :=
  box27686_1_gram717_run0_eq

private def box27686_1_gram717_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram717_run0 0 0 3 7 (94865629216979) false).map Grid.toRows)
private def box27686_1_gram717_left : Option (Grid 12) := box27686_1_gram717_leftRows.map Grid.ofRows
private theorem box27686_1_gram717_left_eq : splitChild? row27686Orientation.signs box27686_1_gram717_run0 0 0 3 7 (94865629216979) false = box27686_1_gram717_left := by decide +kernel

private def box27686_1_gram717_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram717_run0 0 0 3 7 (94865629216979) true).map Grid.toRows)
private def box27686_1_gram717_right : Option (Grid 12) := box27686_1_gram717_rightRows.map Grid.ofRows
private theorem box27686_1_gram717_right_eq : splitChild? row27686Orientation.signs box27686_1_gram717_run0 0 0 3 7 (94865629216979) true = box27686_1_gram717_right := by decide +kernel

private def box27686_1_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram717_left.bind (run row27686Orientation.signs 9 0x403132709230213043a787a3a273a3717031))).map Grid.toRows)
private def box27686_1_gram718_run0 : Option (Grid 12) := box27686_1_gram718_run0Rows.map Grid.ofRows
private theorem box27686_1_gram718_run0_eq : (box27686_1_gram717_left.bind (run row27686Orientation.signs 9 0x403132709230213043a787a3a273a3717031)) = box27686_1_gram718_run0 := by decide +kernel

private theorem box27686_1_gram718_run : box27686_1_gram717_left.bind (run row27686Orientation.signs 9 0x403132709230213043a787a3a273a3717031) = box27686_1_gram718_run0 :=
  box27686_1_gram718_run0_eq

private def box27686_1_gram718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram718_run0 0 0 1 7 (-26020829667961) false).map Grid.toRows)
private def box27686_1_gram718_left : Option (Grid 12) := box27686_1_gram718_leftRows.map Grid.ofRows
private theorem box27686_1_gram718_left_eq : splitChild? row27686Orientation.signs box27686_1_gram718_run0 0 0 1 7 (-26020829667961) false = box27686_1_gram718_left := by decide +kernel

private def box27686_1_gram718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram718_run0 0 0 1 7 (-26020829667961) true).map Grid.toRows)
private def box27686_1_gram718_right : Option (Grid 12) := box27686_1_gram718_rightRows.map Grid.ofRows
private theorem box27686_1_gram718_right_eq : splitChild? row27686Orientation.signs box27686_1_gram718_run0 0 0 1 7 (-26020829667961) true = box27686_1_gram718_right := by decide +kernel

private def box27686_1_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram718_left.bind (run row27686Orientation.signs 28 0x81939541984021738073a07254715371403184a084903270984087a38473a273a07380739143a072607287a175a1a4718471a37143717031))).map Grid.toRows)
private def box27686_1_gram719_run0 : Option (Grid 12) := box27686_1_gram719_run0Rows.map Grid.ofRows
private theorem box27686_1_gram719_run0_eq : (box27686_1_gram718_left.bind (run row27686Orientation.signs 28 0x81939541984021738073a07254715371403184a084903270984087a38473a273a07380739143a072607287a175a1a4718471a37143717031)) = box27686_1_gram719_run0 := by decide +kernel

private theorem box27686_1_gram719_run : box27686_1_gram718_left.bind (run row27686Orientation.signs 28 0x81939541984021738073a07254715371403184a084903270984087a38473a273a07380739143a072607287a175a1a4718471a37143717031) = box27686_1_gram719_run0 :=
  box27686_1_gram719_run0_eq

private def box27686_1_gram719_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram719_run0 0 0 1 10 (121026957335953) false).map Grid.toRows)
private def box27686_1_gram719_left : Option (Grid 12) := box27686_1_gram719_leftRows.map Grid.ofRows
private theorem box27686_1_gram719_left_eq : splitChild? row27686Orientation.signs box27686_1_gram719_run0 0 0 1 10 (121026957335953) false = box27686_1_gram719_left := by decide +kernel

private def box27686_1_gram719_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram719_run0 0 0 1 10 (121026957335953) true).map Grid.toRows)
private def box27686_1_gram719_right : Option (Grid 12) := box27686_1_gram719_rightRows.map Grid.ofRows
private theorem box27686_1_gram719_right_eq : splitChild? row27686Orientation.signs box27686_1_gram719_run0 0 0 1 10 (121026957335953) true = box27686_1_gram719_right := by decide +kernel

private def box27686_1_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram719_left.bind (run row27686Orientation.signs 32 0x608464939683807396726472637260727681867184716471762142a032a086b963b996b8b39821a786a561a5a273a65376929672635287a18571a0517051503192a032a0a9409840632084938193a27352732173a073807397539143a07260728471537170519541403184a032a043a79174a9839783a273a07380735073765387a175a154a1a471a3716320))).map Grid.toRows)
private def box27686_1_gram720_run0 : Option (Grid 12) := box27686_1_gram720_run0Rows.map Grid.ofRows
private theorem box27686_1_gram720_run0_eq : (box27686_1_gram719_left.bind (run row27686Orientation.signs 32 0x608464939683807396726472637260727681867184716471762142a032a086b963b996b8b39821a786a561a5a273a65376929672635287a18571a0517051503192a032a0a9409840632084938193a27352732173a073807397539143a07260728471537170519541403184a032a043a79174a9839783a273a07380735073765387a175a154a1a471a3716320)) = box27686_1_gram720_run0 := by decide +kernel

private def box27686_1_gram720_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram720_run0.bind (run row27686Orientation.signs 32 0x608464939683807396726472637260727681867184716471762142a032a086b963b996b8b39821a786a561a5a273a65376929672635287a18571a0517051503192a032a0a940984063208493))).map Grid.toRows)
private def box27686_1_gram720_run32 : Option (Grid 12) := box27686_1_gram720_run32Rows.map Grid.ofRows
private theorem box27686_1_gram720_run32_eq : (box27686_1_gram720_run0.bind (run row27686Orientation.signs 32 0x608464939683807396726472637260727681867184716471762142a032a086b963b996b8b39821a786a561a5a273a65376929672635287a18571a0517051503192a032a0a940984063208493)) = box27686_1_gram720_run32 := by decide +kernel

private def box27686_1_gram720_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram720_run32.bind (run row27686Orientation.signs 6 0x608464939683807396726472))).map Grid.toRows)
private def box27686_1_gram720_run64 : Option (Grid 12) := box27686_1_gram720_run64Rows.map Grid.ofRows
private theorem box27686_1_gram720_run64_eq : (box27686_1_gram720_run32.bind (run row27686Orientation.signs 6 0x608464939683807396726472)) = box27686_1_gram720_run64 := by decide +kernel

private theorem box27686_1_gram720_run : box27686_1_gram719_left.bind (run row27686Orientation.signs 70 0x608464939683807396726472637260727681867184716471762142a032a086b963b996b8b39821a786a561a5a273a65376929672635287a18571a0517051503192a032a0a9409840632084938193a27352732173a073807397539143a07260728471537170519541403184a032a043a79174a9839783a273a07380735073765387a175a154a1a471a3716320) = box27686_1_gram720_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x608464939683807396726472637260727681867184716471762142a032a086b963b996b8b39821a786a561a5a273a65376929672635287a18571a0517051503192a032a0a9409840632084938193a27352732173a073807397539143a07260728471537170519541403184a032a043a79174a9839783a273a07380735073765387a175a154a1a471a3716320 box27686_1_gram720_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x608464939683807396726472637260727681867184716471762142a032a086b963b996b8b39821a786a561a5a273a65376929672635287a18571a0517051503192a032a0a940984063208493 box27686_1_gram720_run32_eq (box27686_1_gram720_run64_eq))

def box27686_1_gram720 : Tree 12 := .close 70 0x608464939683807396726472637260727681867184716471762142a032a086b963b996b8b39821a786a561a5a273a65376929672635287a18571a0517051503192a032a0a9409840632084938193a27352732173a073807397539143a07260728471537170519541403184a032a043a79174a9839783a273a07380735073765387a175a154a1a471a3716320
private theorem box27686_1_gram720_checked : box27686_1_gram720.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram719_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram720_run (by decide +kernel)

private def box27686_1_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram719_right.bind (run row27686Orientation.signs 32 0xa382a372a27182612130321086b996b821a761a598a3a9839672a372a271a621862192a082a032a0a94098402130321082a732a721a761a5a9839783a273a0738073975387a1a471a371))).map Grid.toRows)
private def box27686_1_gram721_run0 : Option (Grid 12) := box27686_1_gram721_run0Rows.map Grid.ofRows
private theorem box27686_1_gram721_run0_eq : (box27686_1_gram719_right.bind (run row27686Orientation.signs 32 0xa382a372a27182612130321086b996b821a761a598a3a9839672a372a271a621862192a082a032a0a94098402130321082a732a721a761a5a9839783a273a0738073975387a1a471a371)) = box27686_1_gram721_run0 := by decide +kernel

private def box27686_1_gram721_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram721_run0.bind (run row27686Orientation.signs 5 0xa382a372a27182612130))).map Grid.toRows)
private def box27686_1_gram721_run32 : Option (Grid 12) := box27686_1_gram721_run32Rows.map Grid.ofRows
private theorem box27686_1_gram721_run32_eq : (box27686_1_gram721_run0.bind (run row27686Orientation.signs 5 0xa382a372a27182612130)) = box27686_1_gram721_run32 := by decide +kernel

private theorem box27686_1_gram721_run : box27686_1_gram719_right.bind (run row27686Orientation.signs 37 0xa382a372a27182612130321086b996b821a761a598a3a9839672a372a271a621862192a082a032a0a94098402130321082a732a721a761a5a9839783a273a0738073975387a1a471a371) = box27686_1_gram721_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xa382a372a27182612130321086b996b821a761a598a3a9839672a372a271a621862192a082a032a0a94098402130321082a732a721a761a5a9839783a273a0738073975387a1a471a371 box27686_1_gram721_run0_eq (box27686_1_gram721_run32_eq)

def box27686_1_gram721 : Tree 12 := .close 37 0xa382a372a27182612130321086b996b821a761a598a3a9839672a372a271a621862192a082a032a0a94098402130321082a732a721a761a5a9839783a273a0738073975387a1a471a371
private theorem box27686_1_gram721_checked : box27686_1_gram721.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram719_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram721_run (by decide +kernel)

def box27686_1_gram719 : Tree 12 := .split 28 0x81939541984021738073a07254715371403184a084903270984087a38473a273a07380739143a072607287a175a1a4718471a37143717031 1 10 (121026957335953) box27686_1_gram720 box27686_1_gram721
private theorem box27686_1_gram719_checked : box27686_1_gram719.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram718_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram719_run box27686_1_gram719_left_eq box27686_1_gram719_right_eq box27686_1_gram720_checked box27686_1_gram721_checked

private def box27686_1_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram718_right.bind (run row27686Orientation.signs 32 0x98b6967598a395a375a3a9839783a382a37296718671826186217621a94098402130321021a7617587a38493a273827381732173a0738073a37287a1762198a084a0a9402130321021a761a587a3a2738173a0738073a6537653a372a072635221306320321021a787a3a27352739753a37260722130321021a7a27353719541403132a02130321084a743a7a974a2732173a0739143a07287a175a15471a3714371765197417031))).map Grid.toRows)
private def box27686_1_gram722_run0 : Option (Grid 12) := box27686_1_gram722_run0Rows.map Grid.ofRows
private theorem box27686_1_gram722_run0_eq : (box27686_1_gram718_right.bind (run row27686Orientation.signs 32 0x98b6967598a395a375a3a9839783a382a37296718671826186217621a94098402130321021a7617587a38493a273827381732173a0738073a37287a1762198a084a0a9402130321021a761a587a3a2738173a0738073a6537653a372a072635221306320321021a787a3a27352739753a37260722130321021a7a27353719541403132a02130321084a743a7a974a2732173a0739143a07287a175a15471a3714371765197417031)) = box27686_1_gram722_run0 := by decide +kernel

private def box27686_1_gram722_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram722_run0.bind (run row27686Orientation.signs 32 0x98b6967598a395a375a3a9839783a382a37296718671826186217621a94098402130321021a7617587a38493a273827381732173a0738073a37287a1762198a084a0a9402130321021a761a587a3a2738173a0738073a6537653a372a072635221306320321021a7))).map Grid.toRows)
private def box27686_1_gram722_run32 : Option (Grid 12) := box27686_1_gram722_run32Rows.map Grid.ofRows
private theorem box27686_1_gram722_run32_eq : (box27686_1_gram722_run0.bind (run row27686Orientation.signs 32 0x98b6967598a395a375a3a9839783a382a37296718671826186217621a94098402130321021a7617587a38493a273827381732173a0738073a37287a1762198a084a0a9402130321021a761a587a3a2738173a0738073a6537653a372a072635221306320321021a7)) = box27686_1_gram722_run32 := by decide +kernel

private def box27686_1_gram722_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram722_run32.bind (run row27686Orientation.signs 20 0x98b6967598a395a375a3a9839783a382a37296718671826186217621a94098402130321021a76175))).map Grid.toRows)
private def box27686_1_gram722_run64 : Option (Grid 12) := box27686_1_gram722_run64Rows.map Grid.ofRows
private theorem box27686_1_gram722_run64_eq : (box27686_1_gram722_run32.bind (run row27686Orientation.signs 20 0x98b6967598a395a375a3a9839783a382a37296718671826186217621a94098402130321021a76175)) = box27686_1_gram722_run64 := by decide +kernel

private theorem box27686_1_gram722_run : box27686_1_gram718_right.bind (run row27686Orientation.signs 84 0x98b6967598a395a375a3a9839783a382a37296718671826186217621a94098402130321021a7617587a38493a273827381732173a0738073a37287a1762198a084a0a9402130321021a761a587a3a2738173a0738073a6537653a372a072635221306320321021a787a3a27352739753a37260722130321021a7a27353719541403132a02130321084a743a7a974a2732173a0739143a07287a175a15471a3714371765197417031) = box27686_1_gram722_run64 :=
  run_from_eq row27686Orientation.signs 32 52 0x98b6967598a395a375a3a9839783a382a37296718671826186217621a94098402130321021a7617587a38493a273827381732173a0738073a37287a1762198a084a0a9402130321021a761a587a3a2738173a0738073a6537653a372a072635221306320321021a787a3a27352739753a37260722130321021a7a27353719541403132a02130321084a743a7a974a2732173a0739143a07287a175a15471a3714371765197417031 box27686_1_gram722_run0_eq (run_from_eq row27686Orientation.signs 32 20 0x98b6967598a395a375a3a9839783a382a37296718671826186217621a94098402130321021a7617587a38493a273827381732173a0738073a37287a1762198a084a0a9402130321021a761a587a3a2738173a0738073a6537653a372a072635221306320321021a7 box27686_1_gram722_run32_eq (box27686_1_gram722_run64_eq))

def box27686_1_gram722 : Tree 12 := .close 84 0x98b6967598a395a375a3a9839783a382a37296718671826186217621a94098402130321021a7617587a38493a273827381732173a0738073a37287a1762198a084a0a9402130321021a761a587a3a2738173a0738073a6537653a372a072635221306320321021a787a3a27352739753a37260722130321021a7a27353719541403132a02130321084a743a7a974a2732173a0739143a07287a175a15471a3714371765197417031
private theorem box27686_1_gram722_checked : box27686_1_gram722.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram718_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram722_run (by decide +kernel)

def box27686_1_gram718 : Tree 12 := .split 9 0x403132709230213043a787a3a273a3717031 1 7 (-26020829667961) box27686_1_gram719 box27686_1_gram722
private theorem box27686_1_gram718_checked : box27686_1_gram718.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram717_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram718_run box27686_1_gram718_left_eq box27686_1_gram718_right_eq box27686_1_gram719_checked box27686_1_gram722_checked

private def box27686_1_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram717_right.bind (run row27686Orientation.signs 9 0x213021a7a273327043a732a787a3a3717031))).map Grid.toRows)
private def box27686_1_gram723_run0 : Option (Grid 12) := box27686_1_gram723_run0Rows.map Grid.ofRows
private theorem box27686_1_gram723_run0_eq : (box27686_1_gram717_right.bind (run row27686Orientation.signs 9 0x213021a7a273327043a732a787a3a3717031)) = box27686_1_gram723_run0 := by decide +kernel

private theorem box27686_1_gram723_run : box27686_1_gram717_right.bind (run row27686Orientation.signs 9 0x213021a7a273327043a732a787a3a3717031) = box27686_1_gram723_run0 :=
  box27686_1_gram723_run0_eq

private def box27686_1_gram723_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram723_run0 0 0 1 7 (-26020829667961) false).map Grid.toRows)
private def box27686_1_gram723_left : Option (Grid 12) := box27686_1_gram723_leftRows.map Grid.ofRows
private theorem box27686_1_gram723_left_eq : splitChild? row27686Orientation.signs box27686_1_gram723_run0 0 0 1 7 (-26020829667961) false = box27686_1_gram723_left := by decide +kernel

private def box27686_1_gram723_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram723_run0 0 0 1 7 (-26020829667961) true).map Grid.toRows)
private def box27686_1_gram723_right : Option (Grid 12) := box27686_1_gram723_rightRows.map Grid.ofRows
private theorem box27686_1_gram723_right_eq : splitChild? row27686Orientation.signs box27686_1_gram723_run0 0 0 1 7 (-26020829667961) true = box27686_1_gram723_right := by decide +kernel

private def box27686_1_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram723_left.bind (run row27686Orientation.signs 32 0x8176617587a381939143a372a2717621a32198402130321021a761a5a271a62184a021306120321021a7a0738073a2712130321021a7a2714031213084a732a721a7a072607287a175a1a3714371a2717031))).map Grid.toRows)
private def box27686_1_gram724_run0 : Option (Grid 12) := box27686_1_gram724_run0Rows.map Grid.ofRows
private theorem box27686_1_gram724_run0_eq : (box27686_1_gram723_left.bind (run row27686Orientation.signs 32 0x8176617587a381939143a372a2717621a32198402130321021a761a5a271a62184a021306120321021a7a0738073a2712130321021a7a2714031213084a732a721a7a072607287a175a1a3714371a2717031)) = box27686_1_gram724_run0 := by decide +kernel

private def box27686_1_gram724_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram724_run0.bind (run row27686Orientation.signs 9 0x8176617587a381939143a372a2717621a321))).map Grid.toRows)
private def box27686_1_gram724_run32 : Option (Grid 12) := box27686_1_gram724_run32Rows.map Grid.ofRows
private theorem box27686_1_gram724_run32_eq : (box27686_1_gram724_run0.bind (run row27686Orientation.signs 9 0x8176617587a381939143a372a2717621a321)) = box27686_1_gram724_run32 := by decide +kernel

private theorem box27686_1_gram724_run : box27686_1_gram723_left.bind (run row27686Orientation.signs 41 0x8176617587a381939143a372a2717621a32198402130321021a761a5a271a62184a021306120321021a7a0738073a2712130321021a7a2714031213084a732a721a7a072607287a175a1a3714371a2717031) = box27686_1_gram724_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x8176617587a381939143a372a2717621a32198402130321021a761a5a271a62184a021306120321021a7a0738073a2712130321021a7a2714031213084a732a721a7a072607287a175a1a3714371a2717031 box27686_1_gram724_run0_eq (box27686_1_gram724_run32_eq)

def box27686_1_gram724 : Tree 12 := .close 41 0x8176617587a381939143a372a2717621a32198402130321021a761a5a271a62184a021306120321021a7a0738073a2712130321021a7a2714031213084a732a721a7a072607287a175a1a3714371a2717031
private theorem box27686_1_gram724_checked : box27686_1_gram724.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram723_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram724_run (by decide +kernel)

private def box27686_1_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram723_right.bind (run row27686Orientation.signs 12 0x321021a7a273a372a27132712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_1_gram725_run0 : Option (Grid 12) := box27686_1_gram725_run0Rows.map Grid.ofRows
private theorem box27686_1_gram725_run0_eq : (box27686_1_gram723_right.bind (run row27686Orientation.signs 12 0x321021a7a273a372a27132712130321032a721a7a371a271)) = box27686_1_gram725_run0 := by decide +kernel

private theorem box27686_1_gram725_run : box27686_1_gram723_right.bind (run row27686Orientation.signs 12 0x321021a7a273a372a27132712130321032a721a7a371a271) = box27686_1_gram725_run0 :=
  box27686_1_gram725_run0_eq

def box27686_1_gram725 : Tree 12 := .close 12 0x321021a7a273a372a27132712130321032a721a7a371a271
private theorem box27686_1_gram725_checked : box27686_1_gram725.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram723_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram725_run (by decide +kernel)

def box27686_1_gram723 : Tree 12 := .split 9 0x213021a7a273327043a732a787a3a3717031 1 7 (-26020829667961) box27686_1_gram724 box27686_1_gram725
private theorem box27686_1_gram723_checked : box27686_1_gram723.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram717_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram723_run box27686_1_gram723_left_eq box27686_1_gram723_right_eq box27686_1_gram724_checked box27686_1_gram725_checked

def box27686_1_gram717 : Tree 12 := .split 1 0xa471 3 7 (94865629216979) box27686_1_gram718 box27686_1_gram723
private theorem box27686_1_gram717_checked : box27686_1_gram717.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram716_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram717_run box27686_1_gram717_left_eq box27686_1_gram717_right_eq box27686_1_gram718_checked box27686_1_gram723_checked

private def box27686_1_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram716_right.bind (run row27686Orientation.signs 30 0x10a3a07370a2a372a072a321a02170212130321032a721a7a273a372a3212130321021a7a273a372a2712130321021a7a271213032a721a7a273a371))).map Grid.toRows)
private def box27686_1_gram726_run0 : Option (Grid 12) := box27686_1_gram726_run0Rows.map Grid.ofRows
private theorem box27686_1_gram726_run0_eq : (box27686_1_gram716_right.bind (run row27686Orientation.signs 30 0x10a3a07370a2a372a072a321a02170212130321032a721a7a273a372a3212130321021a7a273a372a2712130321021a7a271213032a721a7a273a371)) = box27686_1_gram726_run0 := by decide +kernel

private theorem box27686_1_gram726_run : box27686_1_gram716_right.bind (run row27686Orientation.signs 30 0x10a3a07370a2a372a072a321a02170212130321032a721a7a273a372a3212130321021a7a273a372a2712130321021a7a271213032a721a7a273a371) = box27686_1_gram726_run0 :=
  box27686_1_gram726_run0_eq

def box27686_1_gram726 : Tree 12 := .close 30 0x10a3a07370a2a372a072a321a02170212130321032a721a7a273a372a3212130321021a7a273a372a2712130321021a7a271213032a721a7a273a371
private theorem box27686_1_gram726_checked : box27686_1_gram726.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram716_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram726_run (by decide +kernel)

def box27686_1_gram716 : Tree 12 := .split 2 0x32707031 1 10 (132902723294452) box27686_1_gram717 box27686_1_gram726
private theorem box27686_1_gram716_checked : box27686_1_gram716.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram700_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram716_run box27686_1_gram716_left_eq box27686_1_gram716_right_eq box27686_1_gram717_checked box27686_1_gram726_checked

def box27686_1_gram700 : Tree 12 := .split 0 0x0 1 7 (-37896595626460) box27686_1_gram701 box27686_1_gram716
theorem box27686_1_gram700_checked : box27686_1_gram700.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram674_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram700_run box27686_1_gram700_left_eq box27686_1_gram700_right_eq box27686_1_gram701_checked box27686_1_gram716_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
