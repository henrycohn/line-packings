module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

/-! # Gram checks for row 17503 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_7_gram491_run : box17503_7_gram490_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram490_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram490_left

private def box17503_7_gram491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram490_left 0 0 8 10 (-121628468289458) false).map Grid.toRows)
private def box17503_7_gram491_left : Option (Grid 11) := box17503_7_gram491_leftRows.map Grid.ofRows
private theorem box17503_7_gram491_left_eq : splitChild? row17503Orientation.signs box17503_7_gram490_left 0 0 8 10 (-121628468289458) false = box17503_7_gram491_left := by decide +kernel

private def box17503_7_gram491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram490_left 0 0 8 10 (-121628468289458) true).map Grid.toRows)
private def box17503_7_gram491_right : Option (Grid 11) := box17503_7_gram491_rightRows.map Grid.ofRows
private theorem box17503_7_gram491_right_eq : splitChild? row17503Orientation.signs box17503_7_gram490_left 0 0 8 10 (-121628468289458) true = box17503_7_gram491_right := by decide +kernel

private def box17503_7_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram491_left.bind (run row17503Orientation.signs 6 0x408182a5a28591a484a1a981))).map Grid.toRows)
private def box17503_7_gram492_run0 : Option (Grid 11) := box17503_7_gram492_run0Rows.map Grid.ofRows
private theorem box17503_7_gram492_run0_eq : (box17503_7_gram491_left.bind (run row17503Orientation.signs 6 0x408182a5a28591a484a1a981)) = box17503_7_gram492_run0 := by decide +kernel

private theorem box17503_7_gram492_run : box17503_7_gram491_left.bind (run row17503Orientation.signs 6 0x408182a5a28591a484a1a981) = box17503_7_gram492_run0 :=
  box17503_7_gram492_run0_eq

private def box17503_7_gram492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram492_run0 0 0 1 8 (74859461473427) false).map Grid.toRows)
private def box17503_7_gram492_left : Option (Grid 11) := box17503_7_gram492_leftRows.map Grid.ofRows
private theorem box17503_7_gram492_left_eq : splitChild? row17503Orientation.signs box17503_7_gram492_run0 0 0 1 8 (74859461473427) false = box17503_7_gram492_left := by decide +kernel

private def box17503_7_gram492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram492_run0 0 0 1 8 (74859461473427) true).map Grid.toRows)
private def box17503_7_gram492_right : Option (Grid 11) := box17503_7_gram492_rightRows.map Grid.ofRows
private theorem box17503_7_gram492_right_eq : splitChild? row17503Orientation.signs box17503_7_gram492_run0 0 0 1 8 (74859461473427) true = box17503_7_gram492_right := by decide +kernel

private def box17503_7_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram492_left.bind (run row17503Orientation.signs 8 0x428092a491a44281a98042a19081421091a451834081a980218053a884a1a38190418031))).map Grid.toRows)
private def box17503_7_gram493_run0 : Option (Grid 11) := box17503_7_gram493_run0Rows.map Grid.ofRows
private theorem box17503_7_gram493_run0_eq : (box17503_7_gram492_left.bind (run row17503Orientation.signs 8 0x428092a491a44281a98042a19081421091a451834081a980218053a884a1a38190418031)) = box17503_7_gram493_run0 := by decide +kernel

private def box17503_7_gram493_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram493_run0.bind (run row17503Orientation.signs 8 0x428092a491a44281a98042a19081421091a45183))).map Grid.toRows)
private def box17503_7_gram493_run8 : Option (Grid 11) := box17503_7_gram493_run8Rows.map Grid.ofRows
private theorem box17503_7_gram493_run8_eq : (box17503_7_gram493_run0.bind (run row17503Orientation.signs 8 0x428092a491a44281a98042a19081421091a45183)) = box17503_7_gram493_run8 := by decide +kernel

private def box17503_7_gram493_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram493_run8.bind (run row17503Orientation.signs 2 0x428092a4))).map Grid.toRows)
private def box17503_7_gram493_run16 : Option (Grid 11) := box17503_7_gram493_run16Rows.map Grid.ofRows
private theorem box17503_7_gram493_run16_eq : (box17503_7_gram493_run8.bind (run row17503Orientation.signs 2 0x428092a4)) = box17503_7_gram493_run16 := by decide +kernel

private theorem box17503_7_gram493_run : box17503_7_gram492_left.bind (run row17503Orientation.signs 18 0x428092a491a44281a98042a19081421091a451834081a980218053a884a1a38190418031) = box17503_7_gram493_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x428092a491a44281a98042a19081421091a451834081a980218053a884a1a38190418031 box17503_7_gram493_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x428092a491a44281a98042a19081421091a45183 box17503_7_gram493_run8_eq (box17503_7_gram493_run16_eq))

private def box17503_7_gram493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram493_run16 0 0 1 10 (159642561373885) false).map Grid.toRows)
private def box17503_7_gram493_left : Option (Grid 11) := box17503_7_gram493_leftRows.map Grid.ofRows
private theorem box17503_7_gram493_left_eq : splitChild? row17503Orientation.signs box17503_7_gram493_run16 0 0 1 10 (159642561373885) false = box17503_7_gram493_left := by decide +kernel

private def box17503_7_gram493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram493_run16 0 0 1 10 (159642561373885) true).map Grid.toRows)
private def box17503_7_gram493_right : Option (Grid 11) := box17503_7_gram493_rightRows.map Grid.ofRows
private theorem box17503_7_gram493_right_eq : splitChild? row17503Orientation.signs box17503_7_gram493_run16 0 0 1 10 (159642561373885) true = box17503_7_gram493_right := by decide +kernel

private def box17503_7_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram493_left.bind (run row17503Orientation.signs 8 0x864086208420642082104298219891846084869260529281408184a082a0218050a8a285825484a154a1a081a041))).map Grid.toRows)
private def box17503_7_gram494_run0 : Option (Grid 11) := box17503_7_gram494_run0Rows.map Grid.ofRows
private theorem box17503_7_gram494_run0_eq : (box17503_7_gram493_left.bind (run row17503Orientation.signs 8 0x864086208420642082104298219891846084869260529281408184a082a0218050a8a285825484a154a1a081a041)) = box17503_7_gram494_run0 := by decide +kernel

private def box17503_7_gram494_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram494_run0.bind (run row17503Orientation.signs 8 0x864086208420642082104298219891846084869260529281408184a082a0))).map Grid.toRows)
private def box17503_7_gram494_run8 : Option (Grid 11) := box17503_7_gram494_run8Rows.map Grid.ofRows
private theorem box17503_7_gram494_run8_eq : (box17503_7_gram494_run0.bind (run row17503Orientation.signs 8 0x864086208420642082104298219891846084869260529281408184a082a0)) = box17503_7_gram494_run8 := by decide +kernel

private def box17503_7_gram494_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram494_run8.bind (run row17503Orientation.signs 7 0x8640862084206420821042982198))).map Grid.toRows)
private def box17503_7_gram494_run16 : Option (Grid 11) := box17503_7_gram494_run16Rows.map Grid.ofRows
private theorem box17503_7_gram494_run16_eq : (box17503_7_gram494_run8.bind (run row17503Orientation.signs 7 0x8640862084206420821042982198)) = box17503_7_gram494_run16 := by decide +kernel

private theorem box17503_7_gram494_run : box17503_7_gram493_left.bind (run row17503Orientation.signs 23 0x864086208420642082104298219891846084869260529281408184a082a0218050a8a285825484a154a1a081a041) = box17503_7_gram494_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x864086208420642082104298219891846084869260529281408184a082a0218050a8a285825484a154a1a081a041 box17503_7_gram494_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x864086208420642082104298219891846084869260529281408184a082a0 box17503_7_gram494_run8_eq (box17503_7_gram494_run16_eq))

def box17503_7_gram494 : Tree 11 := .close 23 0x864086208420642082104298219891846084869260529281408184a082a0218050a8a285825484a154a1a081a041
private theorem box17503_7_gram494_checked : box17503_7_gram494.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram493_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram494_run (by decide +kernel)

private def box17503_7_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram493_right.bind (run row17503Orientation.signs 8 0x90a2a092905292a190812180a940a920a28591a4905292819081408184a082a0a980958050a8a081a041))).map Grid.toRows)
private def box17503_7_gram495_run0 : Option (Grid 11) := box17503_7_gram495_run0Rows.map Grid.ofRows
private theorem box17503_7_gram495_run0_eq : (box17503_7_gram493_right.bind (run row17503Orientation.signs 8 0x90a2a092905292a190812180a940a920a28591a4905292819081408184a082a0a980958050a8a081a041)) = box17503_7_gram495_run0 := by decide +kernel

private def box17503_7_gram495_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram495_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a190812180a940a920a28591a4905292819081))).map Grid.toRows)
private def box17503_7_gram495_run8 : Option (Grid 11) := box17503_7_gram495_run8Rows.map Grid.ofRows
private theorem box17503_7_gram495_run8_eq : (box17503_7_gram495_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a190812180a940a920a28591a4905292819081)) = box17503_7_gram495_run8 := by decide +kernel

private def box17503_7_gram495_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram495_run8.bind (run row17503Orientation.signs 5 0x90a2a092905292a19081))).map Grid.toRows)
private def box17503_7_gram495_run16 : Option (Grid 11) := box17503_7_gram495_run16Rows.map Grid.ofRows
private theorem box17503_7_gram495_run16_eq : (box17503_7_gram495_run8.bind (run row17503Orientation.signs 5 0x90a2a092905292a19081)) = box17503_7_gram495_run16 := by decide +kernel

private theorem box17503_7_gram495_run : box17503_7_gram493_right.bind (run row17503Orientation.signs 21 0x90a2a092905292a190812180a940a920a28591a4905292819081408184a082a0a980958050a8a081a041) = box17503_7_gram495_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x90a2a092905292a190812180a940a920a28591a4905292819081408184a082a0a980958050a8a081a041 box17503_7_gram495_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x90a2a092905292a190812180a940a920a28591a4905292819081 box17503_7_gram495_run8_eq (box17503_7_gram495_run16_eq))

def box17503_7_gram495 : Tree 11 := .close 21 0x90a2a092905292a190812180a940a920a28591a4905292819081408184a082a0a980958050a8a081a041
private theorem box17503_7_gram495_checked : box17503_7_gram495.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram493_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram495_run (by decide +kernel)

def box17503_7_gram493 : Tree 11 := .split 18 0x428092a491a44281a98042a19081421091a451834081a980218053a884a1a38190418031 1 10 (159642561373885) box17503_7_gram494 box17503_7_gram495
private theorem box17503_7_gram493_checked : box17503_7_gram493.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram492_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram493_run box17503_7_gram493_left_eq box17503_7_gram493_right_eq box17503_7_gram494_checked box17503_7_gram495_checked

private def box17503_7_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram492_right.bind (run row17503Orientation.signs 8 0x53a890818231a3212180a28551a48231321040819041218091a484a1a98140818031))).map Grid.toRows)
private def box17503_7_gram496_run0 : Option (Grid 11) := box17503_7_gram496_run0Rows.map Grid.ofRows
private theorem box17503_7_gram496_run0_eq : (box17503_7_gram492_right.bind (run row17503Orientation.signs 8 0x53a890818231a3212180a28551a48231321040819041218091a484a1a98140818031)) = box17503_7_gram496_run0 := by decide +kernel

private def box17503_7_gram496_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram496_run0.bind (run row17503Orientation.signs 8 0x53a890818231a3212180a28551a482313210))).map Grid.toRows)
private def box17503_7_gram496_run8 : Option (Grid 11) := box17503_7_gram496_run8Rows.map Grid.ofRows
private theorem box17503_7_gram496_run8_eq : (box17503_7_gram496_run0.bind (run row17503Orientation.signs 8 0x53a890818231a3212180a28551a482313210)) = box17503_7_gram496_run8 := by decide +kernel

private def box17503_7_gram496_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram496_run8.bind (run row17503Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box17503_7_gram496_run16 : Option (Grid 11) := box17503_7_gram496_run16Rows.map Grid.ofRows
private theorem box17503_7_gram496_run16_eq : (box17503_7_gram496_run8.bind (run row17503Orientation.signs 1 0x53a8)) = box17503_7_gram496_run16 := by decide +kernel

private theorem box17503_7_gram496_run : box17503_7_gram492_right.bind (run row17503Orientation.signs 17 0x53a890818231a3212180a28551a48231321040819041218091a484a1a98140818031) = box17503_7_gram496_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x53a890818231a3212180a28551a48231321040819041218091a484a1a98140818031 box17503_7_gram496_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x53a890818231a3212180a28551a482313210 box17503_7_gram496_run8_eq (box17503_7_gram496_run16_eq))

private def box17503_7_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram496_run16 0 0 1 10 (159642561373885) false).map Grid.toRows)
private def box17503_7_gram496_left : Option (Grid 11) := box17503_7_gram496_leftRows.map Grid.ofRows
private theorem box17503_7_gram496_left_eq : splitChild? row17503Orientation.signs box17503_7_gram496_run16 0 0 1 10 (159642561373885) false = box17503_7_gram496_left := by decide +kernel

private def box17503_7_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram496_run16 0 0 1 10 (159642561373885) true).map Grid.toRows)
private def box17503_7_gram496_right : Option (Grid 11) := box17503_7_gram496_rightRows.map Grid.ofRows
private theorem box17503_7_gram496_right_eq : splitChild? row17503Orientation.signs box17503_7_gram496_run16 0 0 1 10 (159642561373885) true = box17503_7_gram496_right := by decide +kernel

private def box17503_7_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram496_left.bind (run row17503Orientation.signs 8 0xa92090a2a09292a19081a94191802180a28591a49052928182a0a9809580218050a891a4a25392a1a081a04182314081a321a98021803210a28584a1))).map Grid.toRows)
private def box17503_7_gram497_run0 : Option (Grid 11) := box17503_7_gram497_run0Rows.map Grid.ofRows
private theorem box17503_7_gram497_run0_eq : (box17503_7_gram496_left.bind (run row17503Orientation.signs 8 0xa92090a2a09292a19081a94191802180a28591a49052928182a0a9809580218050a891a4a25392a1a081a04182314081a321a98021803210a28584a1)) = box17503_7_gram497_run0 := by decide +kernel

private def box17503_7_gram497_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram497_run0.bind (run row17503Orientation.signs 8 0xa92090a2a09292a19081a94191802180a28591a49052928182a0a9809580218050a891a4a25392a1a081a041))).map Grid.toRows)
private def box17503_7_gram497_run8 : Option (Grid 11) := box17503_7_gram497_run8Rows.map Grid.ofRows
private theorem box17503_7_gram497_run8_eq : (box17503_7_gram497_run0.bind (run row17503Orientation.signs 8 0xa92090a2a09292a19081a94191802180a28591a49052928182a0a9809580218050a891a4a25392a1a081a041)) = box17503_7_gram497_run8 := by decide +kernel

private def box17503_7_gram497_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram497_run8.bind (run row17503Orientation.signs 8 0xa92090a2a09292a19081a94191802180a28591a49052928182a0a980))).map Grid.toRows)
private def box17503_7_gram497_run16 : Option (Grid 11) := box17503_7_gram497_run16Rows.map Grid.ofRows
private theorem box17503_7_gram497_run16_eq : (box17503_7_gram497_run8.bind (run row17503Orientation.signs 8 0xa92090a2a09292a19081a94191802180a28591a49052928182a0a980)) = box17503_7_gram497_run16 := by decide +kernel

private def box17503_7_gram497_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram497_run16.bind (run row17503Orientation.signs 6 0xa92090a2a09292a19081a941))).map Grid.toRows)
private def box17503_7_gram497_run24 : Option (Grid 11) := box17503_7_gram497_run24Rows.map Grid.ofRows
private theorem box17503_7_gram497_run24_eq : (box17503_7_gram497_run16.bind (run row17503Orientation.signs 6 0xa92090a2a09292a19081a941)) = box17503_7_gram497_run24 := by decide +kernel

private theorem box17503_7_gram497_run : box17503_7_gram496_left.bind (run row17503Orientation.signs 30 0xa92090a2a09292a19081a94191802180a28591a49052928182a0a9809580218050a891a4a25392a1a081a04182314081a321a98021803210a28584a1) = box17503_7_gram497_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa92090a2a09292a19081a94191802180a28591a49052928182a0a9809580218050a891a4a25392a1a081a04182314081a321a98021803210a28584a1 box17503_7_gram497_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa92090a2a09292a19081a94191802180a28591a49052928182a0a9809580218050a891a4a25392a1a081a041 box17503_7_gram497_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa92090a2a09292a19081a94191802180a28591a49052928182a0a980 box17503_7_gram497_run16_eq (box17503_7_gram497_run24_eq)))

def box17503_7_gram497 : Tree 11 := .close 30 0xa92090a2a09292a19081a94191802180a28591a49052928182a0a9809580218050a891a4a25392a1a081a04182314081a321a98021803210a28584a1
private theorem box17503_7_gram497_checked : box17503_7_gram497.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram496_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram497_run (by decide +kernel)

private def box17503_7_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram496_right.bind (run row17503Orientation.signs 8 0x82919231823191802130321032a921a991a4a253905292a19381a941a32191802180321053a891a495a382a3a253905292a1a941a32191802180321053a891a495a382a3a253905292a1a321a98091802180321053a850a891a482a3a253905292a1a041a321a9802180321053a850a891a495a3a253504354a193814381908140818231a321a9802180321053a891a851a891a451a4a25384a154a1a0418231a321a98021803210))).map Grid.toRows)
private def box17503_7_gram498_run0 : Option (Grid 11) := box17503_7_gram498_run0Rows.map Grid.ofRows
private theorem box17503_7_gram498_run0_eq : (box17503_7_gram496_right.bind (run row17503Orientation.signs 8 0x82919231823191802130321032a921a991a4a253905292a19381a941a32191802180321053a891a495a382a3a253905292a1a941a32191802180321053a891a495a382a3a253905292a1a321a98091802180321053a850a891a482a3a253905292a1a041a321a9802180321053a850a891a495a3a253504354a193814381908140818231a321a9802180321053a891a851a891a451a4a25384a154a1a0418231a321a98021803210)) = box17503_7_gram498_run0 := by decide +kernel

private def box17503_7_gram498_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram498_run0.bind (run row17503Orientation.signs 8 0x82919231823191802130321032a921a991a4a253905292a19381a941a32191802180321053a891a495a382a3a253905292a1a941a32191802180321053a891a495a382a3a253905292a1a321a98091802180321053a850a891a482a3a253905292a1a041a321a9802180321053a850a891a495a3a253504354a193814381908140818231a321a9802180321053a891a851a891a451a4a253))).map Grid.toRows)
private def box17503_7_gram498_run8 : Option (Grid 11) := box17503_7_gram498_run8Rows.map Grid.ofRows
private theorem box17503_7_gram498_run8_eq : (box17503_7_gram498_run0.bind (run row17503Orientation.signs 8 0x82919231823191802130321032a921a991a4a253905292a19381a941a32191802180321053a891a495a382a3a253905292a1a941a32191802180321053a891a495a382a3a253905292a1a321a98091802180321053a850a891a482a3a253905292a1a041a321a9802180321053a850a891a495a3a253504354a193814381908140818231a321a9802180321053a891a851a891a451a4a253)) = box17503_7_gram498_run8 := by decide +kernel

private def box17503_7_gram498_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram498_run8.bind (run row17503Orientation.signs 8 0x82919231823191802130321032a921a991a4a253905292a19381a941a32191802180321053a891a495a382a3a253905292a1a941a32191802180321053a891a495a382a3a253905292a1a321a98091802180321053a850a891a482a3a253905292a1a041a321a9802180321053a850a891a495a3a253504354a193814381908140818231a321a980))).map Grid.toRows)
private def box17503_7_gram498_run16 : Option (Grid 11) := box17503_7_gram498_run16Rows.map Grid.ofRows
private theorem box17503_7_gram498_run16_eq : (box17503_7_gram498_run8.bind (run row17503Orientation.signs 8 0x82919231823191802130321032a921a991a4a253905292a19381a941a32191802180321053a891a495a382a3a253905292a1a941a32191802180321053a891a495a382a3a253905292a1a321a98091802180321053a850a891a482a3a253905292a1a041a321a9802180321053a850a891a495a3a253504354a193814381908140818231a321a980)) = box17503_7_gram498_run16 := by decide +kernel

private def box17503_7_gram498_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram498_run16.bind (run row17503Orientation.signs 8 0x82919231823191802130321032a921a991a4a253905292a19381a941a32191802180321053a891a495a382a3a253905292a1a941a32191802180321053a891a495a382a3a253905292a1a321a98091802180321053a850a891a482a3a253905292a1a041a321a9802180321053a850a891a495a3a2535043))).map Grid.toRows)
private def box17503_7_gram498_run24 : Option (Grid 11) := box17503_7_gram498_run24Rows.map Grid.ofRows
private theorem box17503_7_gram498_run24_eq : (box17503_7_gram498_run16.bind (run row17503Orientation.signs 8 0x82919231823191802130321032a921a991a4a253905292a19381a941a32191802180321053a891a495a382a3a253905292a1a941a32191802180321053a891a495a382a3a253905292a1a321a98091802180321053a850a891a482a3a253905292a1a041a321a9802180321053a850a891a495a3a2535043)) = box17503_7_gram498_run24 := by decide +kernel

private def box17503_7_gram498_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram498_run24.bind (run row17503Orientation.signs 8 0x82919231823191802130321032a921a991a4a253905292a19381a941a32191802180321053a891a495a382a3a253905292a1a941a32191802180321053a891a495a382a3a253905292a1a321a98091802180321053a850a891a482a3a253905292a1a041a321a980))).map Grid.toRows)
private def box17503_7_gram498_run32 : Option (Grid 11) := box17503_7_gram498_run32Rows.map Grid.ofRows
private theorem box17503_7_gram498_run32_eq : (box17503_7_gram498_run24.bind (run row17503Orientation.signs 8 0x82919231823191802130321032a921a991a4a253905292a19381a941a32191802180321053a891a495a382a3a253905292a1a941a32191802180321053a891a495a382a3a253905292a1a321a98091802180321053a850a891a482a3a253905292a1a041a321a980)) = box17503_7_gram498_run32 := by decide +kernel

private def box17503_7_gram498_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram498_run32.bind (run row17503Orientation.signs 8 0x82919231823191802130321032a921a991a4a253905292a19381a941a32191802180321053a891a495a382a3a253905292a1a941a32191802180321053a891a495a382a3a253905292a1a321a98091802180321053a850a8))).map Grid.toRows)
private def box17503_7_gram498_run40 : Option (Grid 11) := box17503_7_gram498_run40Rows.map Grid.ofRows
private theorem box17503_7_gram498_run40_eq : (box17503_7_gram498_run32.bind (run row17503Orientation.signs 8 0x82919231823191802130321032a921a991a4a253905292a19381a941a32191802180321053a891a495a382a3a253905292a1a941a32191802180321053a891a495a382a3a253905292a1a321a98091802180321053a850a8)) = box17503_7_gram498_run40 := by decide +kernel

private def box17503_7_gram498_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram498_run40.bind (run row17503Orientation.signs 8 0x82919231823191802130321032a921a991a4a253905292a19381a941a32191802180321053a891a495a382a3a253905292a1a941a32191802180321053a891a495a382a3a2539052))).map Grid.toRows)
private def box17503_7_gram498_run48 : Option (Grid 11) := box17503_7_gram498_run48Rows.map Grid.ofRows
private theorem box17503_7_gram498_run48_eq : (box17503_7_gram498_run40.bind (run row17503Orientation.signs 8 0x82919231823191802130321032a921a991a4a253905292a19381a941a32191802180321053a891a495a382a3a253905292a1a941a32191802180321053a891a495a382a3a2539052)) = box17503_7_gram498_run48 := by decide +kernel

private def box17503_7_gram498_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram498_run48.bind (run row17503Orientation.signs 8 0x82919231823191802130321032a921a991a4a253905292a19381a941a32191802180321053a891a495a382a3a253905292a1a941a3219180))).map Grid.toRows)
private def box17503_7_gram498_run56 : Option (Grid 11) := box17503_7_gram498_run56Rows.map Grid.ofRows
private theorem box17503_7_gram498_run56_eq : (box17503_7_gram498_run48.bind (run row17503Orientation.signs 8 0x82919231823191802130321032a921a991a4a253905292a19381a941a32191802180321053a891a495a382a3a253905292a1a941a3219180)) = box17503_7_gram498_run56 := by decide +kernel

private def box17503_7_gram498_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram498_run56.bind (run row17503Orientation.signs 8 0x82919231823191802130321032a921a991a4a253905292a19381a941a32191802180321053a891a4))).map Grid.toRows)
private def box17503_7_gram498_run64 : Option (Grid 11) := box17503_7_gram498_run64Rows.map Grid.ofRows
private theorem box17503_7_gram498_run64_eq : (box17503_7_gram498_run56.bind (run row17503Orientation.signs 8 0x82919231823191802130321032a921a991a4a253905292a19381a941a32191802180321053a891a4)) = box17503_7_gram498_run64 := by decide +kernel

private def box17503_7_gram498_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram498_run64.bind (run row17503Orientation.signs 8 0x82919231823191802130321032a921a991a4a253905292a1))).map Grid.toRows)
private def box17503_7_gram498_run72 : Option (Grid 11) := box17503_7_gram498_run72Rows.map Grid.ofRows
private theorem box17503_7_gram498_run72_eq : (box17503_7_gram498_run64.bind (run row17503Orientation.signs 8 0x82919231823191802130321032a921a991a4a253905292a1)) = box17503_7_gram498_run72 := by decide +kernel

private def box17503_7_gram498_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram498_run72.bind (run row17503Orientation.signs 4 0x8291923182319180))).map Grid.toRows)
private def box17503_7_gram498_run80 : Option (Grid 11) := box17503_7_gram498_run80Rows.map Grid.ofRows
private theorem box17503_7_gram498_run80_eq : (box17503_7_gram498_run72.bind (run row17503Orientation.signs 4 0x8291923182319180)) = box17503_7_gram498_run80 := by decide +kernel

private theorem box17503_7_gram498_run : box17503_7_gram496_right.bind (run row17503Orientation.signs 84 0x82919231823191802130321032a921a991a4a253905292a19381a941a32191802180321053a891a495a382a3a253905292a1a941a32191802180321053a891a495a382a3a253905292a1a321a98091802180321053a850a891a482a3a253905292a1a041a321a9802180321053a850a891a495a3a253504354a193814381908140818231a321a9802180321053a891a851a891a451a4a25384a154a1a0418231a321a98021803210) = box17503_7_gram498_run80 :=
  run_from_eq row17503Orientation.signs 8 76 0x82919231823191802130321032a921a991a4a253905292a19381a941a32191802180321053a891a495a382a3a253905292a1a941a32191802180321053a891a495a382a3a253905292a1a321a98091802180321053a850a891a482a3a253905292a1a041a321a9802180321053a850a891a495a3a253504354a193814381908140818231a321a9802180321053a891a851a891a451a4a25384a154a1a0418231a321a98021803210 box17503_7_gram498_run0_eq (run_from_eq row17503Orientation.signs 8 68 0x82919231823191802130321032a921a991a4a253905292a19381a941a32191802180321053a891a495a382a3a253905292a1a941a32191802180321053a891a495a382a3a253905292a1a321a98091802180321053a850a891a482a3a253905292a1a041a321a9802180321053a850a891a495a3a253504354a193814381908140818231a321a9802180321053a891a851a891a451a4a253 box17503_7_gram498_run8_eq (run_from_eq row17503Orientation.signs 8 60 0x82919231823191802130321032a921a991a4a253905292a19381a941a32191802180321053a891a495a382a3a253905292a1a941a32191802180321053a891a495a382a3a253905292a1a321a98091802180321053a850a891a482a3a253905292a1a041a321a9802180321053a850a891a495a3a253504354a193814381908140818231a321a980 box17503_7_gram498_run16_eq (run_from_eq row17503Orientation.signs 8 52 0x82919231823191802130321032a921a991a4a253905292a19381a941a32191802180321053a891a495a382a3a253905292a1a941a32191802180321053a891a495a382a3a253905292a1a321a98091802180321053a850a891a482a3a253905292a1a041a321a9802180321053a850a891a495a3a2535043 box17503_7_gram498_run24_eq (run_from_eq row17503Orientation.signs 8 44 0x82919231823191802130321032a921a991a4a253905292a19381a941a32191802180321053a891a495a382a3a253905292a1a941a32191802180321053a891a495a382a3a253905292a1a321a98091802180321053a850a891a482a3a253905292a1a041a321a980 box17503_7_gram498_run32_eq (run_from_eq row17503Orientation.signs 8 36 0x82919231823191802130321032a921a991a4a253905292a19381a941a32191802180321053a891a495a382a3a253905292a1a941a32191802180321053a891a495a382a3a253905292a1a321a98091802180321053a850a8 box17503_7_gram498_run40_eq (run_from_eq row17503Orientation.signs 8 28 0x82919231823191802130321032a921a991a4a253905292a19381a941a32191802180321053a891a495a382a3a253905292a1a941a32191802180321053a891a495a382a3a2539052 box17503_7_gram498_run48_eq (run_from_eq row17503Orientation.signs 8 20 0x82919231823191802130321032a921a991a4a253905292a19381a941a32191802180321053a891a495a382a3a253905292a1a941a3219180 box17503_7_gram498_run56_eq (run_from_eq row17503Orientation.signs 8 12 0x82919231823191802130321032a921a991a4a253905292a19381a941a32191802180321053a891a4 box17503_7_gram498_run64_eq (run_from_eq row17503Orientation.signs 8 4 0x82919231823191802130321032a921a991a4a253905292a1 box17503_7_gram498_run72_eq (box17503_7_gram498_run80_eq))))))))))

def box17503_7_gram498 : Tree 11 := .close 84 0x82919231823191802130321032a921a991a4a253905292a19381a941a32191802180321053a891a495a382a3a253905292a1a941a32191802180321053a891a495a382a3a253905292a1a321a98091802180321053a850a891a482a3a253905292a1a041a321a9802180321053a850a891a495a3a253504354a193814381908140818231a321a9802180321053a891a851a891a451a4a25384a154a1a0418231a321a98021803210
private theorem box17503_7_gram498_checked : box17503_7_gram498.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram496_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram498_run (by decide +kernel)

def box17503_7_gram496 : Tree 11 := .split 17 0x53a890818231a3212180a28551a48231321040819041218091a484a1a98140818031 1 10 (159642561373885) box17503_7_gram497 box17503_7_gram498
private theorem box17503_7_gram496_checked : box17503_7_gram496.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram492_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram496_run box17503_7_gram496_left_eq box17503_7_gram496_right_eq box17503_7_gram497_checked box17503_7_gram498_checked

def box17503_7_gram492 : Tree 11 := .split 6 0x408182a5a28591a484a1a981 1 8 (74859461473427) box17503_7_gram493 box17503_7_gram496
private theorem box17503_7_gram492_checked : box17503_7_gram492.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram491_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram492_run box17503_7_gram492_left_eq box17503_7_gram492_right_eq box17503_7_gram493_checked box17503_7_gram496_checked

private theorem box17503_7_gram499_run : box17503_7_gram491_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram491_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram491_right

private def box17503_7_gram499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram491_right 0 0 1 8 (74859461473427) false).map Grid.toRows)
private def box17503_7_gram499_left : Option (Grid 11) := box17503_7_gram499_leftRows.map Grid.ofRows
private theorem box17503_7_gram499_left_eq : splitChild? row17503Orientation.signs box17503_7_gram491_right 0 0 1 8 (74859461473427) false = box17503_7_gram499_left := by decide +kernel

private def box17503_7_gram499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram491_right 0 0 1 8 (74859461473427) true).map Grid.toRows)
private def box17503_7_gram499_right : Option (Grid 11) := box17503_7_gram499_rightRows.map Grid.ofRows
private theorem box17503_7_gram499_right_eq : splitChild? row17503Orientation.signs box17503_7_gram491_right 0 0 1 8 (74859461473427) true = box17503_7_gram499_right := by decide +kernel

private def box17503_7_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram499_left.bind (run row17503Orientation.signs 8 0x90769781918460524381408184a0a980a25050a890a440a1a081708187318031))).map Grid.toRows)
private def box17503_7_gram500_run0 : Option (Grid 11) := box17503_7_gram500_run0Rows.map Grid.ofRows
private theorem box17503_7_gram500_run0_eq : (box17503_7_gram499_left.bind (run row17503Orientation.signs 8 0x90769781918460524381408184a0a980a25050a890a440a1a081708187318031)) = box17503_7_gram500_run0 := by decide +kernel

private def box17503_7_gram500_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram500_run0.bind (run row17503Orientation.signs 8 0x90769781918460524381408184a0a980))).map Grid.toRows)
private def box17503_7_gram500_run8 : Option (Grid 11) := box17503_7_gram500_run8Rows.map Grid.ofRows
private theorem box17503_7_gram500_run8_eq : (box17503_7_gram500_run0.bind (run row17503Orientation.signs 8 0x90769781918460524381408184a0a980)) = box17503_7_gram500_run8 := by decide +kernel

private theorem box17503_7_gram500_run : box17503_7_gram499_left.bind (run row17503Orientation.signs 16 0x90769781918460524381408184a0a980a25050a890a440a1a081708187318031) = box17503_7_gram500_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x90769781918460524381408184a0a980a25050a890a440a1a081708187318031 box17503_7_gram500_run0_eq (box17503_7_gram500_run8_eq)

private def box17503_7_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram500_run8 0 0 1 10 (159642561373885) false).map Grid.toRows)
private def box17503_7_gram500_left : Option (Grid 11) := box17503_7_gram500_leftRows.map Grid.ofRows
private theorem box17503_7_gram500_left_eq : splitChild? row17503Orientation.signs box17503_7_gram500_run8 0 0 1 10 (159642561373885) false = box17503_7_gram500_left := by decide +kernel

private def box17503_7_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram500_run8 0 0 1 10 (159642561373885) true).map Grid.toRows)
private def box17503_7_gram500_right : Option (Grid 11) := box17503_7_gram500_rightRows.map Grid.ofRows
private theorem box17503_7_gram500_right_eq : splitChild? row17503Orientation.signs box17503_7_gram500_run8 0 0 1 10 (159642561373885) true = box17503_7_gram500_right := by decide +kernel

private def box17503_7_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram500_left.bind (run row17503Orientation.signs 8 0x321032a921a9a2859384918484a082a0a250a940a31050a850a2a081908140314310))).map Grid.toRows)
private def box17503_7_gram501_run0 : Option (Grid 11) := box17503_7_gram501_run0Rows.map Grid.ofRows
private theorem box17503_7_gram501_run0_eq : (box17503_7_gram500_left.bind (run row17503Orientation.signs 8 0x321032a921a9a2859384918484a082a0a250a940a31050a850a2a081908140314310)) = box17503_7_gram501_run0 := by decide +kernel

private def box17503_7_gram501_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram501_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a2859384918484a082a0a250))).map Grid.toRows)
private def box17503_7_gram501_run8 : Option (Grid 11) := box17503_7_gram501_run8Rows.map Grid.ofRows
private theorem box17503_7_gram501_run8_eq : (box17503_7_gram501_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a2859384918484a082a0a250)) = box17503_7_gram501_run8 := by decide +kernel

private def box17503_7_gram501_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram501_run8.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_7_gram501_run16 : Option (Grid 11) := box17503_7_gram501_run16Rows.map Grid.ofRows
private theorem box17503_7_gram501_run16_eq : (box17503_7_gram501_run8.bind (run row17503Orientation.signs 1 0x3210)) = box17503_7_gram501_run16 := by decide +kernel

private theorem box17503_7_gram501_run : box17503_7_gram500_left.bind (run row17503Orientation.signs 17 0x321032a921a9a2859384918484a082a0a250a940a31050a850a2a081908140314310) = box17503_7_gram501_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x321032a921a9a2859384918484a082a0a250a940a31050a850a2a081908140314310 box17503_7_gram501_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a921a9a2859384918484a082a0a250 box17503_7_gram501_run8_eq (box17503_7_gram501_run16_eq))

def box17503_7_gram501 : Tree 11 := .close 17 0x321032a921a9a2859384918484a082a0a250a940a31050a850a2a081908140314310
private theorem box17503_7_gram501_checked : box17503_7_gram501.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram500_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram501_run (by decide +kernel)

private def box17503_7_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram500_right.bind (run row17503Orientation.signs 8 0xa21021a9a285918484a082a0a250a94050a89081a041))).map Grid.toRows)
private def box17503_7_gram502_run0 : Option (Grid 11) := box17503_7_gram502_run0Rows.map Grid.ofRows
private theorem box17503_7_gram502_run0_eq : (box17503_7_gram500_right.bind (run row17503Orientation.signs 8 0xa21021a9a285918484a082a0a250a94050a89081a041)) = box17503_7_gram502_run0 := by decide +kernel

private def box17503_7_gram502_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram502_run0.bind (run row17503Orientation.signs 3 0xa21021a9a285))).map Grid.toRows)
private def box17503_7_gram502_run8 : Option (Grid 11) := box17503_7_gram502_run8Rows.map Grid.ofRows
private theorem box17503_7_gram502_run8_eq : (box17503_7_gram502_run0.bind (run row17503Orientation.signs 3 0xa21021a9a285)) = box17503_7_gram502_run8 := by decide +kernel

private theorem box17503_7_gram502_run : box17503_7_gram500_right.bind (run row17503Orientation.signs 11 0xa21021a9a285918484a082a0a250a94050a89081a041) = box17503_7_gram502_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa21021a9a285918484a082a0a250a94050a89081a041 box17503_7_gram502_run0_eq (box17503_7_gram502_run8_eq)

def box17503_7_gram502 : Tree 11 := .close 11 0xa21021a9a285918484a082a0a250a94050a89081a041
private theorem box17503_7_gram502_checked : box17503_7_gram502.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram500_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram502_run (by decide +kernel)

def box17503_7_gram500 : Tree 11 := .split 16 0x90769781918460524381408184a0a980a25050a890a440a1a081708187318031 1 10 (159642561373885) box17503_7_gram501 box17503_7_gram502
private theorem box17503_7_gram500_checked : box17503_7_gram500.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram499_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram500_run box17503_7_gram500_left_eq box17503_7_gram500_right_eq box17503_7_gram501_checked box17503_7_gram502_checked

private def box17503_7_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram499_right.bind (run row17503Orientation.signs 7 0x904191a4a981408191a484a18031))).map Grid.toRows)
private def box17503_7_gram503_run0 : Option (Grid 11) := box17503_7_gram503_run0Rows.map Grid.ofRows
private theorem box17503_7_gram503_run0_eq : (box17503_7_gram499_right.bind (run row17503Orientation.signs 7 0x904191a4a981408191a484a18031)) = box17503_7_gram503_run0 := by decide +kernel

private theorem box17503_7_gram503_run : box17503_7_gram499_right.bind (run row17503Orientation.signs 7 0x904191a4a981408191a484a18031) = box17503_7_gram503_run0 :=
  box17503_7_gram503_run0_eq

private def box17503_7_gram503_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram503_run0 0 0 1 10 (159642561373885) false).map Grid.toRows)
private def box17503_7_gram503_left : Option (Grid 11) := box17503_7_gram503_leftRows.map Grid.ofRows
private theorem box17503_7_gram503_left_eq : splitChild? row17503Orientation.signs box17503_7_gram503_run0 0 0 1 10 (159642561373885) false = box17503_7_gram503_left := by decide +kernel

private def box17503_7_gram503_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram503_run0 0 0 1 10 (159642561373885) true).map Grid.toRows)
private def box17503_7_gram503_right : Option (Grid 11) := box17503_7_gram503_rightRows.map Grid.ofRows
private theorem box17503_7_gram503_right_eq : splitChild? row17503Orientation.signs box17503_7_gram503_run0 0 0 1 10 (159642561373885) true = box17503_7_gram503_right := by decide +kernel

private def box17503_7_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram503_left.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_7_gram504_run0 : Option (Grid 11) := box17503_7_gram504_run0Rows.map Grid.ofRows
private theorem box17503_7_gram504_run0_eq : (box17503_7_gram503_left.bind (run row17503Orientation.signs 1 0xa081)) = box17503_7_gram504_run0 := by decide +kernel

private theorem box17503_7_gram504_run : box17503_7_gram503_left.bind (run row17503Orientation.signs 1 0xa081) = box17503_7_gram504_run0 :=
  box17503_7_gram504_run0_eq

private def box17503_7_gram504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram504_run0 0 0 8 10 (-108957103927982) false).map Grid.toRows)
private def box17503_7_gram504_left : Option (Grid 11) := box17503_7_gram504_leftRows.map Grid.ofRows
private theorem box17503_7_gram504_left_eq : splitChild? row17503Orientation.signs box17503_7_gram504_run0 0 0 8 10 (-108957103927982) false = box17503_7_gram504_left := by decide +kernel

private def box17503_7_gram504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram504_run0 0 0 8 10 (-108957103927982) true).map Grid.toRows)
private def box17503_7_gram504_right : Option (Grid 11) := box17503_7_gram504_rightRows.map Grid.ofRows
private theorem box17503_7_gram504_right_eq : splitChild? row17503Orientation.signs box17503_7_gram504_run0 0 0 8 10 (-108957103927982) true = box17503_7_gram504_right := by decide +kernel

private def box17503_7_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram504_left.bind (run row17503Orientation.signs 8 0x8064869260929281923182a021802130321021a9a2859184908490626052938184a082a0a98050a882a5a2859084408184a0))).map Grid.toRows)
private def box17503_7_gram505_run0 : Option (Grid 11) := box17503_7_gram505_run0Rows.map Grid.ofRows
private theorem box17503_7_gram505_run0_eq : (box17503_7_gram504_left.bind (run row17503Orientation.signs 8 0x8064869260929281923182a021802130321021a9a2859184908490626052938184a082a0a98050a882a5a2859084408184a0)) = box17503_7_gram505_run0 := by decide +kernel

private def box17503_7_gram505_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram505_run0.bind (run row17503Orientation.signs 8 0x8064869260929281923182a021802130321021a9a2859184908490626052938184a0))).map Grid.toRows)
private def box17503_7_gram505_run8 : Option (Grid 11) := box17503_7_gram505_run8Rows.map Grid.ofRows
private theorem box17503_7_gram505_run8_eq : (box17503_7_gram505_run0.bind (run row17503Orientation.signs 8 0x8064869260929281923182a021802130321021a9a2859184908490626052938184a0)) = box17503_7_gram505_run8 := by decide +kernel

private def box17503_7_gram505_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram505_run8.bind (run row17503Orientation.signs 8 0x8064869260929281923182a0218021303210))).map Grid.toRows)
private def box17503_7_gram505_run16 : Option (Grid 11) := box17503_7_gram505_run16Rows.map Grid.ofRows
private theorem box17503_7_gram505_run16_eq : (box17503_7_gram505_run8.bind (run row17503Orientation.signs 8 0x8064869260929281923182a0218021303210)) = box17503_7_gram505_run16 := by decide +kernel

private def box17503_7_gram505_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram505_run16.bind (run row17503Orientation.signs 1 0x8064))).map Grid.toRows)
private def box17503_7_gram505_run24 : Option (Grid 11) := box17503_7_gram505_run24Rows.map Grid.ofRows
private theorem box17503_7_gram505_run24_eq : (box17503_7_gram505_run16.bind (run row17503Orientation.signs 1 0x8064)) = box17503_7_gram505_run24 := by decide +kernel

private theorem box17503_7_gram505_run : box17503_7_gram504_left.bind (run row17503Orientation.signs 25 0x8064869260929281923182a021802130321021a9a2859184908490626052938184a082a0a98050a882a5a2859084408184a0) = box17503_7_gram505_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x8064869260929281923182a021802130321021a9a2859184908490626052938184a082a0a98050a882a5a2859084408184a0 box17503_7_gram505_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x8064869260929281923182a021802130321021a9a2859184908490626052938184a0 box17503_7_gram505_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x8064869260929281923182a0218021303210 box17503_7_gram505_run16_eq (box17503_7_gram505_run24_eq)))

def box17503_7_gram505 : Tree 11 := .close 25 0x8064869260929281923182a021802130321021a9a2859184908490626052938184a082a0a98050a882a5a2859084408184a0
private theorem box17503_7_gram505_checked : box17503_7_gram505.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram504_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram505_run (by decide +kernel)

private def box17503_7_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram504_right.bind (run row17503Orientation.signs 8 0x905292a1a9812130a920321021a9a2859184908490626052408184a082a0a9809580a25050a89084a081408184a0))).map Grid.toRows)
private def box17503_7_gram506_run0 : Option (Grid 11) := box17503_7_gram506_run0Rows.map Grid.ofRows
private theorem box17503_7_gram506_run0_eq : (box17503_7_gram504_right.bind (run row17503Orientation.signs 8 0x905292a1a9812130a920321021a9a2859184908490626052408184a082a0a9809580a25050a89084a081408184a0)) = box17503_7_gram506_run0 := by decide +kernel

private def box17503_7_gram506_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram506_run0.bind (run row17503Orientation.signs 8 0x905292a1a9812130a920321021a9a2859184908490626052408184a082a0))).map Grid.toRows)
private def box17503_7_gram506_run8 : Option (Grid 11) := box17503_7_gram506_run8Rows.map Grid.ofRows
private theorem box17503_7_gram506_run8_eq : (box17503_7_gram506_run0.bind (run row17503Orientation.signs 8 0x905292a1a9812130a920321021a9a2859184908490626052408184a082a0)) = box17503_7_gram506_run8 := by decide +kernel

private def box17503_7_gram506_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram506_run8.bind (run row17503Orientation.signs 7 0x905292a1a9812130a920321021a9))).map Grid.toRows)
private def box17503_7_gram506_run16 : Option (Grid 11) := box17503_7_gram506_run16Rows.map Grid.ofRows
private theorem box17503_7_gram506_run16_eq : (box17503_7_gram506_run8.bind (run row17503Orientation.signs 7 0x905292a1a9812130a920321021a9)) = box17503_7_gram506_run16 := by decide +kernel

private theorem box17503_7_gram506_run : box17503_7_gram504_right.bind (run row17503Orientation.signs 23 0x905292a1a9812130a920321021a9a2859184908490626052408184a082a0a9809580a25050a89084a081408184a0) = box17503_7_gram506_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x905292a1a9812130a920321021a9a2859184908490626052408184a082a0a9809580a25050a89084a081408184a0 box17503_7_gram506_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x905292a1a9812130a920321021a9a2859184908490626052408184a082a0 box17503_7_gram506_run8_eq (box17503_7_gram506_run16_eq))

def box17503_7_gram506 : Tree 11 := .close 23 0x905292a1a9812130a920321021a9a2859184908490626052408184a082a0a9809580a25050a89084a081408184a0
private theorem box17503_7_gram506_checked : box17503_7_gram506.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram504_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram506_run (by decide +kernel)

def box17503_7_gram504 : Tree 11 := .split 1 0xa081 8 10 (-108957103927982) box17503_7_gram505 box17503_7_gram506
private theorem box17503_7_gram504_checked : box17503_7_gram504.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram503_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram504_run box17503_7_gram504_left_eq box17503_7_gram504_right_eq box17503_7_gram505_checked box17503_7_gram506_checked

private def box17503_7_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram503_right.bind (run row17503Orientation.signs 2 0xa081a041))).map Grid.toRows)
private def box17503_7_gram507_run0 : Option (Grid 11) := box17503_7_gram507_run0Rows.map Grid.ofRows
private theorem box17503_7_gram507_run0_eq : (box17503_7_gram503_right.bind (run row17503Orientation.signs 2 0xa081a041)) = box17503_7_gram507_run0 := by decide +kernel

private theorem box17503_7_gram507_run : box17503_7_gram503_right.bind (run row17503Orientation.signs 2 0xa081a041) = box17503_7_gram507_run0 :=
  box17503_7_gram507_run0_eq

private def box17503_7_gram507_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram507_run0 0 0 8 10 (-108957103927982) false).map Grid.toRows)
private def box17503_7_gram507_left : Option (Grid 11) := box17503_7_gram507_leftRows.map Grid.ofRows
private theorem box17503_7_gram507_left_eq : splitChild? row17503Orientation.signs box17503_7_gram507_run0 0 0 8 10 (-108957103927982) false = box17503_7_gram507_left := by decide +kernel

private def box17503_7_gram507_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram507_run0 0 0 8 10 (-108957103927982) true).map Grid.toRows)
private def box17503_7_gram507_right : Option (Grid 11) := box17503_7_gram507_rightRows.map Grid.ofRows
private theorem box17503_7_gram507_right_eq : splitChild? row17503Orientation.signs box17503_7_gram507_run0 0 0 8 10 (-108957103927982) true = box17503_7_gram507_right := by decide +kernel

private def box17503_7_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram507_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a920a28591a4905292a182a021a0a9809580a285908182a0a25050a891a4a980))).map Grid.toRows)
private def box17503_7_gram508_run0 : Option (Grid 11) := box17503_7_gram508_run0Rows.map Grid.ofRows
private theorem box17503_7_gram508_run0_eq : (box17503_7_gram507_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a920a28591a4905292a182a021a0a9809580a285908182a0a25050a891a4a980)) = box17503_7_gram508_run0 := by decide +kernel

private def box17503_7_gram508_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram508_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a920a28591a4905292a182a021a0a980))).map Grid.toRows)
private def box17503_7_gram508_run8 : Option (Grid 11) := box17503_7_gram508_run8Rows.map Grid.ofRows
private theorem box17503_7_gram508_run8_eq : (box17503_7_gram508_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a920a28591a4905292a182a021a0a980)) = box17503_7_gram508_run8 := by decide +kernel

private def box17503_7_gram508_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram508_run8.bind (run row17503Orientation.signs 5 0x90a2a092905292a19081))).map Grid.toRows)
private def box17503_7_gram508_run16 : Option (Grid 11) := box17503_7_gram508_run16Rows.map Grid.ofRows
private theorem box17503_7_gram508_run16_eq : (box17503_7_gram508_run8.bind (run row17503Orientation.signs 5 0x90a2a092905292a19081)) = box17503_7_gram508_run16 := by decide +kernel

private theorem box17503_7_gram508_run : box17503_7_gram507_left.bind (run row17503Orientation.signs 21 0x90a2a092905292a19081a920a28591a4905292a182a021a0a9809580a285908182a0a25050a891a4a980) = box17503_7_gram508_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x90a2a092905292a19081a920a28591a4905292a182a021a0a9809580a285908182a0a25050a891a4a980 box17503_7_gram508_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x90a2a092905292a19081a920a28591a4905292a182a021a0a980 box17503_7_gram508_run8_eq (box17503_7_gram508_run16_eq))

def box17503_7_gram508 : Tree 11 := .close 21 0x90a2a092905292a19081a920a28591a4905292a182a021a0a9809580a285908182a0a25050a891a4a980
private theorem box17503_7_gram508_checked : box17503_7_gram508.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram507_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram508_run (by decide +kernel)

private def box17503_7_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram507_right.bind (run row17503Orientation.signs 8 0x90a2905292a1908121a0a9809580a2859184908484a082a0a25050a8a081))).map Grid.toRows)
private def box17503_7_gram509_run0 : Option (Grid 11) := box17503_7_gram509_run0Rows.map Grid.ofRows
private theorem box17503_7_gram509_run0_eq : (box17503_7_gram507_right.bind (run row17503Orientation.signs 8 0x90a2905292a1908121a0a9809580a2859184908484a082a0a25050a8a081)) = box17503_7_gram509_run0 := by decide +kernel

private def box17503_7_gram509_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram509_run0.bind (run row17503Orientation.signs 7 0x90a2905292a1908121a0a9809580))).map Grid.toRows)
private def box17503_7_gram509_run8 : Option (Grid 11) := box17503_7_gram509_run8Rows.map Grid.ofRows
private theorem box17503_7_gram509_run8_eq : (box17503_7_gram509_run0.bind (run row17503Orientation.signs 7 0x90a2905292a1908121a0a9809580)) = box17503_7_gram509_run8 := by decide +kernel

private theorem box17503_7_gram509_run : box17503_7_gram507_right.bind (run row17503Orientation.signs 15 0x90a2905292a1908121a0a9809580a2859184908484a082a0a25050a8a081) = box17503_7_gram509_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x90a2905292a1908121a0a9809580a2859184908484a082a0a25050a8a081 box17503_7_gram509_run0_eq (box17503_7_gram509_run8_eq)

def box17503_7_gram509 : Tree 11 := .close 15 0x90a2905292a1908121a0a9809580a2859184908484a082a0a25050a8a081
private theorem box17503_7_gram509_checked : box17503_7_gram509.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram507_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram509_run (by decide +kernel)

def box17503_7_gram507 : Tree 11 := .split 2 0xa081a041 8 10 (-108957103927982) box17503_7_gram508 box17503_7_gram509
private theorem box17503_7_gram507_checked : box17503_7_gram507.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram503_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram507_run box17503_7_gram507_left_eq box17503_7_gram507_right_eq box17503_7_gram508_checked box17503_7_gram509_checked

def box17503_7_gram503 : Tree 11 := .split 7 0x904191a4a981408191a484a18031 1 10 (159642561373885) box17503_7_gram504 box17503_7_gram507
private theorem box17503_7_gram503_checked : box17503_7_gram503.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram499_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram503_run box17503_7_gram503_left_eq box17503_7_gram503_right_eq box17503_7_gram504_checked box17503_7_gram507_checked

def box17503_7_gram499 : Tree 11 := .split 0 0x0 1 8 (74859461473427) box17503_7_gram500 box17503_7_gram503
private theorem box17503_7_gram499_checked : box17503_7_gram499.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram491_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram499_run box17503_7_gram499_left_eq box17503_7_gram499_right_eq box17503_7_gram500_checked box17503_7_gram503_checked

def box17503_7_gram491 : Tree 11 := .split 0 0x0 8 10 (-121628468289458) box17503_7_gram492 box17503_7_gram499
theorem box17503_7_gram491_checked : box17503_7_gram491.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram490_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram491_run box17503_7_gram491_left_eq box17503_7_gram491_right_eq box17503_7_gram492_checked box17503_7_gram499_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
