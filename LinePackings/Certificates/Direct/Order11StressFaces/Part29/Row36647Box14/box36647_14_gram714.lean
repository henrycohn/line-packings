module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

/-! # Gram checks for row 36647 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_14_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram713_left.bind (run row36647Orientation.signs 2 0x91549564))).map Grid.toRows)
private def box36647_14_gram714_run0 : Option (Grid 11) := box36647_14_gram714_run0Rows.map Grid.ofRows
private theorem box36647_14_gram714_run0_eq : (box36647_14_gram713_left.bind (run row36647Orientation.signs 2 0x91549564)) = box36647_14_gram714_run0 := by decide +kernel

private theorem box36647_14_gram714_run : box36647_14_gram713_left.bind (run row36647Orientation.signs 2 0x91549564) = box36647_14_gram714_run0 :=
  box36647_14_gram714_run0_eq

private def box36647_14_gram714_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram714_run0 0 0 4 6 (-188337404563329) false).map Grid.toRows)
private def box36647_14_gram714_left : Option (Grid 11) := box36647_14_gram714_leftRows.map Grid.ofRows
private theorem box36647_14_gram714_left_eq : splitChild? row36647Orientation.signs box36647_14_gram714_run0 0 0 4 6 (-188337404563329) false = box36647_14_gram714_left := by decide +kernel

private def box36647_14_gram714_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram714_run0 0 0 4 6 (-188337404563329) true).map Grid.toRows)
private def box36647_14_gram714_right : Option (Grid 11) := box36647_14_gram714_rightRows.map Grid.ofRows
private theorem box36647_14_gram714_right_eq : splitChild? row36647Orientation.signs box36647_14_gram714_run0 0 0 4 6 (-188337404563329) true = box36647_14_gram714_right := by decide +kernel

private def box36647_14_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram714_left.bind (run row36647Orientation.signs 8 0xa0525061615221a661949864915486949564))).map Grid.toRows)
private def box36647_14_gram715_run0 : Option (Grid 11) := box36647_14_gram715_run0Rows.map Grid.ofRows
private theorem box36647_14_gram715_run0_eq : (box36647_14_gram714_left.bind (run row36647Orientation.signs 8 0xa0525061615221a661949864915486949564)) = box36647_14_gram715_run0 := by decide +kernel

private def box36647_14_gram715_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram715_run0.bind (run row36647Orientation.signs 1 0xa052))).map Grid.toRows)
private def box36647_14_gram715_run8 : Option (Grid 11) := box36647_14_gram715_run8Rows.map Grid.ofRows
private theorem box36647_14_gram715_run8_eq : (box36647_14_gram715_run0.bind (run row36647Orientation.signs 1 0xa052)) = box36647_14_gram715_run8 := by decide +kernel

private theorem box36647_14_gram715_run : box36647_14_gram714_left.bind (run row36647Orientation.signs 9 0xa0525061615221a661949864915486949564) = box36647_14_gram715_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0xa0525061615221a661949864915486949564 box36647_14_gram715_run0_eq (box36647_14_gram715_run8_eq)

private def box36647_14_gram715_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram715_run8 0 0 5 6 (114367572421611) false).map Grid.toRows)
private def box36647_14_gram715_left : Option (Grid 11) := box36647_14_gram715_leftRows.map Grid.ofRows
private theorem box36647_14_gram715_left_eq : splitChild? row36647Orientation.signs box36647_14_gram715_run8 0 0 5 6 (114367572421611) false = box36647_14_gram715_left := by decide +kernel

private def box36647_14_gram715_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram715_run8 0 0 5 6 (114367572421611) true).map Grid.toRows)
private def box36647_14_gram715_right : Option (Grid 11) := box36647_14_gram715_rightRows.map Grid.ofRows
private theorem box36647_14_gram715_right_eq : splitChild? row36647Orientation.signs box36647_14_gram715_run8 0 0 5 6 (114367572421611) true = box36647_14_gram715_right := by decide +kernel

private def box36647_14_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram715_left.bind (run row36647Orientation.signs 6 0x81a6a265a165716561546152))).map Grid.toRows)
private def box36647_14_gram716_run0 : Option (Grid 11) := box36647_14_gram716_run0Rows.map Grid.ofRows
private theorem box36647_14_gram716_run0_eq : (box36647_14_gram715_left.bind (run row36647Orientation.signs 6 0x81a6a265a165716561546152)) = box36647_14_gram716_run0 := by decide +kernel

private theorem box36647_14_gram716_run : box36647_14_gram715_left.bind (run row36647Orientation.signs 6 0x81a6a265a165716561546152) = box36647_14_gram716_run0 :=
  box36647_14_gram716_run0_eq

private def box36647_14_gram716_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram716_run0 0 0 4 5 (58890198315322) false).map Grid.toRows)
private def box36647_14_gram716_left : Option (Grid 11) := box36647_14_gram716_leftRows.map Grid.ofRows
private theorem box36647_14_gram716_left_eq : splitChild? row36647Orientation.signs box36647_14_gram716_run0 0 0 4 5 (58890198315322) false = box36647_14_gram716_left := by decide +kernel

private def box36647_14_gram716_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram716_run0 0 0 4 5 (58890198315322) true).map Grid.toRows)
private def box36647_14_gram716_right : Option (Grid 11) := box36647_14_gram716_rightRows.map Grid.ofRows
private theorem box36647_14_gram716_right_eq : splitChild? row36647Orientation.signs box36647_14_gram716_run0 0 0 4 5 (58890198315322) true = box36647_14_gram716_right := by decide +kernel

private def box36647_14_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram716_left.bind (run row36647Orientation.signs 8 0x405180415021725481542154a45260525061405185a642a686a4a45260527691a9615021765491547154215442a67495a4659564825461544251))).map Grid.toRows)
private def box36647_14_gram717_run0 : Option (Grid 11) := box36647_14_gram717_run0Rows.map Grid.ofRows
private theorem box36647_14_gram717_run0_eq : (box36647_14_gram716_left.bind (run row36647Orientation.signs 8 0x405180415021725481542154a45260525061405185a642a686a4a45260527691a9615021765491547154215442a67495a4659564825461544251)) = box36647_14_gram717_run0 := by decide +kernel

private def box36647_14_gram717_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram717_run0.bind (run row36647Orientation.signs 8 0x405180415021725481542154a45260525061405185a642a686a4a45260527691a9615021765491547154))).map Grid.toRows)
private def box36647_14_gram717_run8 : Option (Grid 11) := box36647_14_gram717_run8Rows.map Grid.ofRows
private theorem box36647_14_gram717_run8_eq : (box36647_14_gram717_run0.bind (run row36647Orientation.signs 8 0x405180415021725481542154a45260525061405185a642a686a4a45260527691a9615021765491547154)) = box36647_14_gram717_run8 := by decide +kernel

private def box36647_14_gram717_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram717_run8.bind (run row36647Orientation.signs 8 0x405180415021725481542154a45260525061405185a642a686a4))).map Grid.toRows)
private def box36647_14_gram717_run16 : Option (Grid 11) := box36647_14_gram717_run16Rows.map Grid.ofRows
private theorem box36647_14_gram717_run16_eq : (box36647_14_gram717_run8.bind (run row36647Orientation.signs 8 0x405180415021725481542154a45260525061405185a642a686a4)) = box36647_14_gram717_run16 := by decide +kernel

private def box36647_14_gram717_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram717_run16.bind (run row36647Orientation.signs 5 0x40518041502172548154))).map Grid.toRows)
private def box36647_14_gram717_run24 : Option (Grid 11) := box36647_14_gram717_run24Rows.map Grid.ofRows
private theorem box36647_14_gram717_run24_eq : (box36647_14_gram717_run16.bind (run row36647Orientation.signs 5 0x40518041502172548154)) = box36647_14_gram717_run24 := by decide +kernel

private theorem box36647_14_gram717_run : box36647_14_gram716_left.bind (run row36647Orientation.signs 29 0x405180415021725481542154a45260525061405185a642a686a4a45260527691a9615021765491547154215442a67495a4659564825461544251) = box36647_14_gram717_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x405180415021725481542154a45260525061405185a642a686a4a45260527691a9615021765491547154215442a67495a4659564825461544251 box36647_14_gram717_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x405180415021725481542154a45260525061405185a642a686a4a45260527691a9615021765491547154 box36647_14_gram717_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x405180415021725481542154a45260525061405185a642a686a4 box36647_14_gram717_run16_eq (box36647_14_gram717_run24_eq)))

private def box36647_14_gram717_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram717_run24 0 0 4 6 (-194501557241806) false).map Grid.toRows)
private def box36647_14_gram717_left : Option (Grid 11) := box36647_14_gram717_leftRows.map Grid.ofRows
private theorem box36647_14_gram717_left_eq : splitChild? row36647Orientation.signs box36647_14_gram717_run24 0 0 4 6 (-194501557241806) false = box36647_14_gram717_left := by decide +kernel

private def box36647_14_gram717_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram717_run24 0 0 4 6 (-194501557241806) true).map Grid.toRows)
private def box36647_14_gram717_right : Option (Grid 11) := box36647_14_gram717_rightRows.map Grid.ofRows
private theorem box36647_14_gram717_right_eq : splitChild? row36647Orientation.signs box36647_14_gram717_run24 0 0 4 6 (-194501557241806) true = box36647_14_gram717_right := by decide +kernel

private def box36647_14_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram717_left.bind (run row36647Orientation.signs 8 0x704240717451405150212170712072a571547083a742874282a642a67495a46586949564))).map Grid.toRows)
private def box36647_14_gram718_run0 : Option (Grid 11) := box36647_14_gram718_run0Rows.map Grid.ofRows
private theorem box36647_14_gram718_run0_eq : (box36647_14_gram717_left.bind (run row36647Orientation.signs 8 0x704240717451405150212170712072a571547083a742874282a642a67495a46586949564)) = box36647_14_gram718_run0 := by decide +kernel

private def box36647_14_gram718_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram718_run0.bind (run row36647Orientation.signs 8 0x704240717451405150212170712072a571547083))).map Grid.toRows)
private def box36647_14_gram718_run8 : Option (Grid 11) := box36647_14_gram718_run8Rows.map Grid.ofRows
private theorem box36647_14_gram718_run8_eq : (box36647_14_gram718_run0.bind (run row36647Orientation.signs 8 0x704240717451405150212170712072a571547083)) = box36647_14_gram718_run8 := by decide +kernel

private def box36647_14_gram718_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram718_run8.bind (run row36647Orientation.signs 2 0x70424071))).map Grid.toRows)
private def box36647_14_gram718_run16 : Option (Grid 11) := box36647_14_gram718_run16Rows.map Grid.ofRows
private theorem box36647_14_gram718_run16_eq : (box36647_14_gram718_run8.bind (run row36647Orientation.signs 2 0x70424071)) = box36647_14_gram718_run16 := by decide +kernel

private theorem box36647_14_gram718_run : box36647_14_gram717_left.bind (run row36647Orientation.signs 18 0x704240717451405150212170712072a571547083a742874282a642a67495a46586949564) = box36647_14_gram718_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x704240717451405150212170712072a571547083a742874282a642a67495a46586949564 box36647_14_gram718_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x704240717451405150212170712072a571547083 box36647_14_gram718_run8_eq (box36647_14_gram718_run16_eq))

def box36647_14_gram718 : Tree 11 := .close 18 0x704240717451405150212170712072a571547083a742874282a642a67495a46586949564
private theorem box36647_14_gram718_checked : box36647_14_gram718.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram717_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram718_run (by decide +kernel)

private def box36647_14_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram717_right.bind (run row36647Orientation.signs 8 0x40a88073a452874270618041a02181a942a674957195a465a16521659864956486546154))).map Grid.toRows)
private def box36647_14_gram719_run0 : Option (Grid 11) := box36647_14_gram719_run0Rows.map Grid.ofRows
private theorem box36647_14_gram719_run0_eq : (box36647_14_gram717_right.bind (run row36647Orientation.signs 8 0x40a88073a452874270618041a02181a942a674957195a465a16521659864956486546154)) = box36647_14_gram719_run0 := by decide +kernel

private def box36647_14_gram719_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram719_run0.bind (run row36647Orientation.signs 8 0x40a88073a452874270618041a02181a942a67495))).map Grid.toRows)
private def box36647_14_gram719_run8 : Option (Grid 11) := box36647_14_gram719_run8Rows.map Grid.ofRows
private theorem box36647_14_gram719_run8_eq : (box36647_14_gram719_run0.bind (run row36647Orientation.signs 8 0x40a88073a452874270618041a02181a942a67495)) = box36647_14_gram719_run8 := by decide +kernel

private def box36647_14_gram719_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram719_run8.bind (run row36647Orientation.signs 2 0x40a88073))).map Grid.toRows)
private def box36647_14_gram719_run16 : Option (Grid 11) := box36647_14_gram719_run16Rows.map Grid.ofRows
private theorem box36647_14_gram719_run16_eq : (box36647_14_gram719_run8.bind (run row36647Orientation.signs 2 0x40a88073)) = box36647_14_gram719_run16 := by decide +kernel

private theorem box36647_14_gram719_run : box36647_14_gram717_right.bind (run row36647Orientation.signs 18 0x40a88073a452874270618041a02181a942a674957195a465a16521659864956486546154) = box36647_14_gram719_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x40a88073a452874270618041a02181a942a674957195a465a16521659864956486546154 box36647_14_gram719_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x40a88073a452874270618041a02181a942a67495 box36647_14_gram719_run8_eq (box36647_14_gram719_run16_eq))

def box36647_14_gram719 : Tree 11 := .close 18 0x40a88073a452874270618041a02181a942a674957195a465a16521659864956486546154
private theorem box36647_14_gram719_checked : box36647_14_gram719.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram717_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram719_run (by decide +kernel)

def box36647_14_gram717 : Tree 11 := .split 29 0x405180415021725481542154a45260525061405185a642a686a4a45260527691a9615021765491547154215442a67495a4659564825461544251 4 6 (-194501557241806) box36647_14_gram718 box36647_14_gram719
private theorem box36647_14_gram717_checked : box36647_14_gram717.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram716_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram717_run box36647_14_gram717_left_eq box36647_14_gram717_right_eq box36647_14_gram718_checked box36647_14_gram719_checked

private def box36647_14_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram716_right.bind (run row36647Orientation.signs 8 0x60525061405172a56052a7917691a961502186a4765491547154215442a67495a465a1659564825461544251))).map Grid.toRows)
private def box36647_14_gram720_run0 : Option (Grid 11) := box36647_14_gram720_run0Rows.map Grid.ofRows
private theorem box36647_14_gram720_run0_eq : (box36647_14_gram716_right.bind (run row36647Orientation.signs 8 0x60525061405172a56052a7917691a961502186a4765491547154215442a67495a465a1659564825461544251)) = box36647_14_gram720_run0 := by decide +kernel

private def box36647_14_gram720_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram720_run0.bind (run row36647Orientation.signs 8 0x60525061405172a56052a7917691a961502186a47654915471542154))).map Grid.toRows)
private def box36647_14_gram720_run8 : Option (Grid 11) := box36647_14_gram720_run8Rows.map Grid.ofRows
private theorem box36647_14_gram720_run8_eq : (box36647_14_gram720_run0.bind (run row36647Orientation.signs 8 0x60525061405172a56052a7917691a961502186a47654915471542154)) = box36647_14_gram720_run8 := by decide +kernel

private def box36647_14_gram720_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram720_run8.bind (run row36647Orientation.signs 6 0x60525061405172a56052a791))).map Grid.toRows)
private def box36647_14_gram720_run16 : Option (Grid 11) := box36647_14_gram720_run16Rows.map Grid.ofRows
private theorem box36647_14_gram720_run16_eq : (box36647_14_gram720_run8.bind (run row36647Orientation.signs 6 0x60525061405172a56052a791)) = box36647_14_gram720_run16 := by decide +kernel

private theorem box36647_14_gram720_run : box36647_14_gram716_right.bind (run row36647Orientation.signs 22 0x60525061405172a56052a7917691a961502186a4765491547154215442a67495a465a1659564825461544251) = box36647_14_gram720_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x60525061405172a56052a7917691a961502186a4765491547154215442a67495a465a1659564825461544251 box36647_14_gram720_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x60525061405172a56052a7917691a961502186a47654915471542154 box36647_14_gram720_run8_eq (box36647_14_gram720_run16_eq))

private def box36647_14_gram720_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram720_run16 0 0 4 6 (-194501557241806) false).map Grid.toRows)
private def box36647_14_gram720_left : Option (Grid 11) := box36647_14_gram720_leftRows.map Grid.ofRows
private theorem box36647_14_gram720_left_eq : splitChild? row36647Orientation.signs box36647_14_gram720_run16 0 0 4 6 (-194501557241806) false = box36647_14_gram720_left := by decide +kernel

private def box36647_14_gram720_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram720_run16 0 0 4 6 (-194501557241806) true).map Grid.toRows)
private def box36647_14_gram720_right : Option (Grid 11) := box36647_14_gram720_rightRows.map Grid.ofRows
private theorem box36647_14_gram720_right_eq : splitChild? row36647Orientation.signs box36647_14_gram720_run16 0 0 4 6 (-194501557241806) true = box36647_14_gram720_right := by decide +kernel

private def box36647_14_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram720_left.bind (run row36647Orientation.signs 8 0x704240717451405150212170712072a5a765765471547083807387427061804181a942a674957195a4657465986495646154))).map Grid.toRows)
private def box36647_14_gram721_run0 : Option (Grid 11) := box36647_14_gram721_run0Rows.map Grid.ofRows
private theorem box36647_14_gram721_run0_eq : (box36647_14_gram720_left.bind (run row36647Orientation.signs 8 0x704240717451405150212170712072a5a765765471547083807387427061804181a942a674957195a4657465986495646154)) = box36647_14_gram721_run0 := by decide +kernel

private def box36647_14_gram721_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram721_run0.bind (run row36647Orientation.signs 8 0x704240717451405150212170712072a5a765765471547083807387427061804181a9))).map Grid.toRows)
private def box36647_14_gram721_run8 : Option (Grid 11) := box36647_14_gram721_run8Rows.map Grid.ofRows
private theorem box36647_14_gram721_run8_eq : (box36647_14_gram721_run0.bind (run row36647Orientation.signs 8 0x704240717451405150212170712072a5a765765471547083807387427061804181a9)) = box36647_14_gram721_run8 := by decide +kernel

private def box36647_14_gram721_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram721_run8.bind (run row36647Orientation.signs 8 0x704240717451405150212170712072a5a765))).map Grid.toRows)
private def box36647_14_gram721_run16 : Option (Grid 11) := box36647_14_gram721_run16Rows.map Grid.ofRows
private theorem box36647_14_gram721_run16_eq : (box36647_14_gram721_run8.bind (run row36647Orientation.signs 8 0x704240717451405150212170712072a5a765)) = box36647_14_gram721_run16 := by decide +kernel

private def box36647_14_gram721_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram721_run16.bind (run row36647Orientation.signs 1 0x7042))).map Grid.toRows)
private def box36647_14_gram721_run24 : Option (Grid 11) := box36647_14_gram721_run24Rows.map Grid.ofRows
private theorem box36647_14_gram721_run24_eq : (box36647_14_gram721_run16.bind (run row36647Orientation.signs 1 0x7042)) = box36647_14_gram721_run24 := by decide +kernel

private theorem box36647_14_gram721_run : box36647_14_gram720_left.bind (run row36647Orientation.signs 25 0x704240717451405150212170712072a5a765765471547083807387427061804181a942a674957195a4657465986495646154) = box36647_14_gram721_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x704240717451405150212170712072a5a765765471547083807387427061804181a942a674957195a4657465986495646154 box36647_14_gram721_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x704240717451405150212170712072a5a765765471547083807387427061804181a9 box36647_14_gram721_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x704240717451405150212170712072a5a765 box36647_14_gram721_run16_eq (box36647_14_gram721_run24_eq)))

def box36647_14_gram721 : Tree 11 := .close 25 0x704240717451405150212170712072a5a765765471547083807387427061804181a942a674957195a4657465986495646154
private theorem box36647_14_gram721_checked : box36647_14_gram721.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram720_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram721_run (by decide +kernel)

private def box36647_14_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram720_right.bind (run row36647Orientation.signs 8 0x40854075508470838073874270614051804185a981a985a642a674957195986495646154))).map Grid.toRows)
private def box36647_14_gram722_run0 : Option (Grid 11) := box36647_14_gram722_run0Rows.map Grid.ofRows
private theorem box36647_14_gram722_run0_eq : (box36647_14_gram720_right.bind (run row36647Orientation.signs 8 0x40854075508470838073874270614051804185a981a985a642a674957195986495646154)) = box36647_14_gram722_run0 := by decide +kernel

private def box36647_14_gram722_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram722_run0.bind (run row36647Orientation.signs 8 0x40854075508470838073874270614051804185a9))).map Grid.toRows)
private def box36647_14_gram722_run8 : Option (Grid 11) := box36647_14_gram722_run8Rows.map Grid.ofRows
private theorem box36647_14_gram722_run8_eq : (box36647_14_gram722_run0.bind (run row36647Orientation.signs 8 0x40854075508470838073874270614051804185a9)) = box36647_14_gram722_run8 := by decide +kernel

private def box36647_14_gram722_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram722_run8.bind (run row36647Orientation.signs 2 0x40854075))).map Grid.toRows)
private def box36647_14_gram722_run16 : Option (Grid 11) := box36647_14_gram722_run16Rows.map Grid.ofRows
private theorem box36647_14_gram722_run16_eq : (box36647_14_gram722_run8.bind (run row36647Orientation.signs 2 0x40854075)) = box36647_14_gram722_run16 := by decide +kernel

private theorem box36647_14_gram722_run : box36647_14_gram720_right.bind (run row36647Orientation.signs 18 0x40854075508470838073874270614051804185a981a985a642a674957195986495646154) = box36647_14_gram722_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x40854075508470838073874270614051804185a981a985a642a674957195986495646154 box36647_14_gram722_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x40854075508470838073874270614051804185a9 box36647_14_gram722_run8_eq (box36647_14_gram722_run16_eq))

def box36647_14_gram722 : Tree 11 := .close 18 0x40854075508470838073874270614051804185a981a985a642a674957195986495646154
private theorem box36647_14_gram722_checked : box36647_14_gram722.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram720_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram722_run (by decide +kernel)

def box36647_14_gram720 : Tree 11 := .split 22 0x60525061405172a56052a7917691a961502186a4765491547154215442a67495a465a1659564825461544251 4 6 (-194501557241806) box36647_14_gram721 box36647_14_gram722
private theorem box36647_14_gram720_checked : box36647_14_gram720.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram716_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram720_run box36647_14_gram720_left_eq box36647_14_gram720_right_eq box36647_14_gram721_checked box36647_14_gram722_checked

def box36647_14_gram716 : Tree 11 := .split 6 0x81a6a265a165716561546152 4 5 (58890198315322) box36647_14_gram717 box36647_14_gram720
private theorem box36647_14_gram716_checked : box36647_14_gram716.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram715_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram716_run box36647_14_gram716_left_eq box36647_14_gram716_right_eq box36647_14_gram717_checked box36647_14_gram720_checked

private def box36647_14_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram715_right.bind (run row36647Orientation.signs 5 0x905185a6a26595646152))).map Grid.toRows)
private def box36647_14_gram723_run0 : Option (Grid 11) := box36647_14_gram723_run0Rows.map Grid.ofRows
private theorem box36647_14_gram723_run0_eq : (box36647_14_gram715_right.bind (run row36647Orientation.signs 5 0x905185a6a26595646152)) = box36647_14_gram723_run0 := by decide +kernel

private theorem box36647_14_gram723_run : box36647_14_gram715_right.bind (run row36647Orientation.signs 5 0x905185a6a26595646152) = box36647_14_gram723_run0 :=
  box36647_14_gram723_run0_eq

private def box36647_14_gram723_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram723_run0 0 0 4 5 (58890198315322) false).map Grid.toRows)
private def box36647_14_gram723_left : Option (Grid 11) := box36647_14_gram723_leftRows.map Grid.ofRows
private theorem box36647_14_gram723_left_eq : splitChild? row36647Orientation.signs box36647_14_gram723_run0 0 0 4 5 (58890198315322) false = box36647_14_gram723_left := by decide +kernel

private def box36647_14_gram723_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram723_run0 0 0 4 5 (58890198315322) true).map Grid.toRows)
private def box36647_14_gram723_right : Option (Grid 11) := box36647_14_gram723_rightRows.map Grid.ofRows
private theorem box36647_14_gram723_right_eq : splitChild? row36647Orientation.signs box36647_14_gram723_run0 0 0 4 5 (58890198315322) true = box36647_14_gram723_right := by decide +kernel

private def box36647_14_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram723_left.bind (run row36647Orientation.signs 8 0x6052a96150614051502181a991542154a96142a6a465a1659564985463548254915461544251))).map Grid.toRows)
private def box36647_14_gram724_run0 : Option (Grid 11) := box36647_14_gram724_run0Rows.map Grid.ofRows
private theorem box36647_14_gram724_run0_eq : (box36647_14_gram723_left.bind (run row36647Orientation.signs 8 0x6052a96150614051502181a991542154a96142a6a465a1659564985463548254915461544251)) = box36647_14_gram724_run0 := by decide +kernel

private def box36647_14_gram724_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram724_run0.bind (run row36647Orientation.signs 8 0x6052a96150614051502181a991542154a96142a6a465))).map Grid.toRows)
private def box36647_14_gram724_run8 : Option (Grid 11) := box36647_14_gram724_run8Rows.map Grid.ofRows
private theorem box36647_14_gram724_run8_eq : (box36647_14_gram724_run0.bind (run row36647Orientation.signs 8 0x6052a96150614051502181a991542154a96142a6a465)) = box36647_14_gram724_run8 := by decide +kernel

private def box36647_14_gram724_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram724_run8.bind (run row36647Orientation.signs 3 0x6052a9615061))).map Grid.toRows)
private def box36647_14_gram724_run16 : Option (Grid 11) := box36647_14_gram724_run16Rows.map Grid.ofRows
private theorem box36647_14_gram724_run16_eq : (box36647_14_gram724_run8.bind (run row36647Orientation.signs 3 0x6052a9615061)) = box36647_14_gram724_run16 := by decide +kernel

private theorem box36647_14_gram724_run : box36647_14_gram723_left.bind (run row36647Orientation.signs 19 0x6052a96150614051502181a991542154a96142a6a465a1659564985463548254915461544251) = box36647_14_gram724_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x6052a96150614051502181a991542154a96142a6a465a1659564985463548254915461544251 box36647_14_gram724_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x6052a96150614051502181a991542154a96142a6a465 box36647_14_gram724_run8_eq (box36647_14_gram724_run16_eq))

private def box36647_14_gram724_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram724_run16 0 0 4 6 (-194501557241806) false).map Grid.toRows)
private def box36647_14_gram724_left : Option (Grid 11) := box36647_14_gram724_leftRows.map Grid.ofRows
private theorem box36647_14_gram724_left_eq : splitChild? row36647Orientation.signs box36647_14_gram724_run16 0 0 4 6 (-194501557241806) false = box36647_14_gram724_left := by decide +kernel

private def box36647_14_gram724_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram724_run16 0 0 4 6 (-194501557241806) true).map Grid.toRows)
private def box36647_14_gram724_right : Option (Grid 11) := box36647_14_gram724_rightRows.map Grid.ofRows
private theorem box36647_14_gram724_right_eq : splitChild? row36647Orientation.signs box36647_14_gram724_run16 0 0 4 6 (-194501557241806) true = box36647_14_gram724_right := by decide +kernel

private def box36647_14_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram724_left.bind (run row36647Orientation.signs 8 0xa120a0989854807390a1a96170618041a02185a998548754765491548154715421546052a961a061506185a942a67495a465746595646154))).map Grid.toRows)
private def box36647_14_gram725_run0 : Option (Grid 11) := box36647_14_gram725_run0Rows.map Grid.ofRows
private theorem box36647_14_gram725_run0_eq : (box36647_14_gram724_left.bind (run row36647Orientation.signs 8 0xa120a0989854807390a1a96170618041a02185a998548754765491548154715421546052a961a061506185a942a67495a465746595646154)) = box36647_14_gram725_run0 := by decide +kernel

private def box36647_14_gram725_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram725_run0.bind (run row36647Orientation.signs 8 0xa120a0989854807390a1a96170618041a02185a998548754765491548154715421546052a961a061))).map Grid.toRows)
private def box36647_14_gram725_run8 : Option (Grid 11) := box36647_14_gram725_run8Rows.map Grid.ofRows
private theorem box36647_14_gram725_run8_eq : (box36647_14_gram725_run0.bind (run row36647Orientation.signs 8 0xa120a0989854807390a1a96170618041a02185a998548754765491548154715421546052a961a061)) = box36647_14_gram725_run8 := by decide +kernel

private def box36647_14_gram725_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram725_run8.bind (run row36647Orientation.signs 8 0xa120a0989854807390a1a96170618041a02185a998548754))).map Grid.toRows)
private def box36647_14_gram725_run16 : Option (Grid 11) := box36647_14_gram725_run16Rows.map Grid.ofRows
private theorem box36647_14_gram725_run16_eq : (box36647_14_gram725_run8.bind (run row36647Orientation.signs 8 0xa120a0989854807390a1a96170618041a02185a998548754)) = box36647_14_gram725_run16 := by decide +kernel

private def box36647_14_gram725_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram725_run16.bind (run row36647Orientation.signs 4 0xa120a09898548073))).map Grid.toRows)
private def box36647_14_gram725_run24 : Option (Grid 11) := box36647_14_gram725_run24Rows.map Grid.ofRows
private theorem box36647_14_gram725_run24_eq : (box36647_14_gram725_run16.bind (run row36647Orientation.signs 4 0xa120a09898548073)) = box36647_14_gram725_run24 := by decide +kernel

private theorem box36647_14_gram725_run : box36647_14_gram724_left.bind (run row36647Orientation.signs 28 0xa120a0989854807390a1a96170618041a02185a998548754765491548154715421546052a961a061506185a942a67495a465746595646154) = box36647_14_gram725_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0xa120a0989854807390a1a96170618041a02185a998548754765491548154715421546052a961a061506185a942a67495a465746595646154 box36647_14_gram725_run0_eq (run_from_eq row36647Orientation.signs 8 12 0xa120a0989854807390a1a96170618041a02185a998548754765491548154715421546052a961a061 box36647_14_gram725_run8_eq (run_from_eq row36647Orientation.signs 8 4 0xa120a0989854807390a1a96170618041a02185a998548754 box36647_14_gram725_run16_eq (box36647_14_gram725_run24_eq)))

def box36647_14_gram725 : Tree 11 := .close 28 0xa120a0989854807390a1a96170618041a02185a998548754765491548154715421546052a961a061506185a942a67495a465746595646154
private theorem box36647_14_gram725_checked : box36647_14_gram725.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram724_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram725_run (by decide +kernel)

private def box36647_14_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram724_right.bind (run row36647Orientation.signs 8 0xa0838073a34270618041a021327043a8875476548154715421547083a45260528742a342a361706150617651405180415021312085a943a842a674957195a465a165216595646154))).map Grid.toRows)
private def box36647_14_gram726_run0 : Option (Grid 11) := box36647_14_gram726_run0Rows.map Grid.ofRows
private theorem box36647_14_gram726_run0_eq : (box36647_14_gram724_right.bind (run row36647Orientation.signs 8 0xa0838073a34270618041a021327043a8875476548154715421547083a45260528742a342a361706150617651405180415021312085a943a842a674957195a465a165216595646154)) = box36647_14_gram726_run0 := by decide +kernel

private def box36647_14_gram726_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram726_run0.bind (run row36647Orientation.signs 8 0xa0838073a34270618041a021327043a8875476548154715421547083a45260528742a342a361706150617651405180415021312085a943a8))).map Grid.toRows)
private def box36647_14_gram726_run8 : Option (Grid 11) := box36647_14_gram726_run8Rows.map Grid.ofRows
private theorem box36647_14_gram726_run8_eq : (box36647_14_gram726_run0.bind (run row36647Orientation.signs 8 0xa0838073a34270618041a021327043a8875476548154715421547083a45260528742a342a361706150617651405180415021312085a943a8)) = box36647_14_gram726_run8 := by decide +kernel

private def box36647_14_gram726_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram726_run8.bind (run row36647Orientation.signs 8 0xa0838073a34270618041a021327043a8875476548154715421547083a45260528742a342a3617061))).map Grid.toRows)
private def box36647_14_gram726_run16 : Option (Grid 11) := box36647_14_gram726_run16Rows.map Grid.ofRows
private theorem box36647_14_gram726_run16_eq : (box36647_14_gram726_run8.bind (run row36647Orientation.signs 8 0xa0838073a34270618041a021327043a8875476548154715421547083a45260528742a342a3617061)) = box36647_14_gram726_run16 := by decide +kernel

private def box36647_14_gram726_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram726_run16.bind (run row36647Orientation.signs 8 0xa0838073a34270618041a021327043a88754765481547154))).map Grid.toRows)
private def box36647_14_gram726_run24 : Option (Grid 11) := box36647_14_gram726_run24Rows.map Grid.ofRows
private theorem box36647_14_gram726_run24_eq : (box36647_14_gram726_run16.bind (run row36647Orientation.signs 8 0xa0838073a34270618041a021327043a88754765481547154)) = box36647_14_gram726_run24 := by decide +kernel

private def box36647_14_gram726_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram726_run24.bind (run row36647Orientation.signs 4 0xa0838073a3427061))).map Grid.toRows)
private def box36647_14_gram726_run32 : Option (Grid 11) := box36647_14_gram726_run32Rows.map Grid.ofRows
private theorem box36647_14_gram726_run32_eq : (box36647_14_gram726_run24.bind (run row36647Orientation.signs 4 0xa0838073a3427061)) = box36647_14_gram726_run32 := by decide +kernel

private theorem box36647_14_gram726_run : box36647_14_gram724_right.bind (run row36647Orientation.signs 36 0xa0838073a34270618041a021327043a8875476548154715421547083a45260528742a342a361706150617651405180415021312085a943a842a674957195a465a165216595646154) = box36647_14_gram726_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0xa0838073a34270618041a021327043a8875476548154715421547083a45260528742a342a361706150617651405180415021312085a943a842a674957195a465a165216595646154 box36647_14_gram726_run0_eq (run_from_eq row36647Orientation.signs 8 20 0xa0838073a34270618041a021327043a8875476548154715421547083a45260528742a342a361706150617651405180415021312085a943a8 box36647_14_gram726_run8_eq (run_from_eq row36647Orientation.signs 8 12 0xa0838073a34270618041a021327043a8875476548154715421547083a45260528742a342a3617061 box36647_14_gram726_run16_eq (run_from_eq row36647Orientation.signs 8 4 0xa0838073a34270618041a021327043a88754765481547154 box36647_14_gram726_run24_eq (box36647_14_gram726_run32_eq))))

def box36647_14_gram726 : Tree 11 := .close 36 0xa0838073a34270618041a021327043a8875476548154715421547083a45260528742a342a361706150617651405180415021312085a943a842a674957195a465a165216595646154
private theorem box36647_14_gram726_checked : box36647_14_gram726.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram724_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram726_run (by decide +kernel)

def box36647_14_gram724 : Tree 11 := .split 19 0x6052a96150614051502181a991542154a96142a6a465a1659564985463548254915461544251 4 6 (-194501557241806) box36647_14_gram725 box36647_14_gram726
private theorem box36647_14_gram724_checked : box36647_14_gram724.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram723_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram724_run box36647_14_gram724_left_eq box36647_14_gram724_right_eq box36647_14_gram725_checked box36647_14_gram726_checked

private def box36647_14_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram723_right.bind (run row36647Orientation.signs 8 0xa3618041312098548154327085a9985470626052a96150614051502185a981a991542154a96142a6a465a16595646354915461544251))).map Grid.toRows)
private def box36647_14_gram727_run0 : Option (Grid 11) := box36647_14_gram727_run0Rows.map Grid.ofRows
private theorem box36647_14_gram727_run0_eq : (box36647_14_gram723_right.bind (run row36647Orientation.signs 8 0xa3618041312098548154327085a9985470626052a96150614051502185a981a991542154a96142a6a465a16595646354915461544251)) = box36647_14_gram727_run0 := by decide +kernel

private def box36647_14_gram727_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram727_run0.bind (run row36647Orientation.signs 8 0xa3618041312098548154327085a9985470626052a96150614051502185a981a991542154a961))).map Grid.toRows)
private def box36647_14_gram727_run8 : Option (Grid 11) := box36647_14_gram727_run8Rows.map Grid.ofRows
private theorem box36647_14_gram727_run8_eq : (box36647_14_gram727_run0.bind (run row36647Orientation.signs 8 0xa3618041312098548154327085a9985470626052a96150614051502185a981a991542154a961)) = box36647_14_gram727_run8 := by decide +kernel

private def box36647_14_gram727_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram727_run8.bind (run row36647Orientation.signs 8 0xa3618041312098548154327085a9985470626052a961))).map Grid.toRows)
private def box36647_14_gram727_run16 : Option (Grid 11) := box36647_14_gram727_run16Rows.map Grid.ofRows
private theorem box36647_14_gram727_run16_eq : (box36647_14_gram727_run8.bind (run row36647Orientation.signs 8 0xa3618041312098548154327085a9985470626052a961)) = box36647_14_gram727_run16 := by decide +kernel

private def box36647_14_gram727_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram727_run16.bind (run row36647Orientation.signs 3 0xa36180413120))).map Grid.toRows)
private def box36647_14_gram727_run24 : Option (Grid 11) := box36647_14_gram727_run24Rows.map Grid.ofRows
private theorem box36647_14_gram727_run24_eq : (box36647_14_gram727_run16.bind (run row36647Orientation.signs 3 0xa36180413120)) = box36647_14_gram727_run24 := by decide +kernel

private theorem box36647_14_gram727_run : box36647_14_gram723_right.bind (run row36647Orientation.signs 27 0xa3618041312098548154327085a9985470626052a96150614051502185a981a991542154a96142a6a465a16595646354915461544251) = box36647_14_gram727_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0xa3618041312098548154327085a9985470626052a96150614051502185a981a991542154a96142a6a465a16595646354915461544251 box36647_14_gram727_run0_eq (run_from_eq row36647Orientation.signs 8 11 0xa3618041312098548154327085a9985470626052a96150614051502185a981a991542154a961 box36647_14_gram727_run8_eq (run_from_eq row36647Orientation.signs 8 3 0xa3618041312098548154327085a9985470626052a961 box36647_14_gram727_run16_eq (box36647_14_gram727_run24_eq)))

private def box36647_14_gram727_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram727_run24 0 0 4 6 (-194501557241806) false).map Grid.toRows)
private def box36647_14_gram727_left : Option (Grid 11) := box36647_14_gram727_leftRows.map Grid.ofRows
private theorem box36647_14_gram727_left_eq : splitChild? row36647Orientation.signs box36647_14_gram727_run24 0 0 4 6 (-194501557241806) false = box36647_14_gram727_left := by decide +kernel

private def box36647_14_gram727_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram727_run24 0 0 4 6 (-194501557241806) true).map Grid.toRows)
private def box36647_14_gram727_right : Option (Grid 11) := box36647_14_gram727_rightRows.map Grid.ofRows
private theorem box36647_14_gram727_right_eq : splitChild? row36647Orientation.signs box36647_14_gram727_run24 0 0 4 6 (-194501557241806) true = box36647_14_gram727_right := by decide +kernel

private def box36647_14_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram727_left.bind (run row36647Orientation.signs 8 0x321031979354325471549372745131603240712063a843a85397927672a5408586547083a342a79176914081a961706180415021327085a993a843a8985487547654915481547154215470836052a342a961506185a943a842a687957495a4657465a16595646154))).map Grid.toRows)
private def box36647_14_gram728_run0 : Option (Grid 11) := box36647_14_gram728_run0Rows.map Grid.ofRows
private theorem box36647_14_gram728_run0_eq : (box36647_14_gram727_left.bind (run row36647Orientation.signs 8 0x321031979354325471549372745131603240712063a843a85397927672a5408586547083a342a79176914081a961706180415021327085a993a843a8985487547654915481547154215470836052a342a961506185a943a842a687957495a4657465a16595646154)) = box36647_14_gram728_run0 := by decide +kernel

private def box36647_14_gram728_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram728_run0.bind (run row36647Orientation.signs 8 0x321031979354325471549372745131603240712063a843a85397927672a5408586547083a342a79176914081a961706180415021327085a993a843a8985487547654915481547154215470836052a342a961506185a943a8))).map Grid.toRows)
private def box36647_14_gram728_run8 : Option (Grid 11) := box36647_14_gram728_run8Rows.map Grid.ofRows
private theorem box36647_14_gram728_run8_eq : (box36647_14_gram728_run0.bind (run row36647Orientation.signs 8 0x321031979354325471549372745131603240712063a843a85397927672a5408586547083a342a79176914081a961706180415021327085a993a843a8985487547654915481547154215470836052a342a961506185a943a8)) = box36647_14_gram728_run8 := by decide +kernel

private def box36647_14_gram728_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram728_run8.bind (run row36647Orientation.signs 8 0x321031979354325471549372745131603240712063a843a85397927672a5408586547083a342a79176914081a961706180415021327085a993a843a8985487547654915481547154))).map Grid.toRows)
private def box36647_14_gram728_run16 : Option (Grid 11) := box36647_14_gram728_run16Rows.map Grid.ofRows
private theorem box36647_14_gram728_run16_eq : (box36647_14_gram728_run8.bind (run row36647Orientation.signs 8 0x321031979354325471549372745131603240712063a843a85397927672a5408586547083a342a79176914081a961706180415021327085a993a843a8985487547654915481547154)) = box36647_14_gram728_run16 := by decide +kernel

private def box36647_14_gram728_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram728_run16.bind (run row36647Orientation.signs 8 0x321031979354325471549372745131603240712063a843a85397927672a5408586547083a342a79176914081a961706180415021327085a9))).map Grid.toRows)
private def box36647_14_gram728_run24 : Option (Grid 11) := box36647_14_gram728_run24Rows.map Grid.ofRows
private theorem box36647_14_gram728_run24_eq : (box36647_14_gram728_run16.bind (run row36647Orientation.signs 8 0x321031979354325471549372745131603240712063a843a85397927672a5408586547083a342a79176914081a961706180415021327085a9)) = box36647_14_gram728_run24 := by decide +kernel

private def box36647_14_gram728_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram728_run24.bind (run row36647Orientation.signs 8 0x321031979354325471549372745131603240712063a843a85397927672a5408586547083a342a791))).map Grid.toRows)
private def box36647_14_gram728_run32 : Option (Grid 11) := box36647_14_gram728_run32Rows.map Grid.ofRows
private theorem box36647_14_gram728_run32_eq : (box36647_14_gram728_run24.bind (run row36647Orientation.signs 8 0x321031979354325471549372745131603240712063a843a85397927672a5408586547083a342a791)) = box36647_14_gram728_run32 := by decide +kernel

private def box36647_14_gram728_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram728_run32.bind (run row36647Orientation.signs 8 0x321031979354325471549372745131603240712063a843a8))).map Grid.toRows)
private def box36647_14_gram728_run40 : Option (Grid 11) := box36647_14_gram728_run40Rows.map Grid.ofRows
private theorem box36647_14_gram728_run40_eq : (box36647_14_gram728_run32.bind (run row36647Orientation.signs 8 0x321031979354325471549372745131603240712063a843a8)) = box36647_14_gram728_run40 := by decide +kernel

private def box36647_14_gram728_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram728_run40.bind (run row36647Orientation.signs 4 0x3210319793543254))).map Grid.toRows)
private def box36647_14_gram728_run48 : Option (Grid 11) := box36647_14_gram728_run48Rows.map Grid.ofRows
private theorem box36647_14_gram728_run48_eq : (box36647_14_gram728_run40.bind (run row36647Orientation.signs 4 0x3210319793543254)) = box36647_14_gram728_run48 := by decide +kernel

private theorem box36647_14_gram728_run : box36647_14_gram727_left.bind (run row36647Orientation.signs 52 0x321031979354325471549372745131603240712063a843a85397927672a5408586547083a342a79176914081a961706180415021327085a993a843a8985487547654915481547154215470836052a342a961506185a943a842a687957495a4657465a16595646154) = box36647_14_gram728_run48 :=
  run_from_eq row36647Orientation.signs 8 44 0x321031979354325471549372745131603240712063a843a85397927672a5408586547083a342a79176914081a961706180415021327085a993a843a8985487547654915481547154215470836052a342a961506185a943a842a687957495a4657465a16595646154 box36647_14_gram728_run0_eq (run_from_eq row36647Orientation.signs 8 36 0x321031979354325471549372745131603240712063a843a85397927672a5408586547083a342a79176914081a961706180415021327085a993a843a8985487547654915481547154215470836052a342a961506185a943a8 box36647_14_gram728_run8_eq (run_from_eq row36647Orientation.signs 8 28 0x321031979354325471549372745131603240712063a843a85397927672a5408586547083a342a79176914081a961706180415021327085a993a843a8985487547654915481547154 box36647_14_gram728_run16_eq (run_from_eq row36647Orientation.signs 8 20 0x321031979354325471549372745131603240712063a843a85397927672a5408586547083a342a79176914081a961706180415021327085a9 box36647_14_gram728_run24_eq (run_from_eq row36647Orientation.signs 8 12 0x321031979354325471549372745131603240712063a843a85397927672a5408586547083a342a791 box36647_14_gram728_run32_eq (run_from_eq row36647Orientation.signs 8 4 0x321031979354325471549372745131603240712063a843a8 box36647_14_gram728_run40_eq (box36647_14_gram728_run48_eq))))))

def box36647_14_gram728 : Tree 11 := .close 52 0x321031979354325471549372745131603240712063a843a85397927672a5408586547083a342a79176914081a961706180415021327085a993a843a8985487547654915481547154215470836052a342a961506185a943a842a687957495a4657465a16595646154
private theorem box36647_14_gram728_checked : box36647_14_gram728.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram727_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram728_run (by decide +kernel)

private def box36647_14_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram727_right.bind (run row36647Orientation.signs 8 0x50848054807340817061405150218754765481547154215485a942a67495a46595646154))).map Grid.toRows)
private def box36647_14_gram729_run0 : Option (Grid 11) := box36647_14_gram729_run0Rows.map Grid.ofRows
private theorem box36647_14_gram729_run0_eq : (box36647_14_gram727_right.bind (run row36647Orientation.signs 8 0x50848054807340817061405150218754765481547154215485a942a67495a46595646154)) = box36647_14_gram729_run0 := by decide +kernel

private def box36647_14_gram729_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram729_run0.bind (run row36647Orientation.signs 8 0x5084805480734081706140515021875476548154))).map Grid.toRows)
private def box36647_14_gram729_run8 : Option (Grid 11) := box36647_14_gram729_run8Rows.map Grid.ofRows
private theorem box36647_14_gram729_run8_eq : (box36647_14_gram729_run0.bind (run row36647Orientation.signs 8 0x5084805480734081706140515021875476548154)) = box36647_14_gram729_run8 := by decide +kernel

private def box36647_14_gram729_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram729_run8.bind (run row36647Orientation.signs 2 0x50848054))).map Grid.toRows)
private def box36647_14_gram729_run16 : Option (Grid 11) := box36647_14_gram729_run16Rows.map Grid.ofRows
private theorem box36647_14_gram729_run16_eq : (box36647_14_gram729_run8.bind (run row36647Orientation.signs 2 0x50848054)) = box36647_14_gram729_run16 := by decide +kernel

private theorem box36647_14_gram729_run : box36647_14_gram727_right.bind (run row36647Orientation.signs 18 0x50848054807340817061405150218754765481547154215485a942a67495a46595646154) = box36647_14_gram729_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x50848054807340817061405150218754765481547154215485a942a67495a46595646154 box36647_14_gram729_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x5084805480734081706140515021875476548154 box36647_14_gram729_run8_eq (box36647_14_gram729_run16_eq))

def box36647_14_gram729 : Tree 11 := .close 18 0x50848054807340817061405150218754765481547154215485a942a67495a46595646154
private theorem box36647_14_gram729_checked : box36647_14_gram729.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram727_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram729_run (by decide +kernel)

def box36647_14_gram727 : Tree 11 := .split 27 0xa3618041312098548154327085a9985470626052a96150614051502185a981a991542154a96142a6a465a16595646354915461544251 4 6 (-194501557241806) box36647_14_gram728 box36647_14_gram729
private theorem box36647_14_gram727_checked : box36647_14_gram727.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram723_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram727_run box36647_14_gram727_left_eq box36647_14_gram727_right_eq box36647_14_gram728_checked box36647_14_gram729_checked

def box36647_14_gram723 : Tree 11 := .split 5 0x905185a6a26595646152 4 5 (58890198315322) box36647_14_gram724 box36647_14_gram727
private theorem box36647_14_gram723_checked : box36647_14_gram723.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram715_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram723_run box36647_14_gram723_left_eq box36647_14_gram723_right_eq box36647_14_gram724_checked box36647_14_gram727_checked

def box36647_14_gram715 : Tree 11 := .split 9 0xa0525061615221a661949864915486949564 5 6 (114367572421611) box36647_14_gram716 box36647_14_gram723
private theorem box36647_14_gram715_checked : box36647_14_gram715.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram714_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram715_run box36647_14_gram715_left_eq box36647_14_gram715_right_eq box36647_14_gram716_checked box36647_14_gram723_checked

private def box36647_14_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram714_right.bind (run row36647Orientation.signs 8 0xa45242a6a452425142a6825491542154a452425142a621a6a46561949564))).map Grid.toRows)
private def box36647_14_gram730_run0 : Option (Grid 11) := box36647_14_gram730_run0Rows.map Grid.ofRows
private theorem box36647_14_gram730_run0_eq : (box36647_14_gram714_right.bind (run row36647Orientation.signs 8 0xa45242a6a452425142a6825491542154a452425142a621a6a46561949564)) = box36647_14_gram730_run0 := by decide +kernel

private def box36647_14_gram730_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram730_run0.bind (run row36647Orientation.signs 7 0xa45242a6a452425142a682549154))).map Grid.toRows)
private def box36647_14_gram730_run8 : Option (Grid 11) := box36647_14_gram730_run8Rows.map Grid.ofRows
private theorem box36647_14_gram730_run8_eq : (box36647_14_gram730_run0.bind (run row36647Orientation.signs 7 0xa45242a6a452425142a682549154)) = box36647_14_gram730_run8 := by decide +kernel

private theorem box36647_14_gram730_run : box36647_14_gram714_right.bind (run row36647Orientation.signs 15 0xa45242a6a452425142a6825491542154a452425142a621a6a46561949564) = box36647_14_gram730_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0xa45242a6a452425142a6825491542154a452425142a621a6a46561949564 box36647_14_gram730_run0_eq (box36647_14_gram730_run8_eq)

private def box36647_14_gram730_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram730_run8 0 0 5 6 (114367572421611) false).map Grid.toRows)
private def box36647_14_gram730_left : Option (Grid 11) := box36647_14_gram730_leftRows.map Grid.ofRows
private theorem box36647_14_gram730_left_eq : splitChild? row36647Orientation.signs box36647_14_gram730_run8 0 0 5 6 (114367572421611) false = box36647_14_gram730_left := by decide +kernel

private def box36647_14_gram730_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram730_run8 0 0 5 6 (114367572421611) true).map Grid.toRows)
private def box36647_14_gram730_right : Option (Grid 11) := box36647_14_gram730_rightRows.map Grid.ofRows
private theorem box36647_14_gram730_right_eq : splitChild? row36647Orientation.signs box36647_14_gram730_run8 0 0 5 6 (114367572421611) true = box36647_14_gram730_right := by decide +kernel

private def box36647_14_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram730_left.bind (run row36647Orientation.signs 8 0x213032543154215443a85397a452a3429342327043a892a642a692547083a4528742a3428041327081a943a842a698a482a47254a4527042a9614051502142a67495a465a265a1652165956461546152))).map Grid.toRows)
private def box36647_14_gram731_run0 : Option (Grid 11) := box36647_14_gram731_run0Rows.map Grid.ofRows
private theorem box36647_14_gram731_run0_eq : (box36647_14_gram730_left.bind (run row36647Orientation.signs 8 0x213032543154215443a85397a452a3429342327043a892a642a692547083a4528742a3428041327081a943a842a698a482a47254a4527042a9614051502142a67495a465a265a1652165956461546152)) = box36647_14_gram731_run0 := by decide +kernel

private def box36647_14_gram731_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram731_run0.bind (run row36647Orientation.signs 8 0x213032543154215443a85397a452a3429342327043a892a642a692547083a4528742a3428041327081a943a842a698a482a47254a4527042a9614051502142a6))).map Grid.toRows)
private def box36647_14_gram731_run8 : Option (Grid 11) := box36647_14_gram731_run8Rows.map Grid.ofRows
private theorem box36647_14_gram731_run8_eq : (box36647_14_gram731_run0.bind (run row36647Orientation.signs 8 0x213032543154215443a85397a452a3429342327043a892a642a692547083a4528742a3428041327081a943a842a698a482a47254a4527042a9614051502142a6)) = box36647_14_gram731_run8 := by decide +kernel

private def box36647_14_gram731_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram731_run8.bind (run row36647Orientation.signs 8 0x213032543154215443a85397a452a3429342327043a892a642a692547083a4528742a3428041327081a943a842a698a4))).map Grid.toRows)
private def box36647_14_gram731_run16 : Option (Grid 11) := box36647_14_gram731_run16Rows.map Grid.ofRows
private theorem box36647_14_gram731_run16_eq : (box36647_14_gram731_run8.bind (run row36647Orientation.signs 8 0x213032543154215443a85397a452a3429342327043a892a642a692547083a4528742a3428041327081a943a842a698a4)) = box36647_14_gram731_run16 := by decide +kernel

private def box36647_14_gram731_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram731_run16.bind (run row36647Orientation.signs 8 0x213032543154215443a85397a452a3429342327043a892a642a692547083a452))).map Grid.toRows)
private def box36647_14_gram731_run24 : Option (Grid 11) := box36647_14_gram731_run24Rows.map Grid.ofRows
private theorem box36647_14_gram731_run24_eq : (box36647_14_gram731_run16.bind (run row36647Orientation.signs 8 0x213032543154215443a85397a452a3429342327043a892a642a692547083a452)) = box36647_14_gram731_run24 := by decide +kernel

private def box36647_14_gram731_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram731_run24.bind (run row36647Orientation.signs 8 0x213032543154215443a85397a452a342))).map Grid.toRows)
private def box36647_14_gram731_run32 : Option (Grid 11) := box36647_14_gram731_run32Rows.map Grid.ofRows
private theorem box36647_14_gram731_run32_eq : (box36647_14_gram731_run24.bind (run row36647Orientation.signs 8 0x213032543154215443a85397a452a342)) = box36647_14_gram731_run32 := by decide +kernel

private theorem box36647_14_gram731_run : box36647_14_gram730_left.bind (run row36647Orientation.signs 40 0x213032543154215443a85397a452a3429342327043a892a642a692547083a4528742a3428041327081a943a842a698a482a47254a4527042a9614051502142a67495a465a265a1652165956461546152) = box36647_14_gram731_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0x213032543154215443a85397a452a3429342327043a892a642a692547083a4528742a3428041327081a943a842a698a482a47254a4527042a9614051502142a67495a465a265a1652165956461546152 box36647_14_gram731_run0_eq (run_from_eq row36647Orientation.signs 8 24 0x213032543154215443a85397a452a3429342327043a892a642a692547083a4528742a3428041327081a943a842a698a482a47254a4527042a9614051502142a6 box36647_14_gram731_run8_eq (run_from_eq row36647Orientation.signs 8 16 0x213032543154215443a85397a452a3429342327043a892a642a692547083a4528742a3428041327081a943a842a698a4 box36647_14_gram731_run16_eq (run_from_eq row36647Orientation.signs 8 8 0x213032543154215443a85397a452a3429342327043a892a642a692547083a452 box36647_14_gram731_run24_eq (box36647_14_gram731_run32_eq))))

def box36647_14_gram731 : Tree 11 := .close 40 0x213032543154215443a85397a452a3429342327043a892a642a692547083a4528742a3428041327081a943a842a698a482a47254a4527042a9614051502142a67495a465a265a1652165956461546152
private theorem box36647_14_gram731_checked : box36647_14_gram731.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram730_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram731_run (by decide +kernel)

private def box36647_14_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram730_right.bind (run row36647Orientation.signs 8 0x502185a942a62154a45242a69864a9619154a45242a67495a465a265a16571659564615461528542))).map Grid.toRows)
private def box36647_14_gram732_run0 : Option (Grid 11) := box36647_14_gram732_run0Rows.map Grid.ofRows
private theorem box36647_14_gram732_run0_eq : (box36647_14_gram730_right.bind (run row36647Orientation.signs 8 0x502185a942a62154a45242a69864a9619154a45242a67495a465a265a16571659564615461528542)) = box36647_14_gram732_run0 := by decide +kernel

private def box36647_14_gram732_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram732_run0.bind (run row36647Orientation.signs 8 0x502185a942a62154a45242a69864a9619154a45242a67495))).map Grid.toRows)
private def box36647_14_gram732_run8 : Option (Grid 11) := box36647_14_gram732_run8Rows.map Grid.ofRows
private theorem box36647_14_gram732_run8_eq : (box36647_14_gram732_run0.bind (run row36647Orientation.signs 8 0x502185a942a62154a45242a69864a9619154a45242a67495)) = box36647_14_gram732_run8 := by decide +kernel

private def box36647_14_gram732_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram732_run8.bind (run row36647Orientation.signs 4 0x502185a942a62154))).map Grid.toRows)
private def box36647_14_gram732_run16 : Option (Grid 11) := box36647_14_gram732_run16Rows.map Grid.ofRows
private theorem box36647_14_gram732_run16_eq : (box36647_14_gram732_run8.bind (run row36647Orientation.signs 4 0x502185a942a62154)) = box36647_14_gram732_run16 := by decide +kernel

private theorem box36647_14_gram732_run : box36647_14_gram730_right.bind (run row36647Orientation.signs 20 0x502185a942a62154a45242a69864a9619154a45242a67495a465a265a16571659564615461528542) = box36647_14_gram732_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x502185a942a62154a45242a69864a9619154a45242a67495a465a265a16571659564615461528542 box36647_14_gram732_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x502185a942a62154a45242a69864a9619154a45242a67495 box36647_14_gram732_run8_eq (box36647_14_gram732_run16_eq))

private def box36647_14_gram732_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram732_run16 0 0 4 5 (58890198315322) false).map Grid.toRows)
private def box36647_14_gram732_left : Option (Grid 11) := box36647_14_gram732_leftRows.map Grid.ofRows
private theorem box36647_14_gram732_left_eq : splitChild? row36647Orientation.signs box36647_14_gram732_run16 0 0 4 5 (58890198315322) false = box36647_14_gram732_left := by decide +kernel

private def box36647_14_gram732_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram732_run16 0 0 4 5 (58890198315322) true).map Grid.toRows)
private def box36647_14_gram732_right : Option (Grid 11) := box36647_14_gram732_rightRows.map Grid.ofRows
private theorem box36647_14_gram732_right_eq : splitChild? row36647Orientation.signs box36647_14_gram732_run16 0 0 4 5 (58890198315322) true = box36647_14_gram732_right := by decide +kernel

private def box36647_14_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram732_left.bind (run row36647Orientation.signs 8 0x508480548073407287427061765140515021821085a981a942a67495956498547254915471542154805470837492a452645260528742a96140518041502185a982a981a942a67495a465a165956498549254825472549154815461542154645242514051))).map Grid.toRows)
private def box36647_14_gram733_run0 : Option (Grid 11) := box36647_14_gram733_run0Rows.map Grid.ofRows
private theorem box36647_14_gram733_run0_eq : (box36647_14_gram732_left.bind (run row36647Orientation.signs 8 0x508480548073407287427061765140515021821085a981a942a67495956498547254915471542154805470837492a452645260528742a96140518041502185a982a981a942a67495a465a165956498549254825472549154815461542154645242514051)) = box36647_14_gram733_run0 := by decide +kernel

private def box36647_14_gram733_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram733_run0.bind (run row36647Orientation.signs 8 0x508480548073407287427061765140515021821085a981a942a67495956498547254915471542154805470837492a452645260528742a96140518041502185a982a981a942a67495a465a1659564985492548254))).map Grid.toRows)
private def box36647_14_gram733_run8 : Option (Grid 11) := box36647_14_gram733_run8Rows.map Grid.ofRows
private theorem box36647_14_gram733_run8_eq : (box36647_14_gram733_run0.bind (run row36647Orientation.signs 8 0x508480548073407287427061765140515021821085a981a942a67495956498547254915471542154805470837492a452645260528742a96140518041502185a982a981a942a67495a465a1659564985492548254)) = box36647_14_gram733_run8 := by decide +kernel

private def box36647_14_gram733_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram733_run8.bind (run row36647Orientation.signs 8 0x508480548073407287427061765140515021821085a981a942a67495956498547254915471542154805470837492a452645260528742a96140518041502185a982a981a9))).map Grid.toRows)
private def box36647_14_gram733_run16 : Option (Grid 11) := box36647_14_gram733_run16Rows.map Grid.ofRows
private theorem box36647_14_gram733_run16_eq : (box36647_14_gram733_run8.bind (run row36647Orientation.signs 8 0x508480548073407287427061765140515021821085a981a942a67495956498547254915471542154805470837492a452645260528742a96140518041502185a982a981a9)) = box36647_14_gram733_run16 := by decide +kernel

private def box36647_14_gram733_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram733_run16.bind (run row36647Orientation.signs 8 0x508480548073407287427061765140515021821085a981a942a67495956498547254915471542154805470837492a45264526052))).map Grid.toRows)
private def box36647_14_gram733_run24 : Option (Grid 11) := box36647_14_gram733_run24Rows.map Grid.ofRows
private theorem box36647_14_gram733_run24_eq : (box36647_14_gram733_run16.bind (run row36647Orientation.signs 8 0x508480548073407287427061765140515021821085a981a942a67495956498547254915471542154805470837492a45264526052)) = box36647_14_gram733_run24 := by decide +kernel

private def box36647_14_gram733_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram733_run24.bind (run row36647Orientation.signs 8 0x508480548073407287427061765140515021821085a981a942a674959564985472549154))).map Grid.toRows)
private def box36647_14_gram733_run32 : Option (Grid 11) := box36647_14_gram733_run32Rows.map Grid.ofRows
private theorem box36647_14_gram733_run32_eq : (box36647_14_gram733_run24.bind (run row36647Orientation.signs 8 0x508480548073407287427061765140515021821085a981a942a674959564985472549154)) = box36647_14_gram733_run32 := by decide +kernel

private def box36647_14_gram733_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram733_run32.bind (run row36647Orientation.signs 8 0x5084805480734072874270617651405150218210))).map Grid.toRows)
private def box36647_14_gram733_run40 : Option (Grid 11) := box36647_14_gram733_run40Rows.map Grid.ofRows
private theorem box36647_14_gram733_run40_eq : (box36647_14_gram733_run32.bind (run row36647Orientation.signs 8 0x5084805480734072874270617651405150218210)) = box36647_14_gram733_run40 := by decide +kernel

private def box36647_14_gram733_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram733_run40.bind (run row36647Orientation.signs 2 0x50848054))).map Grid.toRows)
private def box36647_14_gram733_run48 : Option (Grid 11) := box36647_14_gram733_run48Rows.map Grid.ofRows
private theorem box36647_14_gram733_run48_eq : (box36647_14_gram733_run40.bind (run row36647Orientation.signs 2 0x50848054)) = box36647_14_gram733_run48 := by decide +kernel

private theorem box36647_14_gram733_run : box36647_14_gram732_left.bind (run row36647Orientation.signs 50 0x508480548073407287427061765140515021821085a981a942a67495956498547254915471542154805470837492a452645260528742a96140518041502185a982a981a942a67495a465a165956498549254825472549154815461542154645242514051) = box36647_14_gram733_run48 :=
  run_from_eq row36647Orientation.signs 8 42 0x508480548073407287427061765140515021821085a981a942a67495956498547254915471542154805470837492a452645260528742a96140518041502185a982a981a942a67495a465a165956498549254825472549154815461542154645242514051 box36647_14_gram733_run0_eq (run_from_eq row36647Orientation.signs 8 34 0x508480548073407287427061765140515021821085a981a942a67495956498547254915471542154805470837492a452645260528742a96140518041502185a982a981a942a67495a465a1659564985492548254 box36647_14_gram733_run8_eq (run_from_eq row36647Orientation.signs 8 26 0x508480548073407287427061765140515021821085a981a942a67495956498547254915471542154805470837492a452645260528742a96140518041502185a982a981a9 box36647_14_gram733_run16_eq (run_from_eq row36647Orientation.signs 8 18 0x508480548073407287427061765140515021821085a981a942a67495956498547254915471542154805470837492a45264526052 box36647_14_gram733_run24_eq (run_from_eq row36647Orientation.signs 8 10 0x508480548073407287427061765140515021821085a981a942a674959564985472549154 box36647_14_gram733_run32_eq (run_from_eq row36647Orientation.signs 8 2 0x5084805480734072874270617651405150218210 box36647_14_gram733_run40_eq (box36647_14_gram733_run48_eq))))))

def box36647_14_gram733 : Tree 11 := .close 50 0x508480548073407287427061765140515021821085a981a942a67495956498547254915471542154805470837492a452645260528742a96140518041502185a982a981a942a67495a465a165956498549254825472549154815461542154645242514051
private theorem box36647_14_gram733_checked : box36647_14_gram733.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram732_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram733_run (by decide +kernel)

private def box36647_14_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram732_right.bind (run row36647Orientation.signs 8 0x5084805480734072874270614051502185a942a67495956498547254715421547083a4526452605287427691a96176518041502185a981a942a674957195a465a1659564985482547254915461542154a4526452745142514051))).map Grid.toRows)
private def box36647_14_gram734_run0 : Option (Grid 11) := box36647_14_gram734_run0Rows.map Grid.ofRows
private theorem box36647_14_gram734_run0_eq : (box36647_14_gram732_right.bind (run row36647Orientation.signs 8 0x5084805480734072874270614051502185a942a67495956498547254715421547083a4526452605287427691a96176518041502185a981a942a674957195a465a1659564985482547254915461542154a4526452745142514051)) = box36647_14_gram734_run0 := by decide +kernel

private def box36647_14_gram734_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram734_run0.bind (run row36647Orientation.signs 8 0x5084805480734072874270614051502185a942a67495956498547254715421547083a4526452605287427691a96176518041502185a981a942a674957195a465a1659564985482547254))).map Grid.toRows)
private def box36647_14_gram734_run8 : Option (Grid 11) := box36647_14_gram734_run8Rows.map Grid.ofRows
private theorem box36647_14_gram734_run8_eq : (box36647_14_gram734_run0.bind (run row36647Orientation.signs 8 0x5084805480734072874270614051502185a942a67495956498547254715421547083a4526452605287427691a96176518041502185a981a942a674957195a465a1659564985482547254)) = box36647_14_gram734_run8 := by decide +kernel

private def box36647_14_gram734_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram734_run8.bind (run row36647Orientation.signs 8 0x5084805480734072874270614051502185a942a67495956498547254715421547083a4526452605287427691a96176518041502185a981a942a6))).map Grid.toRows)
private def box36647_14_gram734_run16 : Option (Grid 11) := box36647_14_gram734_run16Rows.map Grid.ofRows
private theorem box36647_14_gram734_run16_eq : (box36647_14_gram734_run8.bind (run row36647Orientation.signs 8 0x5084805480734072874270614051502185a942a67495956498547254715421547083a4526452605287427691a96176518041502185a981a942a6)) = box36647_14_gram734_run16 := by decide +kernel

private def box36647_14_gram734_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram734_run16.bind (run row36647Orientation.signs 8 0x5084805480734072874270614051502185a942a67495956498547254715421547083a452645260528742))).map Grid.toRows)
private def box36647_14_gram734_run24 : Option (Grid 11) := box36647_14_gram734_run24Rows.map Grid.ofRows
private theorem box36647_14_gram734_run24_eq : (box36647_14_gram734_run16.bind (run row36647Orientation.signs 8 0x5084805480734072874270614051502185a942a67495956498547254715421547083a452645260528742)) = box36647_14_gram734_run24 := by decide +kernel

private def box36647_14_gram734_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram734_run24.bind (run row36647Orientation.signs 8 0x5084805480734072874270614051502185a942a6749595649854))).map Grid.toRows)
private def box36647_14_gram734_run32 : Option (Grid 11) := box36647_14_gram734_run32Rows.map Grid.ofRows
private theorem box36647_14_gram734_run32_eq : (box36647_14_gram734_run24.bind (run row36647Orientation.signs 8 0x5084805480734072874270614051502185a942a6749595649854)) = box36647_14_gram734_run32 := by decide +kernel

private def box36647_14_gram734_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram734_run32.bind (run row36647Orientation.signs 5 0x50848054807340728742))).map Grid.toRows)
private def box36647_14_gram734_run40 : Option (Grid 11) := box36647_14_gram734_run40Rows.map Grid.ofRows
private theorem box36647_14_gram734_run40_eq : (box36647_14_gram734_run32.bind (run row36647Orientation.signs 5 0x50848054807340728742)) = box36647_14_gram734_run40 := by decide +kernel

private theorem box36647_14_gram734_run : box36647_14_gram732_right.bind (run row36647Orientation.signs 45 0x5084805480734072874270614051502185a942a67495956498547254715421547083a4526452605287427691a96176518041502185a981a942a674957195a465a1659564985482547254915461542154a4526452745142514051) = box36647_14_gram734_run40 :=
  run_from_eq row36647Orientation.signs 8 37 0x5084805480734072874270614051502185a942a67495956498547254715421547083a4526452605287427691a96176518041502185a981a942a674957195a465a1659564985482547254915461542154a4526452745142514051 box36647_14_gram734_run0_eq (run_from_eq row36647Orientation.signs 8 29 0x5084805480734072874270614051502185a942a67495956498547254715421547083a4526452605287427691a96176518041502185a981a942a674957195a465a1659564985482547254 box36647_14_gram734_run8_eq (run_from_eq row36647Orientation.signs 8 21 0x5084805480734072874270614051502185a942a67495956498547254715421547083a4526452605287427691a96176518041502185a981a942a6 box36647_14_gram734_run16_eq (run_from_eq row36647Orientation.signs 8 13 0x5084805480734072874270614051502185a942a67495956498547254715421547083a452645260528742 box36647_14_gram734_run24_eq (run_from_eq row36647Orientation.signs 8 5 0x5084805480734072874270614051502185a942a6749595649854 box36647_14_gram734_run32_eq (box36647_14_gram734_run40_eq)))))

def box36647_14_gram734 : Tree 11 := .close 45 0x5084805480734072874270614051502185a942a67495956498547254715421547083a4526452605287427691a96176518041502185a981a942a674957195a465a1659564985482547254915461542154a4526452745142514051
private theorem box36647_14_gram734_checked : box36647_14_gram734.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram732_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram734_run (by decide +kernel)

def box36647_14_gram732 : Tree 11 := .split 20 0x502185a942a62154a45242a69864a9619154a45242a67495a465a265a16571659564615461528542 4 5 (58890198315322) box36647_14_gram733 box36647_14_gram734
private theorem box36647_14_gram732_checked : box36647_14_gram732.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram730_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram732_run box36647_14_gram732_left_eq box36647_14_gram732_right_eq box36647_14_gram733_checked box36647_14_gram734_checked

def box36647_14_gram730 : Tree 11 := .split 15 0xa45242a6a452425142a6825491542154a452425142a621a6a46561949564 5 6 (114367572421611) box36647_14_gram731 box36647_14_gram732
private theorem box36647_14_gram730_checked : box36647_14_gram730.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram714_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram730_run box36647_14_gram730_left_eq box36647_14_gram730_right_eq box36647_14_gram731_checked box36647_14_gram732_checked

def box36647_14_gram714 : Tree 11 := .split 2 0x91549564 4 6 (-188337404563329) box36647_14_gram715 box36647_14_gram730
theorem box36647_14_gram714_checked : box36647_14_gram714.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram713_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram714_run box36647_14_gram714_left_eq box36647_14_gram714_right_eq box36647_14_gram715_checked box36647_14_gram730_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
