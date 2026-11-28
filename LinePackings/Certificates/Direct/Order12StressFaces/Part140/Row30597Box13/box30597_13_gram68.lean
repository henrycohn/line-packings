module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box13.Bounds

/-! # Gram checks for row 30597 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30597_13_gram68_run : box30597_13_gram67_left.bind (run row30597Orientation.signs 0 0x0) = box30597_13_gram67_left :=
  run_from_zero row30597Orientation.signs 0 box30597_13_gram67_left

private def box30597_13_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram67_left 0 0 1 2 (126430826010930) false).map Grid.toRows)
private def box30597_13_gram68_left : Option (Grid 12) := box30597_13_gram68_leftRows.map Grid.ofRows
private theorem box30597_13_gram68_left_eq : splitChild? row30597Orientation.signs box30597_13_gram67_left 0 0 1 2 (126430826010930) false = box30597_13_gram68_left := by decide +kernel

private def box30597_13_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram67_left 0 0 1 2 (126430826010930) true).map Grid.toRows)
private def box30597_13_gram68_right : Option (Grid 12) := box30597_13_gram68_rightRows.map Grid.ofRows
private theorem box30597_13_gram68_right_eq : splitChild? row30597Orientation.signs box30597_13_gram67_left 0 0 1 2 (126430826010930) true = box30597_13_gram68_right := by decide +kernel

private def box30597_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram68_left.bind (run row30597Orientation.signs 25 0xb361637063216350537073a89764a320532031204076647542755471a7513270a4b2b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_13_gram69_run0 : Option (Grid 12) := box30597_13_gram69_run0Rows.map Grid.ofRows
private theorem box30597_13_gram69_run0_eq : (box30597_13_gram68_left.bind (run row30597Orientation.signs 25 0xb361637063216350537073a89764a320532031204076647542755471a7513270a4b2b1a27152615270526052a251a0515021)) = box30597_13_gram69_run0 := by decide +kernel

private theorem box30597_13_gram69_run : box30597_13_gram68_left.bind (run row30597Orientation.signs 25 0xb361637063216350537073a89764a320532031204076647542755471a7513270a4b2b1a27152615270526052a251a0515021) = box30597_13_gram69_run0 :=
  box30597_13_gram69_run0_eq

private def box30597_13_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram69_run0 0 0 1 10 (184622469895535) false).map Grid.toRows)
private def box30597_13_gram69_left : Option (Grid 12) := box30597_13_gram69_leftRows.map Grid.ofRows
private theorem box30597_13_gram69_left_eq : splitChild? row30597Orientation.signs box30597_13_gram69_run0 0 0 1 10 (184622469895535) false = box30597_13_gram69_left := by decide +kernel

private def box30597_13_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram69_run0 0 0 1 10 (184622469895535) true).map Grid.toRows)
private def box30597_13_gram69_right : Option (Grid 12) := box30597_13_gram69_rightRows.map Grid.ofRows
private theorem box30597_13_gram69_right_eq : splitChild? row30597Orientation.signs box30597_13_gram69_run0 0 0 1 10 (184622469895535) true = box30597_13_gram69_right := by decide +kernel

private def box30597_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram69_left.bind (run row30597Orientation.signs 32 0x70a88063a76263b1a6b08670b1603160b093806363b1b3616370b160316073a890b7b093b1a263b1b361b261b061a37063707360316073a890b79043b1a263b1b761b261b061a32043b9b4a2b1a2b0a2a762a751a251a051a621a421))).map Grid.toRows)
private def box30597_13_gram70_run0 : Option (Grid 12) := box30597_13_gram70_run0Rows.map Grid.ofRows
private theorem box30597_13_gram70_run0_eq : (box30597_13_gram69_left.bind (run row30597Orientation.signs 32 0x70a88063a76263b1a6b08670b1603160b093806363b1b3616370b160316073a890b7b093b1a263b1b361b261b061a37063707360316073a890b79043b1a263b1b761b261b061a32043b9b4a2b1a2b0a2a762a751a251a051a621a421)) = box30597_13_gram70_run0 := by decide +kernel

private def box30597_13_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram70_run0.bind (run row30597Orientation.signs 14 0x70a88063a76263b1a6b08670b1603160b093806363b1b3616370b160))).map Grid.toRows)
private def box30597_13_gram70_run32 : Option (Grid 12) := box30597_13_gram70_run32Rows.map Grid.ofRows
private theorem box30597_13_gram70_run32_eq : (box30597_13_gram70_run0.bind (run row30597Orientation.signs 14 0x70a88063a76263b1a6b08670b1603160b093806363b1b3616370b160)) = box30597_13_gram70_run32 := by decide +kernel

private theorem box30597_13_gram70_run : box30597_13_gram69_left.bind (run row30597Orientation.signs 46 0x70a88063a76263b1a6b08670b1603160b093806363b1b3616370b160316073a890b7b093b1a263b1b361b261b061a37063707360316073a890b79043b1a263b1b761b261b061a32043b9b4a2b1a2b0a2a762a751a251a051a621a421) = box30597_13_gram70_run32 :=
  run_from_eq row30597Orientation.signs 32 14 0x70a88063a76263b1a6b08670b1603160b093806363b1b3616370b160316073a890b7b093b1a263b1b361b261b061a37063707360316073a890b79043b1a263b1b761b261b061a32043b9b4a2b1a2b0a2a762a751a251a051a621a421 box30597_13_gram70_run0_eq (box30597_13_gram70_run32_eq)

def box30597_13_gram70 : Tree 12 := .close 46 0x70a88063a76263b1a6b08670b1603160b093806363b1b3616370b160316073a890b7b093b1a263b1b361b261b061a37063707360316073a890b79043b1a263b1b761b261b061a32043b9b4a2b1a2b0a2a762a751a251a051a621a421
private theorem box30597_13_gram70_checked : box30597_13_gram70.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram69_left = true :=
  Tree.checkToFrom_close_eq box30597_13_gram70_run (by decide +kernel)

private def box30597_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram69_right.bind (run row30597Orientation.signs 32 0xb0a6a675b0736073706363b1a6b0a780b76073a870a880a7a387b0938063b1a2a76263b1b361a361b261b061a6b0b2a0a780867063707360b160316073a8b0938063b1a263b1b361b26186706370b1603160a320321073a890b6b093806363b1b361a3706370327073603160963073a890b7b09363b1b361a3706370316073a890b763b1b761b361b0616370a32073a880a7b1a2a762a751a251a051a621))).map Grid.toRows)
private def box30597_13_gram71_run0 : Option (Grid 12) := box30597_13_gram71_run0Rows.map Grid.ofRows
private theorem box30597_13_gram71_run0_eq : (box30597_13_gram69_right.bind (run row30597Orientation.signs 32 0xb0a6a675b0736073706363b1a6b0a780b76073a870a880a7a387b0938063b1a2a76263b1b361a361b261b061a6b0b2a0a780867063707360b160316073a8b0938063b1a263b1b361b26186706370b1603160a320321073a890b6b093806363b1b361a3706370327073603160963073a890b7b09363b1b361a3706370316073a890b763b1b761b361b0616370a32073a880a7b1a2a762a751a251a051a621)) = box30597_13_gram71_run0 := by decide +kernel

private def box30597_13_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram71_run0.bind (run row30597Orientation.signs 32 0xb0a6a675b0736073706363b1a6b0a780b76073a870a880a7a387b0938063b1a2a76263b1b361a361b261b061a6b0b2a0a780867063707360b160316073a8b0938063b1a263b1b361b26186706370b1603160a320321073a890b6b0938063))).map Grid.toRows)
private def box30597_13_gram71_run32 : Option (Grid 12) := box30597_13_gram71_run32Rows.map Grid.ofRows
private theorem box30597_13_gram71_run32_eq : (box30597_13_gram71_run0.bind (run row30597Orientation.signs 32 0xb0a6a675b0736073706363b1a6b0a780b76073a870a880a7a387b0938063b1a2a76263b1b361a361b261b061a6b0b2a0a780867063707360b160316073a8b0938063b1a263b1b361b26186706370b1603160a320321073a890b6b0938063)) = box30597_13_gram71_run32 := by decide +kernel

private def box30597_13_gram71_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram71_run32.bind (run row30597Orientation.signs 15 0xb0a6a675b0736073706363b1a6b0a780b76073a870a880a7a387b0938063))).map Grid.toRows)
private def box30597_13_gram71_run64 : Option (Grid 12) := box30597_13_gram71_run64Rows.map Grid.ofRows
private theorem box30597_13_gram71_run64_eq : (box30597_13_gram71_run32.bind (run row30597Orientation.signs 15 0xb0a6a675b0736073706363b1a6b0a780b76073a870a880a7a387b0938063)) = box30597_13_gram71_run64 := by decide +kernel

private theorem box30597_13_gram71_run : box30597_13_gram69_right.bind (run row30597Orientation.signs 79 0xb0a6a675b0736073706363b1a6b0a780b76073a870a880a7a387b0938063b1a2a76263b1b361a361b261b061a6b0b2a0a780867063707360b160316073a8b0938063b1a263b1b361b26186706370b1603160a320321073a890b6b093806363b1b361a3706370327073603160963073a890b7b09363b1b361a3706370316073a890b763b1b761b361b0616370a32073a880a7b1a2a762a751a251a051a621) = box30597_13_gram71_run64 :=
  run_from_eq row30597Orientation.signs 32 47 0xb0a6a675b0736073706363b1a6b0a780b76073a870a880a7a387b0938063b1a2a76263b1b361a361b261b061a6b0b2a0a780867063707360b160316073a8b0938063b1a263b1b361b26186706370b1603160a320321073a890b6b093806363b1b361a3706370327073603160963073a890b7b09363b1b361a3706370316073a890b763b1b761b361b0616370a32073a880a7b1a2a762a751a251a051a621 box30597_13_gram71_run0_eq (run_from_eq row30597Orientation.signs 32 15 0xb0a6a675b0736073706363b1a6b0a780b76073a870a880a7a387b0938063b1a2a76263b1b361a361b261b061a6b0b2a0a780867063707360b160316073a8b0938063b1a263b1b361b26186706370b1603160a320321073a890b6b0938063 box30597_13_gram71_run32_eq (box30597_13_gram71_run64_eq))

def box30597_13_gram71 : Tree 12 := .close 79 0xb0a6a675b0736073706363b1a6b0a780b76073a870a880a7a387b0938063b1a2a76263b1b361a361b261b061a6b0b2a0a780867063707360b160316073a8b0938063b1a263b1b361b26186706370b1603160a320321073a890b6b093806363b1b361a3706370327073603160963073a890b7b09363b1b361a3706370316073a890b763b1b761b361b0616370a32073a880a7b1a2a762a751a251a051a621
private theorem box30597_13_gram71_checked : box30597_13_gram71.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram69_right = true :=
  Tree.checkToFrom_close_eq box30597_13_gram71_run (by decide +kernel)

def box30597_13_gram69 : Tree 12 := .split 25 0xb361637063216350537073a89764a320532031204076647542755471a7513270a4b2b1a27152615270526052a251a0515021 1 10 (184622469895535) box30597_13_gram70 box30597_13_gram71
private theorem box30597_13_gram69_checked : box30597_13_gram69.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram68_left = true :=
  Tree.checkToFrom_split_eq box30597_13_gram69_run box30597_13_gram69_left_eq box30597_13_gram69_right_eq box30597_13_gram70_checked box30597_13_gram71_checked

private def box30597_13_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram68_right.bind (run row30597Orientation.signs 30 0x73a8a37073a8a37073a8a37073a8a37073a863716351a370537073a8a3205320312085a7b761a7513270b1a27152615270526052a251a05150213210))).map Grid.toRows)
private def box30597_13_gram72_run0 : Option (Grid 12) := box30597_13_gram72_run0Rows.map Grid.ofRows
private theorem box30597_13_gram72_run0_eq : (box30597_13_gram68_right.bind (run row30597Orientation.signs 30 0x73a8a37073a8a37073a8a37073a8a37073a863716351a370537073a8a3205320312085a7b761a7513270b1a27152615270526052a251a05150213210)) = box30597_13_gram72_run0 := by decide +kernel

private theorem box30597_13_gram72_run : box30597_13_gram68_right.bind (run row30597Orientation.signs 30 0x73a8a37073a8a37073a8a37073a8a37073a863716351a370537073a8a3205320312085a7b761a7513270b1a27152615270526052a251a05150213210) = box30597_13_gram72_run0 :=
  box30597_13_gram72_run0_eq

private def box30597_13_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram72_run0 0 0 1 10 (184622469895535) false).map Grid.toRows)
private def box30597_13_gram72_left : Option (Grid 12) := box30597_13_gram72_leftRows.map Grid.ofRows
private theorem box30597_13_gram72_left_eq : splitChild? row30597Orientation.signs box30597_13_gram72_run0 0 0 1 10 (184622469895535) false = box30597_13_gram72_left := by decide +kernel

private def box30597_13_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram72_run0 0 0 1 10 (184622469895535) true).map Grid.toRows)
private def box30597_13_gram72_right : Option (Grid 12) := box30597_13_gram72_rightRows.map Grid.ofRows
private theorem box30597_13_gram72_right_eq : splitChild? row30597Orientation.signs box30597_13_gram72_run0 0 0 1 10 (184622469895535) true = box30597_13_gram72_right := by decide +kernel

private def box30597_13_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram72_left.bind (run row30597Orientation.signs 32 0x70a8806363b18670b160316080a7a785b073806373b163b1b3616370316085ba73a8b57663b1b861b761b370a37063703170816080a7b1a2b0a2a751a251a051))).map Grid.toRows)
private def box30597_13_gram73_run0 : Option (Grid 12) := box30597_13_gram73_run0Rows.map Grid.ofRows
private theorem box30597_13_gram73_run0_eq : (box30597_13_gram72_left.bind (run row30597Orientation.signs 32 0x70a8806363b18670b160316080a7a785b073806373b163b1b3616370316085ba73a8b57663b1b861b761b370a37063703170816080a7b1a2b0a2a751a251a051)) = box30597_13_gram73_run0 := by decide +kernel

private theorem box30597_13_gram73_run : box30597_13_gram72_left.bind (run row30597Orientation.signs 32 0x70a8806363b18670b160316080a7a785b073806373b163b1b3616370316085ba73a8b57663b1b861b761b370a37063703170816080a7b1a2b0a2a751a251a051) = box30597_13_gram73_run0 :=
  box30597_13_gram73_run0_eq

def box30597_13_gram73 : Tree 12 := .close 32 0x70a8806363b18670b160316080a7a785b073806373b163b1b3616370316085ba73a8b57663b1b861b761b370a37063703170816080a7b1a2b0a2a751a251a051
private theorem box30597_13_gram73_checked : box30597_13_gram73.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram72_left = true :=
  Tree.checkToFrom_close_eq box30597_13_gram73_run (by decide +kernel)

private def box30597_13_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram72_right.bind (run row30597Orientation.signs 32 0x71a5a785a1858175a765a683856363b1a6b08670a370637053707360b1603160312085ba73a870a880a7a3875376a785b0738063b1a263b18671b861b761b261b831b8a0b370a37063703270b5607360b1603160312085ba73a881a781a5a785b073806363b1b8718671b861b761a37032707360b1603160312085ba73a881a781a5a785b07363b1b871b861b761a3703270b1603160312085ba73a881a7b57681a5b07363b185a1b871b861b761b061b370a370637032703170816073a880a781a5b1a2b0a2a751a251a370))).map Grid.toRows)
private def box30597_13_gram74_run0 : Option (Grid 12) := box30597_13_gram74_run0Rows.map Grid.ofRows
private theorem box30597_13_gram74_run0_eq : (box30597_13_gram72_right.bind (run row30597Orientation.signs 32 0x71a5a785a1858175a765a683856363b1a6b08670a370637053707360b1603160312085ba73a870a880a7a3875376a785b0738063b1a263b18671b861b761b261b831b8a0b370a37063703270b5607360b1603160312085ba73a881a781a5a785b073806363b1b8718671b861b761a37032707360b1603160312085ba73a881a781a5a785b07363b1b871b861b761a3703270b1603160312085ba73a881a7b57681a5b07363b185a1b871b861b761b061b370a370637032703170816073a880a781a5b1a2b0a2a751a251a370)) = box30597_13_gram74_run0 := by decide +kernel

private def box30597_13_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram74_run0.bind (run row30597Orientation.signs 32 0x71a5a785a1858175a765a683856363b1a6b08670a370637053707360b1603160312085ba73a870a880a7a3875376a785b0738063b1a263b18671b861b761b261b831b8a0b370a37063703270b5607360b1603160312085ba73a881a781a5a785b073806363b1b8718671b861b761a37032707360b1603160312085ba73a881a781a5a785b07363b1b871b861))).map Grid.toRows)
private def box30597_13_gram74_run32 : Option (Grid 12) := box30597_13_gram74_run32Rows.map Grid.ofRows
private theorem box30597_13_gram74_run32_eq : (box30597_13_gram74_run0.bind (run row30597Orientation.signs 32 0x71a5a785a1858175a765a683856363b1a6b08670a370637053707360b1603160312085ba73a870a880a7a3875376a785b0738063b1a263b18671b861b761b261b831b8a0b370a37063703270b5607360b1603160312085ba73a881a781a5a785b073806363b1b8718671b861b761a37032707360b1603160312085ba73a881a781a5a785b07363b1b871b861)) = box30597_13_gram74_run32 := by decide +kernel

private def box30597_13_gram74_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram74_run32.bind (run row30597Orientation.signs 32 0x71a5a785a1858175a765a683856363b1a6b08670a370637053707360b1603160312085ba73a870a880a7a3875376a785b0738063b1a263b18671b861b761b261b831b8a0b370a37063703270))).map Grid.toRows)
private def box30597_13_gram74_run64 : Option (Grid 12) := box30597_13_gram74_run64Rows.map Grid.ofRows
private theorem box30597_13_gram74_run64_eq : (box30597_13_gram74_run32.bind (run row30597Orientation.signs 32 0x71a5a785a1858175a765a683856363b1a6b08670a370637053707360b1603160312085ba73a870a880a7a3875376a785b0738063b1a263b18671b861b761b261b831b8a0b370a37063703270)) = box30597_13_gram74_run64 := by decide +kernel

private def box30597_13_gram74_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram74_run64.bind (run row30597Orientation.signs 6 0x71a5a785a1858175a765a683))).map Grid.toRows)
private def box30597_13_gram74_run96 : Option (Grid 12) := box30597_13_gram74_run96Rows.map Grid.ofRows
private theorem box30597_13_gram74_run96_eq : (box30597_13_gram74_run64.bind (run row30597Orientation.signs 6 0x71a5a785a1858175a765a683)) = box30597_13_gram74_run96 := by decide +kernel

private theorem box30597_13_gram74_run : box30597_13_gram72_right.bind (run row30597Orientation.signs 102 0x71a5a785a1858175a765a683856363b1a6b08670a370637053707360b1603160312085ba73a870a880a7a3875376a785b0738063b1a263b18671b861b761b261b831b8a0b370a37063703270b5607360b1603160312085ba73a881a781a5a785b073806363b1b8718671b861b761a37032707360b1603160312085ba73a881a781a5a785b07363b1b871b861b761a3703270b1603160312085ba73a881a7b57681a5b07363b185a1b871b861b761b061b370a370637032703170816073a880a781a5b1a2b0a2a751a251a370) = box30597_13_gram74_run96 :=
  run_from_eq row30597Orientation.signs 32 70 0x71a5a785a1858175a765a683856363b1a6b08670a370637053707360b1603160312085ba73a870a880a7a3875376a785b0738063b1a263b18671b861b761b261b831b8a0b370a37063703270b5607360b1603160312085ba73a881a781a5a785b073806363b1b8718671b861b761a37032707360b1603160312085ba73a881a781a5a785b07363b1b871b861b761a3703270b1603160312085ba73a881a7b57681a5b07363b185a1b871b861b761b061b370a370637032703170816073a880a781a5b1a2b0a2a751a251a370 box30597_13_gram74_run0_eq (run_from_eq row30597Orientation.signs 32 38 0x71a5a785a1858175a765a683856363b1a6b08670a370637053707360b1603160312085ba73a870a880a7a3875376a785b0738063b1a263b18671b861b761b261b831b8a0b370a37063703270b5607360b1603160312085ba73a881a781a5a785b073806363b1b8718671b861b761a37032707360b1603160312085ba73a881a781a5a785b07363b1b871b861 box30597_13_gram74_run32_eq (run_from_eq row30597Orientation.signs 32 6 0x71a5a785a1858175a765a683856363b1a6b08670a370637053707360b1603160312085ba73a870a880a7a3875376a785b0738063b1a263b18671b861b761b261b831b8a0b370a37063703270 box30597_13_gram74_run64_eq (box30597_13_gram74_run96_eq)))

def box30597_13_gram74 : Tree 12 := .close 102 0x71a5a785a1858175a765a683856363b1a6b08670a370637053707360b1603160312085ba73a870a880a7a3875376a785b0738063b1a263b18671b861b761b261b831b8a0b370a37063703270b5607360b1603160312085ba73a881a781a5a785b073806363b1b8718671b861b761a37032707360b1603160312085ba73a881a781a5a785b07363b1b871b861b761a3703270b1603160312085ba73a881a7b57681a5b07363b185a1b871b861b761b061b370a370637032703170816073a880a781a5b1a2b0a2a751a251a370
private theorem box30597_13_gram74_checked : box30597_13_gram74.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram72_right = true :=
  Tree.checkToFrom_close_eq box30597_13_gram74_run (by decide +kernel)

def box30597_13_gram72 : Tree 12 := .split 30 0x73a8a37073a8a37073a8a37073a8a37073a863716351a370537073a8a3205320312085a7b761a7513270b1a27152615270526052a251a05150213210 1 10 (184622469895535) box30597_13_gram73 box30597_13_gram74
private theorem box30597_13_gram72_checked : box30597_13_gram72.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram68_right = true :=
  Tree.checkToFrom_split_eq box30597_13_gram72_run box30597_13_gram72_left_eq box30597_13_gram72_right_eq box30597_13_gram73_checked box30597_13_gram74_checked

def box30597_13_gram68 : Tree 12 := .split 0 0x0 1 2 (126430826010930) box30597_13_gram69 box30597_13_gram72
theorem box30597_13_gram68_checked : box30597_13_gram68.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram67_left = true :=
  Tree.checkToFrom_split_eq box30597_13_gram68_run box30597_13_gram68_left_eq box30597_13_gram68_right_eq box30597_13_gram69_checked box30597_13_gram72_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
