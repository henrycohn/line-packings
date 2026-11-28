module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box08.Bounds

/-! # Gram checks for row 11663 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11663_8_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram66_right.bind (run row11663Orientation.signs 14 0x96b8b89696b863b8b89696b8b89696b8b89696b8b89696b8b89696b8))).map Grid.toRows)
private def box11663_8_gram90_run0 : Option (Grid 12) := box11663_8_gram90_run0Rows.map Grid.ofRows
private theorem box11663_8_gram90_run0_eq : (box11663_8_gram66_right.bind (run row11663Orientation.signs 14 0x96b8b89696b863b8b89696b8b89696b8b89696b8b89696b8b89696b8)) = box11663_8_gram90_run0 := by decide +kernel

private theorem box11663_8_gram90_run : box11663_8_gram66_right.bind (run row11663Orientation.signs 14 0x96b8b89696b863b8b89696b8b89696b8b89696b8b89696b8b89696b8) = box11663_8_gram90_run0 :=
  box11663_8_gram90_run0_eq

private def box11663_8_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram90_run0 0 0 0 11 (97628811738635) false).map Grid.toRows)
private def box11663_8_gram90_left : Option (Grid 12) := box11663_8_gram90_leftRows.map Grid.ofRows
private theorem box11663_8_gram90_left_eq : splitChild? row11663Orientation.signs box11663_8_gram90_run0 0 0 0 11 (97628811738635) false = box11663_8_gram90_left := by decide +kernel

private def box11663_8_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram90_run0 0 0 0 11 (97628811738635) true).map Grid.toRows)
private def box11663_8_gram90_right : Option (Grid 12) := box11663_8_gram90_rightRows.map Grid.ofRows
private theorem box11663_8_gram90_right_eq : splitChild? row11663Orientation.signs box11663_8_gram90_run0 0 0 0 11 (97628811738635) true = box11663_8_gram90_right := by decide +kernel

private def box11663_8_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram90_left.bind (run row11663Orientation.signs 25 0x319093109031913093b8b896938096b890b8b89690319380913096b890b8b89690319380913096b893b890b893b690b6b896))).map Grid.toRows)
private def box11663_8_gram91_run0 : Option (Grid 12) := box11663_8_gram91_run0Rows.map Grid.ofRows
private theorem box11663_8_gram91_run0_eq : (box11663_8_gram90_left.bind (run row11663Orientation.signs 25 0x319093109031913093b8b896938096b890b8b89690319380913096b890b8b89690319380913096b893b890b893b690b6b896)) = box11663_8_gram91_run0 := by decide +kernel

private theorem box11663_8_gram91_run : box11663_8_gram90_left.bind (run row11663Orientation.signs 25 0x319093109031913093b8b896938096b890b8b89690319380913096b890b8b89690319380913096b893b890b893b690b6b896) = box11663_8_gram91_run0 :=
  box11663_8_gram91_run0_eq

def box11663_8_gram91 : Tree 12 := .close 25 0x319093109031913093b8b896938096b890b8b89690319380913096b890b8b89690319380913096b893b890b893b690b6b896
private theorem box11663_8_gram91_checked : box11663_8_gram91.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram90_left = true :=
  Tree.checkToFrom_close_eq box11663_8_gram91_run (by decide +kernel)

private def box11663_8_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram90_right.bind (run row11663Orientation.signs 32 0xb896b2866493a073436187b082b064b996b8b896b28670636132439182b091306130213096b8a3b893b863b890b6b896b286603282b032b0b26096b890b860b893b682b6b89670b3603232b0))).map Grid.toRows)
private def box11663_8_gram92_run0 : Option (Grid 12) := box11663_8_gram92_run0Rows.map Grid.ofRows
private theorem box11663_8_gram92_run0_eq : (box11663_8_gram90_right.bind (run row11663Orientation.signs 32 0xb896b2866493a073436187b082b064b996b8b896b28670636132439182b091306130213096b8a3b893b863b890b6b896b286603282b032b0b26096b890b860b893b682b6b89670b3603232b0)) = box11663_8_gram92_run0 := by decide +kernel

private def box11663_8_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram92_run0.bind (run row11663Orientation.signs 6 0xb896b2866493a073436187b0))).map Grid.toRows)
private def box11663_8_gram92_run32 : Option (Grid 12) := box11663_8_gram92_run32Rows.map Grid.ofRows
private theorem box11663_8_gram92_run32_eq : (box11663_8_gram92_run0.bind (run row11663Orientation.signs 6 0xb896b2866493a073436187b0)) = box11663_8_gram92_run32 := by decide +kernel

private theorem box11663_8_gram92_run : box11663_8_gram90_right.bind (run row11663Orientation.signs 38 0xb896b2866493a073436187b082b064b996b8b896b28670636132439182b091306130213096b8a3b893b863b890b6b896b286603282b032b0b26096b890b860b893b682b6b89670b3603232b0) = box11663_8_gram92_run32 :=
  run_from_eq row11663Orientation.signs 32 6 0xb896b2866493a073436187b082b064b996b8b896b28670636132439182b091306130213096b8a3b893b863b890b6b896b286603282b032b0b26096b890b860b893b682b6b89670b3603232b0 box11663_8_gram92_run0_eq (box11663_8_gram92_run32_eq)

private def box11663_8_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram92_run32 0 0 3 11 (91561698861648) false).map Grid.toRows)
private def box11663_8_gram92_left : Option (Grid 12) := box11663_8_gram92_leftRows.map Grid.ofRows
private theorem box11663_8_gram92_left_eq : splitChild? row11663Orientation.signs box11663_8_gram92_run32 0 0 3 11 (91561698861648) false = box11663_8_gram92_left := by decide +kernel

private def box11663_8_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram92_run32 0 0 3 11 (91561698861648) true).map Grid.toRows)
private def box11663_8_gram92_right : Option (Grid 12) := box11663_8_gram92_rightRows.map Grid.ofRows
private theorem box11663_8_gram92_right_eq : splitChild? row11663Orientation.signs box11663_8_gram92_run32 0 0 3 11 (91561698861648) true = box11663_8_gram92_right := by decide +kernel

private def box11663_8_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram92_left.bind (run row11663Orientation.signs 12 0x906260329231903193219130213093b8928682b3b26332b0))).map Grid.toRows)
private def box11663_8_gram93_run0 : Option (Grid 12) := box11663_8_gram93_run0Rows.map Grid.ofRows
private theorem box11663_8_gram93_run0_eq : (box11663_8_gram92_left.bind (run row11663Orientation.signs 12 0x906260329231903193219130213093b8928682b3b26332b0)) = box11663_8_gram93_run0 := by decide +kernel

private theorem box11663_8_gram93_run : box11663_8_gram92_left.bind (run row11663Orientation.signs 12 0x906260329231903193219130213093b8928682b3b26332b0) = box11663_8_gram93_run0 :=
  box11663_8_gram93_run0_eq

def box11663_8_gram93 : Tree 12 := .close 12 0x906260329231903193219130213093b8928682b3b26332b0
private theorem box11663_8_gram93_checked : box11663_8_gram93.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram92_left = true :=
  Tree.checkToFrom_close_eq box11663_8_gram93_run (by decide +kernel)

private def box11663_8_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram92_right.bind (run row11663Orientation.signs 32 0x40a5a0544063a45250426432603243614031a490a29061303210a08790b642a5a493649361934263216370634063a092509260324361923190314031a290329091306130213043103210a0b863986098a08790b664936193219340938073926370636032439192319031403132b091302130a3b893b863b861b86198a38790b6b286928687b381b370b36032436182b032b0b130))).map Grid.toRows)
private def box11663_8_gram94_run0 : Option (Grid 12) := box11663_8_gram94_run0Rows.map Grid.ofRows
private theorem box11663_8_gram94_run0_eq : (box11663_8_gram92_right.bind (run row11663Orientation.signs 32 0x40a5a0544063a45250426432603243614031a490a29061303210a08790b642a5a493649361934263216370634063a092509260324361923190314031a290329091306130213043103210a0b863986098a08790b664936193219340938073926370636032439192319031403132b091302130a3b893b863b861b86198a38790b6b286928687b381b370b36032436182b032b0b130)) = box11663_8_gram94_run0 := by decide +kernel

private def box11663_8_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram94_run0.bind (run row11663Orientation.signs 32 0x40a5a0544063a45250426432603243614031a490a29061303210a08790b642a5a493649361934263216370634063a092509260324361923190314031a290329091306130213043103210a0b863986098a08790b6))).map Grid.toRows)
private def box11663_8_gram94_run32 : Option (Grid 12) := box11663_8_gram94_run32Rows.map Grid.ofRows
private theorem box11663_8_gram94_run32_eq : (box11663_8_gram94_run0.bind (run row11663Orientation.signs 32 0x40a5a0544063a45250426432603243614031a490a29061303210a08790b642a5a493649361934263216370634063a092509260324361923190314031a290329091306130213043103210a0b863986098a08790b6)) = box11663_8_gram94_run32 := by decide +kernel

private def box11663_8_gram94_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram94_run32.bind (run row11663Orientation.signs 10 0x40a5a0544063a45250426432603243614031a490))).map Grid.toRows)
private def box11663_8_gram94_run64 : Option (Grid 12) := box11663_8_gram94_run64Rows.map Grid.ofRows
private theorem box11663_8_gram94_run64_eq : (box11663_8_gram94_run32.bind (run row11663Orientation.signs 10 0x40a5a0544063a45250426432603243614031a490)) = box11663_8_gram94_run64 := by decide +kernel

private theorem box11663_8_gram94_run : box11663_8_gram92_right.bind (run row11663Orientation.signs 74 0x40a5a0544063a45250426432603243614031a490a29061303210a08790b642a5a493649361934263216370634063a092509260324361923190314031a290329091306130213043103210a0b863986098a08790b664936193219340938073926370636032439192319031403132b091302130a3b893b863b861b86198a38790b6b286928687b381b370b36032436182b032b0b130) = box11663_8_gram94_run64 :=
  run_from_eq row11663Orientation.signs 32 42 0x40a5a0544063a45250426432603243614031a490a29061303210a08790b642a5a493649361934263216370634063a092509260324361923190314031a290329091306130213043103210a0b863986098a08790b664936193219340938073926370636032439192319031403132b091302130a3b893b863b861b86198a38790b6b286928687b381b370b36032436182b032b0b130 box11663_8_gram94_run0_eq (run_from_eq row11663Orientation.signs 32 10 0x40a5a0544063a45250426432603243614031a490a29061303210a08790b642a5a493649361934263216370634063a092509260324361923190314031a290329091306130213043103210a0b863986098a08790b6 box11663_8_gram94_run32_eq (box11663_8_gram94_run64_eq))

def box11663_8_gram94 : Tree 12 := .close 74 0x40a5a0544063a45250426432603243614031a490a29061303210a08790b642a5a493649361934263216370634063a092509260324361923190314031a290329091306130213043103210a0b863986098a08790b664936193219340938073926370636032439192319031403132b091302130a3b893b863b861b86198a38790b6b286928687b381b370b36032436182b032b0b130
private theorem box11663_8_gram94_checked : box11663_8_gram94.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram92_right = true :=
  Tree.checkToFrom_close_eq box11663_8_gram94_run (by decide +kernel)

def box11663_8_gram92 : Tree 12 := .split 38 0xb896b2866493a073436187b082b064b996b8b896b28670636132439182b091306130213096b8a3b893b863b890b6b896b286603282b032b0b26096b890b860b893b682b6b89670b3603232b0 3 11 (91561698861648) box11663_8_gram93 box11663_8_gram94
private theorem box11663_8_gram92_checked : box11663_8_gram92.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram90_right = true :=
  Tree.checkToFrom_split_eq box11663_8_gram92_run box11663_8_gram92_left_eq box11663_8_gram92_right_eq box11663_8_gram93_checked box11663_8_gram94_checked

def box11663_8_gram90 : Tree 12 := .split 14 0x96b8b89696b863b8b89696b8b89696b8b89696b8b89696b8b89696b8 0 11 (97628811738635) box11663_8_gram91 box11663_8_gram92
theorem box11663_8_gram90_checked : box11663_8_gram90.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram66_right = true :=
  Tree.checkToFrom_split_eq box11663_8_gram90_run box11663_8_gram90_left_eq box11663_8_gram90_right_eq box11663_8_gram91_checked box11663_8_gram92_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
