module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

/-! # Gram checks for row 17503 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_2_gram772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram771_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_2_gram772_run0 : Option (Grid 11) := box17503_2_gram772_run0Rows.map Grid.ofRows
private theorem box17503_2_gram772_run0_eq : (box17503_2_gram771_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_2_gram772_run0 := by decide +kernel

private theorem box17503_2_gram772_run : box17503_2_gram771_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_2_gram772_run0 :=
  box17503_2_gram772_run0_eq

private def box17503_2_gram772_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram772_run0 0 0 8 10 (-14746568900761) false).map Grid.toRows)
private def box17503_2_gram772_left : Option (Grid 11) := box17503_2_gram772_leftRows.map Grid.ofRows
private theorem box17503_2_gram772_left_eq : splitChild? row17503Orientation.signs box17503_2_gram772_run0 0 0 8 10 (-14746568900761) false = box17503_2_gram772_left := by decide +kernel

private def box17503_2_gram772_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram772_run0 0 0 8 10 (-14746568900761) true).map Grid.toRows)
private def box17503_2_gram772_right : Option (Grid 11) := box17503_2_gram772_rightRows.map Grid.ofRows
private theorem box17503_2_gram772_right_eq : splitChild? row17503Orientation.signs box17503_2_gram772_run0 0 0 8 10 (-14746568900761) true = box17503_2_gram772_right := by decide +kernel

private theorem box17503_2_gram773_run : box17503_2_gram772_left.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram772_left :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram772_left

private def box17503_2_gram773_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram772_left 0 0 1 10 (118038431887946) false).map Grid.toRows)
private def box17503_2_gram773_left : Option (Grid 11) := box17503_2_gram773_leftRows.map Grid.ofRows
private theorem box17503_2_gram773_left_eq : splitChild? row17503Orientation.signs box17503_2_gram772_left 0 0 1 10 (118038431887946) false = box17503_2_gram773_left := by decide +kernel

private def box17503_2_gram773_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram772_left 0 0 1 10 (118038431887946) true).map Grid.toRows)
private def box17503_2_gram773_right : Option (Grid 11) := box17503_2_gram773_rightRows.map Grid.ofRows
private theorem box17503_2_gram773_right_eq : splitChild? row17503Orientation.signs box17503_2_gram772_left 0 0 1 10 (118038431887946) true = box17503_2_gram773_right := by decide +kernel

private def box17503_2_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram773_left.bind (run row17503Orientation.signs 3 0x87a3a381a371))).map Grid.toRows)
private def box17503_2_gram774_run0 : Option (Grid 11) := box17503_2_gram774_run0Rows.map Grid.ofRows
private theorem box17503_2_gram774_run0_eq : (box17503_2_gram773_left.bind (run row17503Orientation.signs 3 0x87a3a381a371)) = box17503_2_gram774_run0 := by decide +kernel

private theorem box17503_2_gram774_run : box17503_2_gram773_left.bind (run row17503Orientation.signs 3 0x87a3a381a371) = box17503_2_gram774_run0 :=
  box17503_2_gram774_run0_eq

private def box17503_2_gram774_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram774_run0 0 0 1 8 (120579426961502) false).map Grid.toRows)
private def box17503_2_gram774_left : Option (Grid 11) := box17503_2_gram774_leftRows.map Grid.ofRows
private theorem box17503_2_gram774_left_eq : splitChild? row17503Orientation.signs box17503_2_gram774_run0 0 0 1 8 (120579426961502) false = box17503_2_gram774_left := by decide +kernel

private def box17503_2_gram774_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram774_run0 0 0 1 8 (120579426961502) true).map Grid.toRows)
private def box17503_2_gram774_right : Option (Grid 11) := box17503_2_gram774_rightRows.map Grid.ofRows
private theorem box17503_2_gram774_right_eq : splitChild? row17503Orientation.signs box17503_2_gram774_run0 0 0 1 8 (120579426961502) true = box17503_2_gram774_right := by decide +kernel

private def box17503_2_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram774_left.bind (run row17503Orientation.signs 2 0xa8718731))).map Grid.toRows)
private def box17503_2_gram775_run0 : Option (Grid 11) := box17503_2_gram775_run0Rows.map Grid.ofRows
private theorem box17503_2_gram775_run0_eq : (box17503_2_gram774_left.bind (run row17503Orientation.signs 2 0xa8718731)) = box17503_2_gram775_run0 := by decide +kernel

private theorem box17503_2_gram775_run : box17503_2_gram774_left.bind (run row17503Orientation.signs 2 0xa8718731) = box17503_2_gram775_run0 :=
  box17503_2_gram775_run0_eq

def box17503_2_gram775 : Tree 11 := .close 2 0xa8718731
private theorem box17503_2_gram775_checked : box17503_2_gram775.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram774_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram775_run (by decide +kernel)

private def box17503_2_gram776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram774_right.bind (run row17503Orientation.signs 5 0x87a1873171a887a3a381))).map Grid.toRows)
private def box17503_2_gram776_run0 : Option (Grid 11) := box17503_2_gram776_run0Rows.map Grid.ofRows
private theorem box17503_2_gram776_run0_eq : (box17503_2_gram774_right.bind (run row17503Orientation.signs 5 0x87a1873171a887a3a381)) = box17503_2_gram776_run0 := by decide +kernel

private theorem box17503_2_gram776_run : box17503_2_gram774_right.bind (run row17503Orientation.signs 5 0x87a1873171a887a3a381) = box17503_2_gram776_run0 :=
  box17503_2_gram776_run0_eq

def box17503_2_gram776 : Tree 11 := .close 5 0x87a1873171a887a3a381
private theorem box17503_2_gram776_checked : box17503_2_gram776.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram774_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram776_run (by decide +kernel)

def box17503_2_gram774 : Tree 11 := .split 3 0x87a3a381a371 1 8 (120579426961502) box17503_2_gram775 box17503_2_gram776
private theorem box17503_2_gram774_checked : box17503_2_gram774.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram773_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram774_run box17503_2_gram774_left_eq box17503_2_gram774_right_eq box17503_2_gram775_checked box17503_2_gram776_checked

private def box17503_2_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram773_right.bind (run row17503Orientation.signs 3 0x918484a1a041))).map Grid.toRows)
private def box17503_2_gram777_run0 : Option (Grid 11) := box17503_2_gram777_run0Rows.map Grid.ofRows
private theorem box17503_2_gram777_run0_eq : (box17503_2_gram773_right.bind (run row17503Orientation.signs 3 0x918484a1a041)) = box17503_2_gram777_run0 := by decide +kernel

private theorem box17503_2_gram777_run : box17503_2_gram773_right.bind (run row17503Orientation.signs 3 0x918484a1a041) = box17503_2_gram777_run0 :=
  box17503_2_gram777_run0_eq

private def box17503_2_gram777_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram777_run0 0 0 1 8 (120579426961502) false).map Grid.toRows)
private def box17503_2_gram777_left : Option (Grid 11) := box17503_2_gram777_leftRows.map Grid.ofRows
private theorem box17503_2_gram777_left_eq : splitChild? row17503Orientation.signs box17503_2_gram777_run0 0 0 1 8 (120579426961502) false = box17503_2_gram777_left := by decide +kernel

private def box17503_2_gram777_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram777_run0 0 0 1 8 (120579426961502) true).map Grid.toRows)
private def box17503_2_gram777_right : Option (Grid 11) := box17503_2_gram777_rightRows.map Grid.ofRows
private theorem box17503_2_gram777_right_eq : splitChild? row17503Orientation.signs box17503_2_gram777_run0 0 0 1 8 (120579426961502) true = box17503_2_gram777_right := by decide +kernel

private def box17503_2_gram778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram777_left.bind (run row17503Orientation.signs 8 0x90626032923190312130321021a8a285938182a0a25050a891a4a981a0818031))).map Grid.toRows)
private def box17503_2_gram778_run0 : Option (Grid 11) := box17503_2_gram778_run0Rows.map Grid.ofRows
private theorem box17503_2_gram778_run0_eq : (box17503_2_gram777_left.bind (run row17503Orientation.signs 8 0x90626032923190312130321021a8a285938182a0a25050a891a4a981a0818031)) = box17503_2_gram778_run0 := by decide +kernel

private def box17503_2_gram778_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram778_run0.bind (run row17503Orientation.signs 8 0x90626032923190312130321021a8a285))).map Grid.toRows)
private def box17503_2_gram778_run8 : Option (Grid 11) := box17503_2_gram778_run8Rows.map Grid.ofRows
private theorem box17503_2_gram778_run8_eq : (box17503_2_gram778_run0.bind (run row17503Orientation.signs 8 0x90626032923190312130321021a8a285)) = box17503_2_gram778_run8 := by decide +kernel

private theorem box17503_2_gram778_run : box17503_2_gram777_left.bind (run row17503Orientation.signs 16 0x90626032923190312130321021a8a285938182a0a25050a891a4a981a0818031) = box17503_2_gram778_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x90626032923190312130321021a8a285938182a0a25050a891a4a981a0818031 box17503_2_gram778_run0_eq (box17503_2_gram778_run8_eq)

def box17503_2_gram778 : Tree 11 := .close 16 0x90626032923190312130321021a8a285938182a0a25050a891a4a981a0818031
private theorem box17503_2_gram778_checked : box17503_2_gram778.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram777_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram778_run (by decide +kernel)

private def box17503_2_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram777_right.bind (run row17503Orientation.signs 7 0x5183a38053a8a3819381a0818031))).map Grid.toRows)
private def box17503_2_gram779_run0 : Option (Grid 11) := box17503_2_gram779_run0Rows.map Grid.ofRows
private theorem box17503_2_gram779_run0_eq : (box17503_2_gram777_right.bind (run row17503Orientation.signs 7 0x5183a38053a8a3819381a0818031)) = box17503_2_gram779_run0 := by decide +kernel

private theorem box17503_2_gram779_run : box17503_2_gram777_right.bind (run row17503Orientation.signs 7 0x5183a38053a8a3819381a0818031) = box17503_2_gram779_run0 :=
  box17503_2_gram779_run0_eq

private def box17503_2_gram779_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram779_run0 0 0 1 10 (130949914761344) false).map Grid.toRows)
private def box17503_2_gram779_left : Option (Grid 11) := box17503_2_gram779_leftRows.map Grid.ofRows
private theorem box17503_2_gram779_left_eq : splitChild? row17503Orientation.signs box17503_2_gram779_run0 0 0 1 10 (130949914761344) false = box17503_2_gram779_left := by decide +kernel

private def box17503_2_gram779_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram779_run0 0 0 1 10 (130949914761344) true).map Grid.toRows)
private def box17503_2_gram779_right : Option (Grid 11) := box17503_2_gram779_rightRows.map Grid.ofRows
private theorem box17503_2_gram779_right_eq : splitChild? row17503Orientation.signs box17503_2_gram779_run0 0 0 1 10 (130949914761344) true = box17503_2_gram779_right := by decide +kernel

private def box17503_2_gram780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram779_left.bind (run row17503Orientation.signs 8 0x932132a021a0a380a25093a850a8a387a0879276728597a49184a9749183817387a175a174a182a197817481a251873184a075a871a851a887a340a1a981a381a081))).map Grid.toRows)
private def box17503_2_gram780_run0 : Option (Grid 11) := box17503_2_gram780_run0Rows.map Grid.ofRows
private theorem box17503_2_gram780_run0_eq : (box17503_2_gram779_left.bind (run row17503Orientation.signs 8 0x932132a021a0a380a25093a850a8a387a0879276728597a49184a9749183817387a175a174a182a197817481a251873184a075a871a851a887a340a1a981a381a081)) = box17503_2_gram780_run0 := by decide +kernel

private def box17503_2_gram780_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram780_run0.bind (run row17503Orientation.signs 8 0x932132a021a0a380a25093a850a8a387a0879276728597a49184a9749183817387a175a174a182a197817481a251873184a0))).map Grid.toRows)
private def box17503_2_gram780_run8 : Option (Grid 11) := box17503_2_gram780_run8Rows.map Grid.ofRows
private theorem box17503_2_gram780_run8_eq : (box17503_2_gram780_run0.bind (run row17503Orientation.signs 8 0x932132a021a0a380a25093a850a8a387a0879276728597a49184a9749183817387a175a174a182a197817481a251873184a0)) = box17503_2_gram780_run8 := by decide +kernel

private def box17503_2_gram780_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram780_run8.bind (run row17503Orientation.signs 8 0x932132a021a0a380a25093a850a8a387a0879276728597a49184a9749183817387a1))).map Grid.toRows)
private def box17503_2_gram780_run16 : Option (Grid 11) := box17503_2_gram780_run16Rows.map Grid.ofRows
private theorem box17503_2_gram780_run16_eq : (box17503_2_gram780_run8.bind (run row17503Orientation.signs 8 0x932132a021a0a380a25093a850a8a387a0879276728597a49184a9749183817387a1)) = box17503_2_gram780_run16 := by decide +kernel

private def box17503_2_gram780_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram780_run16.bind (run row17503Orientation.signs 8 0x932132a021a0a380a25093a850a8a387a087))).map Grid.toRows)
private def box17503_2_gram780_run24 : Option (Grid 11) := box17503_2_gram780_run24Rows.map Grid.ofRows
private theorem box17503_2_gram780_run24_eq : (box17503_2_gram780_run16.bind (run row17503Orientation.signs 8 0x932132a021a0a380a25093a850a8a387a087)) = box17503_2_gram780_run24 := by decide +kernel

private def box17503_2_gram780_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram780_run24.bind (run row17503Orientation.signs 1 0x9321))).map Grid.toRows)
private def box17503_2_gram780_run32 : Option (Grid 11) := box17503_2_gram780_run32Rows.map Grid.ofRows
private theorem box17503_2_gram780_run32_eq : (box17503_2_gram780_run24.bind (run row17503Orientation.signs 1 0x9321)) = box17503_2_gram780_run32 := by decide +kernel

private theorem box17503_2_gram780_run : box17503_2_gram779_left.bind (run row17503Orientation.signs 33 0x932132a021a0a380a25093a850a8a387a0879276728597a49184a9749183817387a175a174a182a197817481a251873184a075a871a851a887a340a1a981a381a081) = box17503_2_gram780_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x932132a021a0a380a25093a850a8a387a0879276728597a49184a9749183817387a175a174a182a197817481a251873184a075a871a851a887a340a1a981a381a081 box17503_2_gram780_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x932132a021a0a380a25093a850a8a387a0879276728597a49184a9749183817387a175a174a182a197817481a251873184a0 box17503_2_gram780_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x932132a021a0a380a25093a850a8a387a0879276728597a49184a9749183817387a1 box17503_2_gram780_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x932132a021a0a380a25093a850a8a387a087 box17503_2_gram780_run24_eq (box17503_2_gram780_run32_eq))))

def box17503_2_gram780 : Tree 11 := .close 33 0x932132a021a0a380a25093a850a8a387a0879276728597a49184a9749183817387a175a174a182a197817481a251873184a075a871a851a887a340a1a981a381a081
private theorem box17503_2_gram780_checked : box17503_2_gram780.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram779_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram780_run (by decide +kernel)

private def box17503_2_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram779_right.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a285928572859781957182a075a8a087918487a1a25184a051a851a487a340a1a381a041))).map Grid.toRows)
private def box17503_2_gram781_run0 : Option (Grid 11) := box17503_2_gram781_run0Rows.map Grid.ofRows
private theorem box17503_2_gram781_run0_eq : (box17503_2_gram779_right.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a285928572859781957182a075a8a087918487a1a25184a051a851a487a340a1a381a041)) = box17503_2_gram781_run0 := by decide +kernel

private def box17503_2_gram781_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram781_run0.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a285928572859781957182a075a8a087918487a1))).map Grid.toRows)
private def box17503_2_gram781_run8 : Option (Grid 11) := box17503_2_gram781_run8Rows.map Grid.ofRows
private theorem box17503_2_gram781_run8_eq : (box17503_2_gram781_run0.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a285928572859781957182a075a8a087918487a1)) = box17503_2_gram781_run8 := by decide +kernel

private def box17503_2_gram781_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram781_run8.bind (run row17503Orientation.signs 7 0x21a72197a28772969276a2859285))).map Grid.toRows)
private def box17503_2_gram781_run16 : Option (Grid 11) := box17503_2_gram781_run16Rows.map Grid.ofRows
private theorem box17503_2_gram781_run16_eq : (box17503_2_gram781_run8.bind (run row17503Orientation.signs 7 0x21a72197a28772969276a2859285)) = box17503_2_gram781_run16 := by decide +kernel

private theorem box17503_2_gram781_run : box17503_2_gram779_right.bind (run row17503Orientation.signs 23 0x21a72197a28772969276a285928572859781957182a075a8a087918487a1a25184a051a851a487a340a1a381a041) = box17503_2_gram781_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x21a72197a28772969276a285928572859781957182a075a8a087918487a1a25184a051a851a487a340a1a381a041 box17503_2_gram781_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x21a72197a28772969276a285928572859781957182a075a8a087918487a1 box17503_2_gram781_run8_eq (box17503_2_gram781_run16_eq))

def box17503_2_gram781 : Tree 11 := .close 23 0x21a72197a28772969276a285928572859781957182a075a8a087918487a1a25184a051a851a487a340a1a381a041
private theorem box17503_2_gram781_checked : box17503_2_gram781.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram779_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram781_run (by decide +kernel)

def box17503_2_gram779 : Tree 11 := .split 7 0x5183a38053a8a3819381a0818031 1 10 (130949914761344) box17503_2_gram780 box17503_2_gram781
private theorem box17503_2_gram779_checked : box17503_2_gram779.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram777_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram779_run box17503_2_gram779_left_eq box17503_2_gram779_right_eq box17503_2_gram780_checked box17503_2_gram781_checked

def box17503_2_gram777 : Tree 11 := .split 3 0x918484a1a041 1 8 (120579426961502) box17503_2_gram778 box17503_2_gram779
private theorem box17503_2_gram777_checked : box17503_2_gram777.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram773_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram777_run box17503_2_gram777_left_eq box17503_2_gram777_right_eq box17503_2_gram778_checked box17503_2_gram779_checked

def box17503_2_gram773 : Tree 11 := .split 0 0x0 1 10 (118038431887946) box17503_2_gram774 box17503_2_gram777
private theorem box17503_2_gram773_checked : box17503_2_gram773.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram772_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram773_run box17503_2_gram773_left_eq box17503_2_gram773_right_eq box17503_2_gram774_checked box17503_2_gram777_checked

private def box17503_2_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram772_right.bind (run row17503Orientation.signs 3 0xa081a083a381))).map Grid.toRows)
private def box17503_2_gram782_run0 : Option (Grid 11) := box17503_2_gram782_run0Rows.map Grid.ofRows
private theorem box17503_2_gram782_run0_eq : (box17503_2_gram772_right.bind (run row17503Orientation.signs 3 0xa081a083a381)) = box17503_2_gram782_run0 := by decide +kernel

private theorem box17503_2_gram782_run : box17503_2_gram772_right.bind (run row17503Orientation.signs 3 0xa081a083a381) = box17503_2_gram782_run0 :=
  box17503_2_gram782_run0_eq

private def box17503_2_gram782_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram782_run0 0 0 1 10 (118038431887946) false).map Grid.toRows)
private def box17503_2_gram782_left : Option (Grid 11) := box17503_2_gram782_leftRows.map Grid.ofRows
private theorem box17503_2_gram782_left_eq : splitChild? row17503Orientation.signs box17503_2_gram782_run0 0 0 1 10 (118038431887946) false = box17503_2_gram782_left := by decide +kernel

private def box17503_2_gram782_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram782_run0 0 0 1 10 (118038431887946) true).map Grid.toRows)
private def box17503_2_gram782_right : Option (Grid 11) := box17503_2_gram782_rightRows.map Grid.ofRows
private theorem box17503_2_gram782_right_eq : splitChild? row17503Orientation.signs box17503_2_gram782_run0 0 0 1 10 (118038431887946) true = box17503_2_gram782_right := by decide +kernel

private def box17503_2_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram782_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_2_gram783_run0 : Option (Grid 11) := box17503_2_gram783_run0Rows.map Grid.ofRows
private theorem box17503_2_gram783_run0_eq : (box17503_2_gram782_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_2_gram783_run0 := by decide +kernel

private theorem box17503_2_gram783_run : box17503_2_gram782_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_2_gram783_run0 :=
  box17503_2_gram783_run0_eq

def box17503_2_gram783 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_2_gram783_checked : box17503_2_gram783.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram782_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram783_run (by decide +kernel)

private def box17503_2_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram782_right.bind (run row17503Orientation.signs 8 0x93212130321021877296978387a187319231a84071a89384918487a3a341403184a043104398403184a043104031439884a0431040a1a041))).map Grid.toRows)
private def box17503_2_gram784_run0 : Option (Grid 11) := box17503_2_gram784_run0Rows.map Grid.ofRows
private theorem box17503_2_gram784_run0_eq : (box17503_2_gram782_right.bind (run row17503Orientation.signs 8 0x93212130321021877296978387a187319231a84071a89384918487a3a341403184a043104398403184a043104031439884a0431040a1a041)) = box17503_2_gram784_run0 := by decide +kernel

private def box17503_2_gram784_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram784_run0.bind (run row17503Orientation.signs 8 0x93212130321021877296978387a187319231a84071a89384918487a3a341403184a0431043984031))).map Grid.toRows)
private def box17503_2_gram784_run8 : Option (Grid 11) := box17503_2_gram784_run8Rows.map Grid.ofRows
private theorem box17503_2_gram784_run8_eq : (box17503_2_gram784_run0.bind (run row17503Orientation.signs 8 0x93212130321021877296978387a187319231a84071a89384918487a3a341403184a0431043984031)) = box17503_2_gram784_run8 := by decide +kernel

private def box17503_2_gram784_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram784_run8.bind (run row17503Orientation.signs 8 0x93212130321021877296978387a187319231a84071a89384))).map Grid.toRows)
private def box17503_2_gram784_run16 : Option (Grid 11) := box17503_2_gram784_run16Rows.map Grid.ofRows
private theorem box17503_2_gram784_run16_eq : (box17503_2_gram784_run8.bind (run row17503Orientation.signs 8 0x93212130321021877296978387a187319231a84071a89384)) = box17503_2_gram784_run16 := by decide +kernel

private def box17503_2_gram784_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram784_run16.bind (run row17503Orientation.signs 4 0x9321213032102187))).map Grid.toRows)
private def box17503_2_gram784_run24 : Option (Grid 11) := box17503_2_gram784_run24Rows.map Grid.ofRows
private theorem box17503_2_gram784_run24_eq : (box17503_2_gram784_run16.bind (run row17503Orientation.signs 4 0x9321213032102187)) = box17503_2_gram784_run24 := by decide +kernel

private theorem box17503_2_gram784_run : box17503_2_gram782_right.bind (run row17503Orientation.signs 28 0x93212130321021877296978387a187319231a84071a89384918487a3a341403184a043104398403184a043104031439884a0431040a1a041) = box17503_2_gram784_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x93212130321021877296978387a187319231a84071a89384918487a3a341403184a043104398403184a043104031439884a0431040a1a041 box17503_2_gram784_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x93212130321021877296978387a187319231a84071a89384918487a3a341403184a0431043984031 box17503_2_gram784_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x93212130321021877296978387a187319231a84071a89384 box17503_2_gram784_run16_eq (box17503_2_gram784_run24_eq)))

def box17503_2_gram784 : Tree 11 := .close 28 0x93212130321021877296978387a187319231a84071a89384918487a3a341403184a043104398403184a043104031439884a0431040a1a041
private theorem box17503_2_gram784_checked : box17503_2_gram784.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram782_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram784_run (by decide +kernel)

def box17503_2_gram782 : Tree 11 := .split 3 0xa081a083a381 1 10 (118038431887946) box17503_2_gram783 box17503_2_gram784
private theorem box17503_2_gram782_checked : box17503_2_gram782.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram772_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram782_run box17503_2_gram782_left_eq box17503_2_gram782_right_eq box17503_2_gram783_checked box17503_2_gram784_checked

def box17503_2_gram772 : Tree 11 := .split 1 0x8031 8 10 (-14746568900761) box17503_2_gram773 box17503_2_gram782
theorem box17503_2_gram772_checked : box17503_2_gram772.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram771_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram772_run box17503_2_gram772_left_eq box17503_2_gram772_right_eq box17503_2_gram773_checked box17503_2_gram782_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
