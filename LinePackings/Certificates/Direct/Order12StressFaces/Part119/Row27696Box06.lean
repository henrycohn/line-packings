module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27696 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27696_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27696Pattern row27696Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box27696_6_start : Option (Grid 12) := box27696_6_startRows.map Grid.ofRows
private theorem box27696_6_start_eq : (some (angleStart row27696Pattern row27696Cuts (206373934487043, 206743370393976))) = box27696_6_start := by decide +kernel

private def box27696_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_6_start.bind (run row27696Orientation.signs 17 0x3210213032102130321021303210a6957395b3846184986385637681853143902130))).map Grid.toRows)
private def box27696_6_gram0_run0 : Option (Grid 12) := box27696_6_gram0_run0Rows.map Grid.ofRows
private theorem box27696_6_gram0_run0_eq : (box27696_6_start.bind (run row27696Orientation.signs 17 0x3210213032102130321021303210a6957395b3846184986385637681853143902130)) = box27696_6_gram0_run0 := by decide +kernel

private theorem box27696_6_gram0_run : box27696_6_start.bind (run row27696Orientation.signs 17 0x3210213032102130321021303210a6957395b3846184986385637681853143902130) = box27696_6_gram0_run0 :=
  box27696_6_gram0_run0_eq

private def box27696_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_6_gram0_run0 0 0 7 11 (-113270780847582) false).map Grid.toRows)
private def box27696_6_gram0_left : Option (Grid 12) := box27696_6_gram0_leftRows.map Grid.ofRows
private theorem box27696_6_gram0_left_eq : splitChild? row27696Orientation.signs box27696_6_gram0_run0 0 0 7 11 (-113270780847582) false = box27696_6_gram0_left := by decide +kernel

private def box27696_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_6_gram0_run0 0 0 7 11 (-113270780847582) true).map Grid.toRows)
private def box27696_6_gram0_right : Option (Grid 12) := box27696_6_gram0_rightRows.map Grid.ofRows
private theorem box27696_6_gram0_right_eq : splitChild? row27696Orientation.signs box27696_6_gram0_run0 0 0 7 11 (-113270780847582) true = box27696_6_gram0_right := by decide +kernel

private def box27696_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_6_gram0_left.bind (run row27696Orientation.signs 25 0x96b79753765375ba73b8b397b587b7969753765375ba73b885a7b397b587975375ba73b885a7b59375bab397b796b57676b2))).map Grid.toRows)
private def box27696_6_gram1_run0 : Option (Grid 12) := box27696_6_gram1_run0Rows.map Grid.ofRows
private theorem box27696_6_gram1_run0_eq : (box27696_6_gram0_left.bind (run row27696Orientation.signs 25 0x96b79753765375ba73b8b397b587b7969753765375ba73b885a7b397b587975375ba73b885a7b59375bab397b796b57676b2)) = box27696_6_gram1_run0 := by decide +kernel

private theorem box27696_6_gram1_run : box27696_6_gram0_left.bind (run row27696Orientation.signs 25 0x96b79753765375ba73b8b397b587b7969753765375ba73b885a7b397b587975375ba73b885a7b59375bab397b796b57676b2) = box27696_6_gram1_run0 :=
  box27696_6_gram1_run0_eq

def box27696_6_gram1 : Tree 12 := .close 25 0x96b79753765375ba73b8b397b587b7969753765375ba73b885a7b397b587975375ba73b885a7b59375bab397b796b57676b2
private theorem box27696_6_gram1_checked : box27696_6_gram1.checkToFrom row27696Orientation.signs (fun _ => false) box27696_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box27696_6_gram1_run (by decide +kernel)

private theorem box27696_6_gram2_run : box27696_6_gram0_right.bind (run row27696Orientation.signs 0 0x0) = box27696_6_gram0_right :=
  run_from_zero row27696Orientation.signs 0 box27696_6_gram0_right

private def box27696_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_6_gram0_right 0 0 6 7 (99553524653255) false).map Grid.toRows)
private def box27696_6_gram2_left : Option (Grid 12) := box27696_6_gram2_leftRows.map Grid.ofRows
private theorem box27696_6_gram2_left_eq : splitChild? row27696Orientation.signs box27696_6_gram0_right 0 0 6 7 (99553524653255) false = box27696_6_gram2_left := by decide +kernel

private def box27696_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_6_gram0_right 0 0 6 7 (99553524653255) true).map Grid.toRows)
private def box27696_6_gram2_right : Option (Grid 12) := box27696_6_gram2_rightRows.map Grid.ofRows
private theorem box27696_6_gram2_right_eq : splitChild? row27696Orientation.signs box27696_6_gram0_right 0 0 6 7 (99553524653255) true = box27696_6_gram2_right := by decide +kernel

private theorem box27696_6_gram3_run : box27696_6_gram2_left.bind (run row27696Orientation.signs 0 0x0) = box27696_6_gram2_left :=
  run_from_zero row27696Orientation.signs 0 box27696_6_gram2_left

private def box27696_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_6_gram2_left 0 0 7 11 (-67208691160181) false).map Grid.toRows)
private def box27696_6_gram3_left : Option (Grid 12) := box27696_6_gram3_leftRows.map Grid.ofRows
private theorem box27696_6_gram3_left_eq : splitChild? row27696Orientation.signs box27696_6_gram2_left 0 0 7 11 (-67208691160181) false = box27696_6_gram3_left := by decide +kernel

private def box27696_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_6_gram2_left 0 0 7 11 (-67208691160181) true).map Grid.toRows)
private def box27696_6_gram3_right : Option (Grid 12) := box27696_6_gram3_rightRows.map Grid.ofRows
private theorem box27696_6_gram3_right_eq : splitChild? row27696Orientation.signs box27696_6_gram2_left 0 0 7 11 (-67208691160181) true = box27696_6_gram3_right := by decide +kernel

private def box27696_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_6_gram3_left.bind (run row27696Orientation.signs 1 0xa8b7))).map Grid.toRows)
private def box27696_6_gram4_run0 : Option (Grid 12) := box27696_6_gram4_run0Rows.map Grid.ofRows
private theorem box27696_6_gram4_run0_eq : (box27696_6_gram3_left.bind (run row27696Orientation.signs 1 0xa8b7)) = box27696_6_gram4_run0 := by decide +kernel

private theorem box27696_6_gram4_run : box27696_6_gram3_left.bind (run row27696Orientation.signs 1 0xa8b7) = box27696_6_gram4_run0 :=
  box27696_6_gram4_run0_eq

private def box27696_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_6_gram4_run0 0 0 6 7 (60350063063017) false).map Grid.toRows)
private def box27696_6_gram4_left : Option (Grid 12) := box27696_6_gram4_leftRows.map Grid.ofRows
private theorem box27696_6_gram4_left_eq : splitChild? row27696Orientation.signs box27696_6_gram4_run0 0 0 6 7 (60350063063017) false = box27696_6_gram4_left := by decide +kernel

private def box27696_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_6_gram4_run0 0 0 6 7 (60350063063017) true).map Grid.toRows)
private def box27696_6_gram4_right : Option (Grid 12) := box27696_6_gram4_rightRows.map Grid.ofRows
private theorem box27696_6_gram4_right_eq : splitChild? row27696Orientation.signs box27696_6_gram4_run0 0 0 6 7 (60350063063017) true = box27696_6_gram4_right := by decide +kernel

private def box27696_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_6_gram4_left.bind (run row27696Orientation.signs 32 0xa3b895b6a895a365b593a673985385baa3b8b5a7a9b695b6a895a36575a3b593a6739853a65385baa3b8b5a7a9b695b6a895a36575a3b593a6739853a65385baa3b8b5a795b6a89575a3b593985395b685bab5a7a9b6a365b18475a3b593a673a653a3b895b6a865a365a67385bab5a7a36575a3b593a673a365a3b8b3767563a6877386))).map Grid.toRows)
private def box27696_6_gram5_run0 : Option (Grid 12) := box27696_6_gram5_run0Rows.map Grid.ofRows
private theorem box27696_6_gram5_run0_eq : (box27696_6_gram4_left.bind (run row27696Orientation.signs 32 0xa3b895b6a895a365b593a673985385baa3b8b5a7a9b695b6a895a36575a3b593a6739853a65385baa3b8b5a7a9b695b6a895a36575a3b593a6739853a65385baa3b8b5a795b6a89575a3b593985395b685bab5a7a9b6a365b18475a3b593a673a653a3b895b6a865a365a67385bab5a7a36575a3b593a673a365a3b8b3767563a6877386)) = box27696_6_gram5_run0 := by decide +kernel

private def box27696_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_6_gram5_run0.bind (run row27696Orientation.signs 32 0xa3b895b6a895a365b593a673985385baa3b8b5a7a9b695b6a895a36575a3b593a6739853a65385baa3b8b5a7a9b695b6a895a36575a3b593a6739853a65385baa3b8b5a7))).map Grid.toRows)
private def box27696_6_gram5_run32 : Option (Grid 12) := box27696_6_gram5_run32Rows.map Grid.ofRows
private theorem box27696_6_gram5_run32_eq : (box27696_6_gram5_run0.bind (run row27696Orientation.signs 32 0xa3b895b6a895a365b593a673985385baa3b8b5a7a9b695b6a895a36575a3b593a6739853a65385baa3b8b5a7a9b695b6a895a36575a3b593a6739853a65385baa3b8b5a7)) = box27696_6_gram5_run32 := by decide +kernel

private def box27696_6_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_6_gram5_run32.bind (run row27696Orientation.signs 2 0xa3b895b6))).map Grid.toRows)
private def box27696_6_gram5_run64 : Option (Grid 12) := box27696_6_gram5_run64Rows.map Grid.ofRows
private theorem box27696_6_gram5_run64_eq : (box27696_6_gram5_run32.bind (run row27696Orientation.signs 2 0xa3b895b6)) = box27696_6_gram5_run64 := by decide +kernel

private theorem box27696_6_gram5_run : box27696_6_gram4_left.bind (run row27696Orientation.signs 66 0xa3b895b6a895a365b593a673985385baa3b8b5a7a9b695b6a895a36575a3b593a6739853a65385baa3b8b5a7a9b695b6a895a36575a3b593a6739853a65385baa3b8b5a795b6a89575a3b593985395b685bab5a7a9b6a365b18475a3b593a673a653a3b895b6a865a365a67385bab5a7a36575a3b593a673a365a3b8b3767563a6877386) = box27696_6_gram5_run64 :=
  run_from_eq row27696Orientation.signs 32 34 0xa3b895b6a895a365b593a673985385baa3b8b5a7a9b695b6a895a36575a3b593a6739853a65385baa3b8b5a7a9b695b6a895a36575a3b593a6739853a65385baa3b8b5a795b6a89575a3b593985395b685bab5a7a9b6a365b18475a3b593a673a653a3b895b6a865a365a67385bab5a7a36575a3b593a673a365a3b8b3767563a6877386 box27696_6_gram5_run0_eq (run_from_eq row27696Orientation.signs 32 2 0xa3b895b6a895a365b593a673985385baa3b8b5a7a9b695b6a895a36575a3b593a6739853a65385baa3b8b5a7a9b695b6a895a36575a3b593a6739853a65385baa3b8b5a7 box27696_6_gram5_run32_eq (box27696_6_gram5_run64_eq))

private def box27696_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_6_gram5_run64 0 0 7 11 (-90239736003882) false).map Grid.toRows)
private def box27696_6_gram5_left : Option (Grid 12) := box27696_6_gram5_leftRows.map Grid.ofRows
private theorem box27696_6_gram5_left_eq : splitChild? row27696Orientation.signs box27696_6_gram5_run64 0 0 7 11 (-90239736003882) false = box27696_6_gram5_left := by decide +kernel

private def box27696_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_6_gram5_run64 0 0 7 11 (-90239736003882) true).map Grid.toRows)
private def box27696_6_gram5_right : Option (Grid 12) := box27696_6_gram5_rightRows.map Grid.ofRows
private theorem box27696_6_gram5_right_eq : splitChild? row27696Orientation.signs box27696_6_gram5_run64 0 0 7 11 (-90239736003882) true = box27696_6_gram5_right := by decide +kernel

private def box27696_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_6_gram5_left.bind (run row27696Orientation.signs 7 0x8765865385ba75baa8b7b5a7b587))).map Grid.toRows)
private def box27696_6_gram6_run0 : Option (Grid 12) := box27696_6_gram6_run0Rows.map Grid.ofRows
private theorem box27696_6_gram6_run0_eq : (box27696_6_gram5_left.bind (run row27696Orientation.signs 7 0x8765865385ba75baa8b7b5a7b587)) = box27696_6_gram6_run0 := by decide +kernel

private theorem box27696_6_gram6_run : box27696_6_gram5_left.bind (run row27696Orientation.signs 7 0x8765865385ba75baa8b7b5a7b587) = box27696_6_gram6_run0 :=
  box27696_6_gram6_run0_eq

def box27696_6_gram6 : Tree 12 := .close 7 0x8765865385ba75baa8b7b5a7b587
private theorem box27696_6_gram6_checked : box27696_6_gram6.checkToFrom row27696Orientation.signs (fun _ => false) box27696_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box27696_6_gram6_run (by decide +kernel)

private def box27696_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_6_gram5_right.bind (run row27696Orientation.signs 32 0x754175a971b8549898b784a7a497b187a9b697b695b6b796b5967186b576b1768176a49561859875a475759471949574975475a39183856375639853a6538653548176ba85ba63b953a9a3b8a8b7a6b754b7a9b697b695b6b576b37675a3b593a653))).map Grid.toRows)
private def box27696_6_gram7_run0 : Option (Grid 12) := box27696_6_gram7_run0Rows.map Grid.ofRows
private theorem box27696_6_gram7_run0_eq : (box27696_6_gram5_right.bind (run row27696Orientation.signs 32 0x754175a971b8549898b784a7a497b187a9b697b695b6b796b5967186b576b1768176a49561859875a475759471949574975475a39183856375639853a6538653548176ba85ba63b953a9a3b8a8b7a6b754b7a9b697b695b6b576b37675a3b593a653)) = box27696_6_gram7_run0 := by decide +kernel

private def box27696_6_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_6_gram7_run0.bind (run row27696Orientation.signs 17 0x754175a971b8549898b784a7a497b187a9b697b695b6b796b5967186b576b1768176))).map Grid.toRows)
private def box27696_6_gram7_run32 : Option (Grid 12) := box27696_6_gram7_run32Rows.map Grid.ofRows
private theorem box27696_6_gram7_run32_eq : (box27696_6_gram7_run0.bind (run row27696Orientation.signs 17 0x754175a971b8549898b784a7a497b187a9b697b695b6b796b5967186b576b1768176)) = box27696_6_gram7_run32 := by decide +kernel

private theorem box27696_6_gram7_run : box27696_6_gram5_right.bind (run row27696Orientation.signs 49 0x754175a971b8549898b784a7a497b187a9b697b695b6b796b5967186b576b1768176a49561859875a475759471949574975475a39183856375639853a6538653548176ba85ba63b953a9a3b8a8b7a6b754b7a9b697b695b6b576b37675a3b593a653) = box27696_6_gram7_run32 :=
  run_from_eq row27696Orientation.signs 32 17 0x754175a971b8549898b784a7a497b187a9b697b695b6b796b5967186b576b1768176a49561859875a475759471949574975475a39183856375639853a6538653548176ba85ba63b953a9a3b8a8b7a6b754b7a9b697b695b6b576b37675a3b593a653 box27696_6_gram7_run0_eq (box27696_6_gram7_run32_eq)

def box27696_6_gram7 : Tree 12 := .close 49 0x754175a971b8549898b784a7a497b187a9b697b695b6b796b5967186b576b1768176a49561859875a475759471949574975475a39183856375639853a6538653548176ba85ba63b953a9a3b8a8b7a6b754b7a9b697b695b6b576b37675a3b593a653
private theorem box27696_6_gram7_checked : box27696_6_gram7.checkToFrom row27696Orientation.signs (fun _ => false) box27696_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box27696_6_gram7_run (by decide +kernel)

def box27696_6_gram5 : Tree 12 := .split 66 0xa3b895b6a895a365b593a673985385baa3b8b5a7a9b695b6a895a36575a3b593a6739853a65385baa3b8b5a7a9b695b6a895a36575a3b593a6739853a65385baa3b8b5a795b6a89575a3b593985395b685bab5a7a9b6a365b18475a3b593a673a653a3b895b6a865a365a67385bab5a7a36575a3b593a673a365a3b8b3767563a6877386 7 11 (-90239736003882) box27696_6_gram6 box27696_6_gram7
private theorem box27696_6_gram5_checked : box27696_6_gram5.checkToFrom row27696Orientation.signs (fun _ => false) box27696_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box27696_6_gram5_run box27696_6_gram5_left_eq box27696_6_gram5_right_eq box27696_6_gram6_checked box27696_6_gram7_checked

private def box27696_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_6_gram4_right.bind (run row27696Orientation.signs 8 0x32102130b365b5933276b3657386b576))).map Grid.toRows)
private def box27696_6_gram8_run0 : Option (Grid 12) := box27696_6_gram8_run0Rows.map Grid.ofRows
private theorem box27696_6_gram8_run0_eq : (box27696_6_gram4_right.bind (run row27696Orientation.signs 8 0x32102130b365b5933276b3657386b576)) = box27696_6_gram8_run0 := by decide +kernel

private theorem box27696_6_gram8_run : box27696_6_gram4_right.bind (run row27696Orientation.signs 8 0x32102130b365b5933276b3657386b576) = box27696_6_gram8_run0 :=
  box27696_6_gram8_run0_eq

private def box27696_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_6_gram8_run0 0 0 7 11 (-90239736003882) false).map Grid.toRows)
private def box27696_6_gram8_left : Option (Grid 12) := box27696_6_gram8_leftRows.map Grid.ofRows
private theorem box27696_6_gram8_left_eq : splitChild? row27696Orientation.signs box27696_6_gram8_run0 0 0 7 11 (-90239736003882) false = box27696_6_gram8_left := by decide +kernel

private def box27696_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_6_gram8_run0 0 0 7 11 (-90239736003882) true).map Grid.toRows)
private def box27696_6_gram8_right : Option (Grid 12) := box27696_6_gram8_rightRows.map Grid.ofRows
private theorem box27696_6_gram8_right_eq : splitChild? row27696Orientation.signs box27696_6_gram8_run0 0 0 7 11 (-90239736003882) true = box27696_6_gram8_right := by decide +kernel

private def box27696_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_6_gram8_left.bind (run row27696Orientation.signs 32 0xa920a287a9b692a6a0969074a6739753a653607270626031403175ba63a953a973b882b7b3a743a7b587a9b6b296a386a895a395439561856375709495a392a3a673856398539753a653865376535481403132a075ba63b985a953a973b884a7b3a743a7b587a9b695b698a692a6a386a3956375a673a86385639853a653865375ba63b985a953a973b8a4b7b3a7b587a287a9b695b698a6a386a673a86385639853a653a49075ba63b985a953a973b8a09882b7b3a7b58795b698a6a3869276a673a86385639853a6538261213075ba63b985a953a973b8b3a7b58798a6a3863276a895a09580956185a67350739853a6537062a0515041603175ba85a9a3b873b8b3a8b3a7b587a386a18698a5a895a39573856185a3659853a653548185ba75baa3b8a8b7a6b7b576b36597b4b593))).map Grid.toRows)
private def box27696_6_gram9_run0 : Option (Grid 12) := box27696_6_gram9_run0Rows.map Grid.ofRows
private theorem box27696_6_gram9_run0_eq : (box27696_6_gram8_left.bind (run row27696Orientation.signs 32 0xa920a287a9b692a6a0969074a6739753a653607270626031403175ba63a953a973b882b7b3a743a7b587a9b6b296a386a895a395439561856375709495a392a3a673856398539753a653865376535481403132a075ba63b985a953a973b884a7b3a743a7b587a9b695b698a692a6a386a3956375a673a86385639853a653865375ba63b985a953a973b8a4b7b3a7b587a287a9b695b698a6a386a673a86385639853a653a49075ba63b985a953a973b8a09882b7b3a7b58795b698a6a3869276a673a86385639853a6538261213075ba63b985a953a973b8b3a7b58798a6a3863276a895a09580956185a67350739853a6537062a0515041603175ba85a9a3b873b8b3a8b3a7b587a386a18698a5a895a39573856185a3659853a653548185ba75baa3b8a8b7a6b7b576b36597b4b593)) = box27696_6_gram9_run0 := by decide +kernel

private def box27696_6_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_6_gram9_run0.bind (run row27696Orientation.signs 32 0xa920a287a9b692a6a0969074a6739753a653607270626031403175ba63a953a973b882b7b3a743a7b587a9b6b296a386a895a395439561856375709495a392a3a673856398539753a653865376535481403132a075ba63b985a953a973b884a7b3a743a7b587a9b695b698a692a6a386a3956375a673a86385639853a653865375ba63b985a953a973b8a4b7b3a7b587a287a9b695b698a6a386a673a86385639853a653a49075ba63b985a953a973b8a09882b7b3a7b58795b698a6a3869276a673a86385639853a6538261213075ba63b985a953a973b8b3a7b58798a6a3863276a895a09580956185a67350739853))).map Grid.toRows)
private def box27696_6_gram9_run32 : Option (Grid 12) := box27696_6_gram9_run32Rows.map Grid.ofRows
private theorem box27696_6_gram9_run32_eq : (box27696_6_gram9_run0.bind (run row27696Orientation.signs 32 0xa920a287a9b692a6a0969074a6739753a653607270626031403175ba63a953a973b882b7b3a743a7b587a9b6b296a386a895a395439561856375709495a392a3a673856398539753a653865376535481403132a075ba63b985a953a973b884a7b3a743a7b587a9b695b698a692a6a386a3956375a673a86385639853a653865375ba63b985a953a973b8a4b7b3a7b587a287a9b695b698a6a386a673a86385639853a653a49075ba63b985a953a973b8a09882b7b3a7b58795b698a6a3869276a673a86385639853a6538261213075ba63b985a953a973b8b3a7b58798a6a3863276a895a09580956185a67350739853)) = box27696_6_gram9_run32 := by decide +kernel

private def box27696_6_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_6_gram9_run32.bind (run row27696Orientation.signs 32 0xa920a287a9b692a6a0969074a6739753a653607270626031403175ba63a953a973b882b7b3a743a7b587a9b6b296a386a895a395439561856375709495a392a3a673856398539753a653865376535481403132a075ba63b985a953a973b884a7b3a743a7b587a9b695b698a692a6a386a3956375a673a86385639853a653865375ba63b985a953a973b8a4b7b3a7b587a287a9b695b698a6a386a673a86385639853a653a49075ba63b985a953a973b8))).map Grid.toRows)
private def box27696_6_gram9_run64 : Option (Grid 12) := box27696_6_gram9_run64Rows.map Grid.ofRows
private theorem box27696_6_gram9_run64_eq : (box27696_6_gram9_run32.bind (run row27696Orientation.signs 32 0xa920a287a9b692a6a0969074a6739753a653607270626031403175ba63a953a973b882b7b3a743a7b587a9b6b296a386a895a395439561856375709495a392a3a673856398539753a653865376535481403132a075ba63b985a953a973b884a7b3a743a7b587a9b695b698a692a6a386a3956375a673a86385639853a653865375ba63b985a953a973b8a4b7b3a7b587a287a9b695b698a6a386a673a86385639853a653a49075ba63b985a953a973b8)) = box27696_6_gram9_run64 := by decide +kernel

private def box27696_6_gram9_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_6_gram9_run64.bind (run row27696Orientation.signs 32 0xa920a287a9b692a6a0969074a6739753a653607270626031403175ba63a953a973b882b7b3a743a7b587a9b6b296a386a895a395439561856375709495a392a3a673856398539753a653865376535481403132a075ba63b985a953a973b884a7b3a743a7b587a9b695b698a692a6a386))).map Grid.toRows)
private def box27696_6_gram9_run96 : Option (Grid 12) := box27696_6_gram9_run96Rows.map Grid.ofRows
private theorem box27696_6_gram9_run96_eq : (box27696_6_gram9_run64.bind (run row27696Orientation.signs 32 0xa920a287a9b692a6a0969074a6739753a653607270626031403175ba63a953a973b882b7b3a743a7b587a9b6b296a386a895a395439561856375709495a392a3a673856398539753a653865376535481403132a075ba63b985a953a973b884a7b3a743a7b587a9b695b698a692a6a386)) = box27696_6_gram9_run96 := by decide +kernel

private def box27696_6_gram9_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_6_gram9_run96.bind (run row27696Orientation.signs 24 0xa920a287a9b692a6a0969074a6739753a653607270626031403175ba63a953a973b882b7b3a743a7b587a9b6b296a386))).map Grid.toRows)
private def box27696_6_gram9_run128 : Option (Grid 12) := box27696_6_gram9_run128Rows.map Grid.ofRows
private theorem box27696_6_gram9_run128_eq : (box27696_6_gram9_run96.bind (run row27696Orientation.signs 24 0xa920a287a9b692a6a0969074a6739753a653607270626031403175ba63a953a973b882b7b3a743a7b587a9b6b296a386)) = box27696_6_gram9_run128 := by decide +kernel

private theorem box27696_6_gram9_run : box27696_6_gram8_left.bind (run row27696Orientation.signs 152 0xa920a287a9b692a6a0969074a6739753a653607270626031403175ba63a953a973b882b7b3a743a7b587a9b6b296a386a895a395439561856375709495a392a3a673856398539753a653865376535481403132a075ba63b985a953a973b884a7b3a743a7b587a9b695b698a692a6a386a3956375a673a86385639853a653865375ba63b985a953a973b8a4b7b3a7b587a287a9b695b698a6a386a673a86385639853a653a49075ba63b985a953a973b8a09882b7b3a7b58795b698a6a3869276a673a86385639853a6538261213075ba63b985a953a973b8b3a7b58798a6a3863276a895a09580956185a67350739853a6537062a0515041603175ba85a9a3b873b8b3a8b3a7b587a386a18698a5a895a39573856185a3659853a653548185ba75baa3b8a8b7a6b7b576b36597b4b593) = box27696_6_gram9_run128 :=
  run_from_eq row27696Orientation.signs 32 120 0xa920a287a9b692a6a0969074a6739753a653607270626031403175ba63a953a973b882b7b3a743a7b587a9b6b296a386a895a395439561856375709495a392a3a673856398539753a653865376535481403132a075ba63b985a953a973b884a7b3a743a7b587a9b695b698a692a6a386a3956375a673a86385639853a653865375ba63b985a953a973b8a4b7b3a7b587a287a9b695b698a6a386a673a86385639853a653a49075ba63b985a953a973b8a09882b7b3a7b58795b698a6a3869276a673a86385639853a6538261213075ba63b985a953a973b8b3a7b58798a6a3863276a895a09580956185a67350739853a6537062a0515041603175ba85a9a3b873b8b3a8b3a7b587a386a18698a5a895a39573856185a3659853a653548185ba75baa3b8a8b7a6b7b576b36597b4b593 box27696_6_gram9_run0_eq (run_from_eq row27696Orientation.signs 32 88 0xa920a287a9b692a6a0969074a6739753a653607270626031403175ba63a953a973b882b7b3a743a7b587a9b6b296a386a895a395439561856375709495a392a3a673856398539753a653865376535481403132a075ba63b985a953a973b884a7b3a743a7b587a9b695b698a692a6a386a3956375a673a86385639853a653865375ba63b985a953a973b8a4b7b3a7b587a287a9b695b698a6a386a673a86385639853a653a49075ba63b985a953a973b8a09882b7b3a7b58795b698a6a3869276a673a86385639853a6538261213075ba63b985a953a973b8b3a7b58798a6a3863276a895a09580956185a67350739853 box27696_6_gram9_run32_eq (run_from_eq row27696Orientation.signs 32 56 0xa920a287a9b692a6a0969074a6739753a653607270626031403175ba63a953a973b882b7b3a743a7b587a9b6b296a386a895a395439561856375709495a392a3a673856398539753a653865376535481403132a075ba63b985a953a973b884a7b3a743a7b587a9b695b698a692a6a386a3956375a673a86385639853a653865375ba63b985a953a973b8a4b7b3a7b587a287a9b695b698a6a386a673a86385639853a653a49075ba63b985a953a973b8 box27696_6_gram9_run64_eq (run_from_eq row27696Orientation.signs 32 24 0xa920a287a9b692a6a0969074a6739753a653607270626031403175ba63a953a973b882b7b3a743a7b587a9b6b296a386a895a395439561856375709495a392a3a673856398539753a653865376535481403132a075ba63b985a953a973b884a7b3a743a7b587a9b695b698a692a6a386 box27696_6_gram9_run96_eq (box27696_6_gram9_run128_eq))))

def box27696_6_gram9 : Tree 12 := .close 152 0xa920a287a9b692a6a0969074a6739753a653607270626031403175ba63a953a973b882b7b3a743a7b587a9b6b296a386a895a395439561856375709495a392a3a673856398539753a653865376535481403132a075ba63b985a953a973b884a7b3a743a7b587a9b695b698a692a6a386a3956375a673a86385639853a653865375ba63b985a953a973b8a4b7b3a7b587a287a9b695b698a6a386a673a86385639853a653a49075ba63b985a953a973b8a09882b7b3a7b58795b698a6a3869276a673a86385639853a6538261213075ba63b985a953a973b8b3a7b58798a6a3863276a895a09580956185a67350739853a6537062a0515041603175ba85a9a3b873b8b3a8b3a7b587a386a18698a5a895a39573856185a3659853a653548185ba75baa3b8a8b7a6b7b576b36597b4b593
private theorem box27696_6_gram9_checked : box27696_6_gram9.checkToFrom row27696Orientation.signs (fun _ => false) box27696_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box27696_6_gram9_run (by decide +kernel)

private def box27696_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_6_gram8_right.bind (run row27696Orientation.signs 5 0xa39585baa3b8a8b782b7))).map Grid.toRows)
private def box27696_6_gram10_run0 : Option (Grid 12) := box27696_6_gram10_run0Rows.map Grid.ofRows
private theorem box27696_6_gram10_run0_eq : (box27696_6_gram8_right.bind (run row27696Orientation.signs 5 0xa39585baa3b8a8b782b7)) = box27696_6_gram10_run0 := by decide +kernel

private theorem box27696_6_gram10_run : box27696_6_gram8_right.bind (run row27696Orientation.signs 5 0xa39585baa3b8a8b782b7) = box27696_6_gram10_run0 :=
  box27696_6_gram10_run0_eq

private def box27696_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_6_gram10_run0 0 0 6 7 (79951793858136) false).map Grid.toRows)
private def box27696_6_gram10_left : Option (Grid 12) := box27696_6_gram10_leftRows.map Grid.ofRows
private theorem box27696_6_gram10_left_eq : splitChild? row27696Orientation.signs box27696_6_gram10_run0 0 0 6 7 (79951793858136) false = box27696_6_gram10_left := by decide +kernel

private def box27696_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_6_gram10_run0 0 0 6 7 (79951793858136) true).map Grid.toRows)
private def box27696_6_gram10_right : Option (Grid 12) := box27696_6_gram10_rightRows.map Grid.ofRows
private theorem box27696_6_gram10_right_eq : splitChild? row27696Orientation.signs box27696_6_gram10_run0 0 0 6 7 (79951793858136) true = box27696_6_gram10_right := by decide +kernel

private def box27696_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_6_gram10_left.bind (run row27696Orientation.signs 32 0x7196917661a571957194a174917475a3a471a19097407130613073b8a4b795b6b396b5769176a165a065719470949174907475a36083a07370625061b490974071306130631073b8b3969186b07661856083b0739863856398537062a4906130631085baa08795b6b576b3766185a06575a360835083b072807260727062603185ba82b7a9b6b5a67386b5766185a365709475a385637563a65382baa3b8a6b786b7a68797b67386b376b276))).map Grid.toRows)
private def box27696_6_gram11_run0 : Option (Grid 12) := box27696_6_gram11_run0Rows.map Grid.ofRows
private theorem box27696_6_gram11_run0_eq : (box27696_6_gram10_left.bind (run row27696Orientation.signs 32 0x7196917661a571957194a174917475a3a471a19097407130613073b8a4b795b6b396b5769176a165a065719470949174907475a36083a07370625061b490974071306130631073b8b3969186b07661856083b0739863856398537062a4906130631085baa08795b6b576b3766185a06575a360835083b072807260727062603185ba82b7a9b6b5a67386b5766185a365709475a385637563a65382baa3b8a6b786b7a68797b67386b376b276)) = box27696_6_gram11_run0 := by decide +kernel

private def box27696_6_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_6_gram11_run0.bind (run row27696Orientation.signs 32 0x7196917661a571957194a174917475a3a471a19097407130613073b8a4b795b6b396b5769176a165a065719470949174907475a36083a07370625061b490974071306130631073b8b3969186b07661856083b0739863856398537062a4906130631085baa08795b6b576b376))).map Grid.toRows)
private def box27696_6_gram11_run32 : Option (Grid 12) := box27696_6_gram11_run32Rows.map Grid.ofRows
private theorem box27696_6_gram11_run32_eq : (box27696_6_gram11_run0.bind (run row27696Orientation.signs 32 0x7196917661a571957194a174917475a3a471a19097407130613073b8a4b795b6b396b5769176a165a065719470949174907475a36083a07370625061b490974071306130631073b8b3969186b07661856083b0739863856398537062a4906130631085baa08795b6b576b376)) = box27696_6_gram11_run32 := by decide +kernel

private def box27696_6_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_6_gram11_run32.bind (run row27696Orientation.signs 22 0x7196917661a571957194a174917475a3a471a19097407130613073b8a4b795b6b396b5769176a165a0657194))).map Grid.toRows)
private def box27696_6_gram11_run64 : Option (Grid 12) := box27696_6_gram11_run64Rows.map Grid.ofRows
private theorem box27696_6_gram11_run64_eq : (box27696_6_gram11_run32.bind (run row27696Orientation.signs 22 0x7196917661a571957194a174917475a3a471a19097407130613073b8a4b795b6b396b5769176a165a0657194)) = box27696_6_gram11_run64 := by decide +kernel

private theorem box27696_6_gram11_run : box27696_6_gram10_left.bind (run row27696Orientation.signs 86 0x7196917661a571957194a174917475a3a471a19097407130613073b8a4b795b6b396b5769176a165a065719470949174907475a36083a07370625061b490974071306130631073b8b3969186b07661856083b0739863856398537062a4906130631085baa08795b6b576b3766185a06575a360835083b072807260727062603185ba82b7a9b6b5a67386b5766185a365709475a385637563a65382baa3b8a6b786b7a68797b67386b376b276) = box27696_6_gram11_run64 :=
  run_from_eq row27696Orientation.signs 32 54 0x7196917661a571957194a174917475a3a471a19097407130613073b8a4b795b6b396b5769176a165a065719470949174907475a36083a07370625061b490974071306130631073b8b3969186b07661856083b0739863856398537062a4906130631085baa08795b6b576b3766185a06575a360835083b072807260727062603185ba82b7a9b6b5a67386b5766185a365709475a385637563a65382baa3b8a6b786b7a68797b67386b376b276 box27696_6_gram11_run0_eq (run_from_eq row27696Orientation.signs 32 22 0x7196917661a571957194a174917475a3a471a19097407130613073b8a4b795b6b396b5769176a165a065719470949174907475a36083a07370625061b490974071306130631073b8b3969186b07661856083b0739863856398537062a4906130631085baa08795b6b576b376 box27696_6_gram11_run32_eq (box27696_6_gram11_run64_eq))

def box27696_6_gram11 : Tree 12 := .close 86 0x7196917661a571957194a174917475a3a471a19097407130613073b8a4b795b6b396b5769176a165a065719470949174907475a36083a07370625061b490974071306130631073b8b3969186b07661856083b0739863856398537062a4906130631085baa08795b6b576b3766185a06575a360835083b072807260727062603185ba82b7a9b6b5a67386b5766185a365709475a385637563a65382baa3b8a6b786b7a68797b67386b376b276
private theorem box27696_6_gram11_checked : box27696_6_gram11.checkToFrom row27696Orientation.signs (fun _ => false) box27696_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box27696_6_gram11_run (by decide +kernel)

private def box27696_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_6_gram10_right.bind (run row27696Orientation.signs 32 0x9031913090769174607271627062903197402130321091a57094a193608370628091903140312130321043a791a5a1749174608371624391809121303210a3b8a4b7327691749173a4b2b3a27162428121303210a3b8a28773868276327673856185b36585639853213085ba75ba82ba86b742b797b6b576b2763276))).map Grid.toRows)
private def box27696_6_gram12_run0 : Option (Grid 12) := box27696_6_gram12_run0Rows.map Grid.ofRows
private theorem box27696_6_gram12_run0_eq : (box27696_6_gram10_right.bind (run row27696Orientation.signs 32 0x9031913090769174607271627062903197402130321091a57094a193608370628091903140312130321043a791a5a1749174608371624391809121303210a3b8a4b7327691749173a4b2b3a27162428121303210a3b8a28773868276327673856185b36585639853213085ba75ba82ba86b742b797b6b576b2763276)) = box27696_6_gram12_run0 := by decide +kernel

private def box27696_6_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_6_gram12_run0.bind (run row27696Orientation.signs 30 0x9031913090769174607271627062903197402130321091a57094a193608370628091903140312130321043a791a5a174917460837162439180912130))).map Grid.toRows)
private def box27696_6_gram12_run32 : Option (Grid 12) := box27696_6_gram12_run32Rows.map Grid.ofRows
private theorem box27696_6_gram12_run32_eq : (box27696_6_gram12_run0.bind (run row27696Orientation.signs 30 0x9031913090769174607271627062903197402130321091a57094a193608370628091903140312130321043a791a5a174917460837162439180912130)) = box27696_6_gram12_run32 := by decide +kernel

private theorem box27696_6_gram12_run : box27696_6_gram10_right.bind (run row27696Orientation.signs 62 0x9031913090769174607271627062903197402130321091a57094a193608370628091903140312130321043a791a5a1749174608371624391809121303210a3b8a4b7327691749173a4b2b3a27162428121303210a3b8a28773868276327673856185b36585639853213085ba75ba82ba86b742b797b6b576b2763276) = box27696_6_gram12_run32 :=
  run_from_eq row27696Orientation.signs 32 30 0x9031913090769174607271627062903197402130321091a57094a193608370628091903140312130321043a791a5a1749174608371624391809121303210a3b8a4b7327691749173a4b2b3a27162428121303210a3b8a28773868276327673856185b36585639853213085ba75ba82ba86b742b797b6b576b2763276 box27696_6_gram12_run0_eq (box27696_6_gram12_run32_eq)

def box27696_6_gram12 : Tree 12 := .close 62 0x9031913090769174607271627062903197402130321091a57094a193608370628091903140312130321043a791a5a1749174608371624391809121303210a3b8a4b7327691749173a4b2b3a27162428121303210a3b8a28773868276327673856185b36585639853213085ba75ba82ba86b742b797b6b576b2763276
private theorem box27696_6_gram12_checked : box27696_6_gram12.checkToFrom row27696Orientation.signs (fun _ => false) box27696_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box27696_6_gram12_run (by decide +kernel)

def box27696_6_gram10 : Tree 12 := .split 5 0xa39585baa3b8a8b782b7 6 7 (79951793858136) box27696_6_gram11 box27696_6_gram12
private theorem box27696_6_gram10_checked : box27696_6_gram10.checkToFrom row27696Orientation.signs (fun _ => false) box27696_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box27696_6_gram10_run box27696_6_gram10_left_eq box27696_6_gram10_right_eq box27696_6_gram11_checked box27696_6_gram12_checked

def box27696_6_gram8 : Tree 12 := .split 8 0x32102130b365b5933276b3657386b576 7 11 (-90239736003882) box27696_6_gram9 box27696_6_gram10
private theorem box27696_6_gram8_checked : box27696_6_gram8.checkToFrom row27696Orientation.signs (fun _ => false) box27696_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box27696_6_gram8_run box27696_6_gram8_left_eq box27696_6_gram8_right_eq box27696_6_gram9_checked box27696_6_gram10_checked

def box27696_6_gram4 : Tree 12 := .split 1 0xa8b7 6 7 (60350063063017) box27696_6_gram5 box27696_6_gram8
private theorem box27696_6_gram4_checked : box27696_6_gram4.checkToFrom row27696Orientation.signs (fun _ => false) box27696_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box27696_6_gram4_run box27696_6_gram4_left_eq box27696_6_gram4_right_eq box27696_6_gram5_checked box27696_6_gram8_checked

private def box27696_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_6_gram3_right.bind (run row27696Orientation.signs 13 0xa8b7b7a8a8b7b7a8a8b7b7a8a8b7b7a8a8b7b7a8a8b7b7a8a8b7))).map Grid.toRows)
private def box27696_6_gram13_run0 : Option (Grid 12) := box27696_6_gram13_run0Rows.map Grid.ofRows
private theorem box27696_6_gram13_run0_eq : (box27696_6_gram3_right.bind (run row27696Orientation.signs 13 0xa8b7b7a8a8b7b7a8a8b7b7a8a8b7b7a8a8b7b7a8a8b7b7a8a8b7)) = box27696_6_gram13_run0 := by decide +kernel

private theorem box27696_6_gram13_run : box27696_6_gram3_right.bind (run row27696Orientation.signs 13 0xa8b7b7a8a8b7b7a8a8b7b7a8a8b7b7a8a8b7b7a8a8b7b7a8a8b7) = box27696_6_gram13_run0 :=
  box27696_6_gram13_run0_eq

def box27696_6_gram13 : Tree 12 := .close 13 0xa8b7b7a8a8b7b7a8a8b7b7a8a8b7b7a8a8b7b7a8a8b7b7a8a8b7
private theorem box27696_6_gram13_checked : box27696_6_gram13.checkToFrom row27696Orientation.signs (fun _ => false) box27696_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box27696_6_gram13_run (by decide +kernel)

def box27696_6_gram3 : Tree 12 := .split 0 0x0 7 11 (-67208691160181) box27696_6_gram4 box27696_6_gram13
private theorem box27696_6_gram3_checked : box27696_6_gram3.checkToFrom row27696Orientation.signs (fun _ => false) box27696_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box27696_6_gram3_run box27696_6_gram3_left_eq box27696_6_gram3_right_eq box27696_6_gram4_checked box27696_6_gram13_checked

private def box27696_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_6_gram2_right.bind (run row27696Orientation.signs 6 0xb365b593b3657186b576a672))).map Grid.toRows)
private def box27696_6_gram14_run0 : Option (Grid 12) := box27696_6_gram14_run0Rows.map Grid.ofRows
private theorem box27696_6_gram14_run0_eq : (box27696_6_gram2_right.bind (run row27696Orientation.signs 6 0xb365b593b3657186b576a672)) = box27696_6_gram14_run0 := by decide +kernel

private theorem box27696_6_gram14_run : box27696_6_gram2_right.bind (run row27696Orientation.signs 6 0xb365b593b3657186b576a672) = box27696_6_gram14_run0 :=
  box27696_6_gram14_run0_eq

private def box27696_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_6_gram14_run0 0 0 7 11 (-67208691160181) false).map Grid.toRows)
private def box27696_6_gram14_left : Option (Grid 12) := box27696_6_gram14_leftRows.map Grid.ofRows
private theorem box27696_6_gram14_left_eq : splitChild? row27696Orientation.signs box27696_6_gram14_run0 0 0 7 11 (-67208691160181) false = box27696_6_gram14_left := by decide +kernel

private def box27696_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_6_gram14_run0 0 0 7 11 (-67208691160181) true).map Grid.toRows)
private def box27696_6_gram14_right : Option (Grid 12) := box27696_6_gram14_rightRows.map Grid.ofRows
private theorem box27696_6_gram14_right_eq : splitChild? row27696Orientation.signs box27696_6_gram14_run0 0 0 7 11 (-67208691160181) true = box27696_6_gram14_right := by decide +kernel

private def box27696_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_6_gram14_left.bind (run row27696Orientation.signs 11 0xa3b873b86185b365a36585baa3b8a8b7b576b365b593))).map Grid.toRows)
private def box27696_6_gram15_run0 : Option (Grid 12) := box27696_6_gram15_run0Rows.map Grid.ofRows
private theorem box27696_6_gram15_run0_eq : (box27696_6_gram14_left.bind (run row27696Orientation.signs 11 0xa3b873b86185b365a36585baa3b8a8b7b576b365b593)) = box27696_6_gram15_run0 := by decide +kernel

private theorem box27696_6_gram15_run : box27696_6_gram14_left.bind (run row27696Orientation.signs 11 0xa3b873b86185b365a36585baa3b8a8b7b576b365b593) = box27696_6_gram15_run0 :=
  box27696_6_gram15_run0_eq

private def box27696_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_6_gram15_run0 0 0 6 7 (134036349488507) false).map Grid.toRows)
private def box27696_6_gram15_left : Option (Grid 12) := box27696_6_gram15_leftRows.map Grid.ofRows
private theorem box27696_6_gram15_left_eq : splitChild? row27696Orientation.signs box27696_6_gram15_run0 0 0 6 7 (134036349488507) false = box27696_6_gram15_left := by decide +kernel

private def box27696_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_6_gram15_run0 0 0 6 7 (134036349488507) true).map Grid.toRows)
private def box27696_6_gram15_right : Option (Grid 12) := box27696_6_gram15_rightRows.map Grid.ofRows
private theorem box27696_6_gram15_right_eq : splitChild? row27696Orientation.signs box27696_6_gram15_run0 0 0 6 7 (134036349488507) true = box27696_6_gram15_right := by decide +kernel

private def box27696_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_6_gram15_left.bind (run row27696Orientation.signs 32 0x76212130321032b96187b29671869276975492a39753716276818671547153717351754154312130321032b9a3b861877186927681764395975492a3a86397536372736271628671547121303210a3b861873276a673a8636372716221303210a3b873b86187b3963276a6736372736271622130321021303210a395213075ba95b6b5763276))).map Grid.toRows)
private def box27696_6_gram16_run0 : Option (Grid 12) := box27696_6_gram16_run0Rows.map Grid.ofRows
private theorem box27696_6_gram16_run0_eq : (box27696_6_gram15_left.bind (run row27696Orientation.signs 32 0x76212130321032b96187b29671869276975492a39753716276818671547153717351754154312130321032b9a3b861877186927681764395975492a3a86397536372736271628671547121303210a3b861873276a673a8636372716221303210a3b873b86187b3963276a6736372736271622130321021303210a395213075ba95b6b5763276)) = box27696_6_gram16_run0 := by decide +kernel

private def box27696_6_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_6_gram16_run0.bind (run row27696Orientation.signs 32 0x76212130321032b96187b29671869276975492a39753716276818671547153717351754154312130321032b9a3b861877186927681764395975492a3a8639753637273627162))).map Grid.toRows)
private def box27696_6_gram16_run32 : Option (Grid 12) := box27696_6_gram16_run32Rows.map Grid.ofRows
private theorem box27696_6_gram16_run32_eq : (box27696_6_gram16_run0.bind (run row27696Orientation.signs 32 0x76212130321032b96187b29671869276975492a39753716276818671547153717351754154312130321032b9a3b861877186927681764395975492a3a8639753637273627162)) = box27696_6_gram16_run32 := by decide +kernel

private def box27696_6_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_6_gram16_run32.bind (run row27696Orientation.signs 3 0x762121303210))).map Grid.toRows)
private def box27696_6_gram16_run64 : Option (Grid 12) := box27696_6_gram16_run64Rows.map Grid.ofRows
private theorem box27696_6_gram16_run64_eq : (box27696_6_gram16_run32.bind (run row27696Orientation.signs 3 0x762121303210)) = box27696_6_gram16_run64 := by decide +kernel

private theorem box27696_6_gram16_run : box27696_6_gram15_left.bind (run row27696Orientation.signs 67 0x76212130321032b96187b29671869276975492a39753716276818671547153717351754154312130321032b9a3b861877186927681764395975492a3a86397536372736271628671547121303210a3b861873276a673a8636372716221303210a3b873b86187b3963276a6736372736271622130321021303210a395213075ba95b6b5763276) = box27696_6_gram16_run64 :=
  run_from_eq row27696Orientation.signs 32 35 0x76212130321032b96187b29671869276975492a39753716276818671547153717351754154312130321032b9a3b861877186927681764395975492a3a86397536372736271628671547121303210a3b861873276a673a8636372716221303210a3b873b86187b3963276a6736372736271622130321021303210a395213075ba95b6b5763276 box27696_6_gram16_run0_eq (run_from_eq row27696Orientation.signs 32 3 0x76212130321032b96187b29671869276975492a39753716276818671547153717351754154312130321032b9a3b861877186927681764395975492a3a8639753637273627162 box27696_6_gram16_run32_eq (box27696_6_gram16_run64_eq))

def box27696_6_gram16 : Tree 12 := .close 67 0x76212130321032b96187b29671869276975492a39753716276818671547153717351754154312130321032b9a3b861877186927681764395975492a3a86397536372736271628671547121303210a3b861873276a673a8636372716221303210a3b873b86187b3963276a6736372736271622130321021303210a395213075ba95b6b5763276
private theorem box27696_6_gram16_checked : box27696_6_gram16.checkToFrom row27696Orientation.signs (fun _ => false) box27696_6_gram15_left = true :=
  Tree.checkToFrom_close_eq box27696_6_gram16_run (by decide +kernel)

private def box27696_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_6_gram15_right.bind (run row27696Orientation.signs 1 0xb576))).map Grid.toRows)
private def box27696_6_gram17_run0 : Option (Grid 12) := box27696_6_gram17_run0Rows.map Grid.ofRows
private theorem box27696_6_gram17_run0_eq : (box27696_6_gram15_right.bind (run row27696Orientation.signs 1 0xb576)) = box27696_6_gram17_run0 := by decide +kernel

private theorem box27696_6_gram17_run : box27696_6_gram15_right.bind (run row27696Orientation.signs 1 0xb576) = box27696_6_gram17_run0 :=
  box27696_6_gram17_run0_eq

def box27696_6_gram17 : Tree 12 := .close 1 0xb576
private theorem box27696_6_gram17_checked : box27696_6_gram17.checkToFrom row27696Orientation.signs (fun _ => false) box27696_6_gram15_right = true :=
  Tree.checkToFrom_close_eq box27696_6_gram17_run (by decide +kernel)

def box27696_6_gram15 : Tree 12 := .split 11 0xa3b873b86185b365a36585baa3b8a8b7b576b365b593 6 7 (134036349488507) box27696_6_gram16 box27696_6_gram17
private theorem box27696_6_gram15_checked : box27696_6_gram15.checkToFrom row27696Orientation.signs (fun _ => false) box27696_6_gram14_left = true :=
  Tree.checkToFrom_split_eq box27696_6_gram15_run box27696_6_gram15_left_eq box27696_6_gram15_right_eq box27696_6_gram16_checked box27696_6_gram17_checked

private def box27696_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_6_gram14_right.bind (run row27696Orientation.signs 32 0x80428041403142b0b2a0431080b784a743a7b0a740a7a287b087a0957385b074a07450737062a05180516031a3b8b7a8b398a8b7a4b782b77586a1867385618550739853b072a0727062603185bab7a8a8b7a6b742b77586b576a395618585ba82baa4b8a3b873b8b7a8a8b7))).map Grid.toRows)
private def box27696_6_gram18_run0 : Option (Grid 12) := box27696_6_gram18_run0Rows.map Grid.ofRows
private theorem box27696_6_gram18_run0_eq : (box27696_6_gram14_right.bind (run row27696Orientation.signs 32 0x80428041403142b0b2a0431080b784a743a7b0a740a7a287b087a0957385b074a07450737062a05180516031a3b8b7a8b398a8b7a4b782b77586a1867385618550739853b072a0727062603185bab7a8a8b7a6b742b77586b576a395618585ba82baa4b8a3b873b8b7a8a8b7)) = box27696_6_gram18_run0 := by decide +kernel

private def box27696_6_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_6_gram18_run0.bind (run row27696Orientation.signs 22 0x80428041403142b0b2a0431080b784a743a7b0a740a7a287b087a0957385b074a07450737062a05180516031))).map Grid.toRows)
private def box27696_6_gram18_run32 : Option (Grid 12) := box27696_6_gram18_run32Rows.map Grid.ofRows
private theorem box27696_6_gram18_run32_eq : (box27696_6_gram18_run0.bind (run row27696Orientation.signs 22 0x80428041403142b0b2a0431080b784a743a7b0a740a7a287b087a0957385b074a07450737062a05180516031)) = box27696_6_gram18_run32 := by decide +kernel

private theorem box27696_6_gram18_run : box27696_6_gram14_right.bind (run row27696Orientation.signs 54 0x80428041403142b0b2a0431080b784a743a7b0a740a7a287b087a0957385b074a07450737062a05180516031a3b8b7a8b398a8b7a4b782b77586a1867385618550739853b072a0727062603185bab7a8a8b7a6b742b77586b576a395618585ba82baa4b8a3b873b8b7a8a8b7) = box27696_6_gram18_run32 :=
  run_from_eq row27696Orientation.signs 32 22 0x80428041403142b0b2a0431080b784a743a7b0a740a7a287b087a0957385b074a07450737062a05180516031a3b8b7a8b398a8b7a4b782b77586a1867385618550739853b072a0727062603185bab7a8a8b7a6b742b77586b576a395618585ba82baa4b8a3b873b8b7a8a8b7 box27696_6_gram18_run0_eq (box27696_6_gram18_run32_eq)

def box27696_6_gram18 : Tree 12 := .close 54 0x80428041403142b0b2a0431080b784a743a7b0a740a7a287b087a0957385b074a07450737062a05180516031a3b8b7a8b398a8b7a4b782b77586a1867385618550739853b072a0727062603185bab7a8a8b7a6b742b77586b576a395618585ba82baa4b8a3b873b8b7a8a8b7
private theorem box27696_6_gram18_checked : box27696_6_gram18.checkToFrom row27696Orientation.signs (fun _ => false) box27696_6_gram14_right = true :=
  Tree.checkToFrom_close_eq box27696_6_gram18_run (by decide +kernel)

def box27696_6_gram14 : Tree 12 := .split 6 0xb365b593b3657186b576a672 7 11 (-67208691160181) box27696_6_gram15 box27696_6_gram18
private theorem box27696_6_gram14_checked : box27696_6_gram14.checkToFrom row27696Orientation.signs (fun _ => false) box27696_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box27696_6_gram14_run box27696_6_gram14_left_eq box27696_6_gram14_right_eq box27696_6_gram15_checked box27696_6_gram18_checked

def box27696_6_gram2 : Tree 12 := .split 0 0x0 6 7 (99553524653255) box27696_6_gram3 box27696_6_gram14
private theorem box27696_6_gram2_checked : box27696_6_gram2.checkToFrom row27696Orientation.signs (fun _ => false) box27696_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27696_6_gram2_run box27696_6_gram2_left_eq box27696_6_gram2_right_eq box27696_6_gram3_checked box27696_6_gram14_checked

def box27696_6_gram0 : Tree 12 := .split 17 0x3210213032102130321021303210a6957395b3846184986385637681853143902130 7 11 (-113270780847582) box27696_6_gram1 box27696_6_gram2
private theorem box27696_6_gram0_checked : box27696_6_gram0.checkToFrom row27696Orientation.signs (fun _ => false) box27696_6_start = true :=
  Tree.checkToFrom_split_eq box27696_6_gram0_run box27696_6_gram0_left_eq box27696_6_gram0_right_eq box27696_6_gram1_checked box27696_6_gram2_checked

def box27696_6 : CoherenceTree 12 := .box box27696_6_gram0

theorem box27696_6_checked : box27696_6.withAngles row27696Pattern row27696Orientation.signs row27696Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27696Pattern) (s := row27696Orientation.signs) (cuts := row27696Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box27696_6_gram0)
    box27696_6_start_eq box27696_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
