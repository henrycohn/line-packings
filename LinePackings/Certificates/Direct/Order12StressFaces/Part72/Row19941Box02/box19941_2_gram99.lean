module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box02.Bounds

/-! # Gram checks for row 19941 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_2_gram99_run : box19941_2_gram1_right.bind (run row19941Orientation.signs 0 0x0) = box19941_2_gram1_right :=
  run_from_zero row19941Orientation.signs 0 box19941_2_gram1_right

private def box19941_2_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram1_right 0 0 4 11 (109511385614276) false).map Grid.toRows)
private def box19941_2_gram99_left : Option (Grid 12) := box19941_2_gram99_leftRows.map Grid.ofRows
private theorem box19941_2_gram99_left_eq : splitChild? row19941Orientation.signs box19941_2_gram1_right 0 0 4 11 (109511385614276) false = box19941_2_gram99_left := by decide +kernel

private def box19941_2_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram1_right 0 0 4 11 (109511385614276) true).map Grid.toRows)
private def box19941_2_gram99_right : Option (Grid 12) := box19941_2_gram99_rightRows.map Grid.ofRows
private theorem box19941_2_gram99_right_eq : splitChild? row19941Orientation.signs box19941_2_gram1_right 0 0 4 11 (109511385614276) true = box19941_2_gram99_right := by decide +kernel

private theorem box19941_2_gram100_run : box19941_2_gram99_left.bind (run row19941Orientation.signs 0 0x0) = box19941_2_gram99_left :=
  run_from_zero row19941Orientation.signs 0 box19941_2_gram99_left

private def box19941_2_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram99_left 0 0 1 11 (62096059921958) false).map Grid.toRows)
private def box19941_2_gram100_left : Option (Grid 12) := box19941_2_gram100_leftRows.map Grid.ofRows
private theorem box19941_2_gram100_left_eq : splitChild? row19941Orientation.signs box19941_2_gram99_left 0 0 1 11 (62096059921958) false = box19941_2_gram100_left := by decide +kernel

private def box19941_2_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram99_left 0 0 1 11 (62096059921958) true).map Grid.toRows)
private def box19941_2_gram100_right : Option (Grid 12) := box19941_2_gram100_rightRows.map Grid.ofRows
private theorem box19941_2_gram100_right_eq : splitChild? row19941Orientation.signs box19941_2_gram99_left 0 0 1 11 (62096059921958) true = box19941_2_gram100_right := by decide +kernel

private def box19941_2_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram100_left.bind (run row19941Orientation.signs 3 0x312032b5b231))).map Grid.toRows)
private def box19941_2_gram101_run0 : Option (Grid 12) := box19941_2_gram101_run0Rows.map Grid.ofRows
private theorem box19941_2_gram101_run0_eq : (box19941_2_gram100_left.bind (run row19941Orientation.signs 3 0x312032b5b231)) = box19941_2_gram101_run0 := by decide +kernel

private theorem box19941_2_gram101_run : box19941_2_gram100_left.bind (run row19941Orientation.signs 3 0x312032b5b231) = box19941_2_gram101_run0 :=
  box19941_2_gram101_run0_eq

def box19941_2_gram101 : Tree 12 := .close 3 0x312032b5b231
private theorem box19941_2_gram101_checked : box19941_2_gram101.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram100_left = true :=
  Tree.checkToFrom_close_eq box19941_2_gram101_run (by decide +kernel)

private theorem box19941_2_gram102_run : box19941_2_gram100_right.bind (run row19941Orientation.signs 0 0x0) = box19941_2_gram100_right :=
  run_from_zero row19941Orientation.signs 0 box19941_2_gram100_right

private def box19941_2_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram100_right 0 0 3 11 (-62096059921958) false).map Grid.toRows)
private def box19941_2_gram102_left : Option (Grid 12) := box19941_2_gram102_leftRows.map Grid.ofRows
private theorem box19941_2_gram102_left_eq : splitChild? row19941Orientation.signs box19941_2_gram100_right 0 0 3 11 (-62096059921958) false = box19941_2_gram102_left := by decide +kernel

private def box19941_2_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram100_right 0 0 3 11 (-62096059921958) true).map Grid.toRows)
private def box19941_2_gram102_right : Option (Grid 12) := box19941_2_gram102_rightRows.map Grid.ofRows
private theorem box19941_2_gram102_right_eq : splitChild? row19941Orientation.signs box19941_2_gram100_right 0 0 3 11 (-62096059921958) true = box19941_2_gram102_right := by decide +kernel

private theorem box19941_2_gram103_run : box19941_2_gram102_left.bind (run row19941Orientation.signs 0 0x0) = box19941_2_gram102_left :=
  run_from_zero row19941Orientation.signs 0 box19941_2_gram102_left

private def box19941_2_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram102_left 0 0 4 11 (62096059921958) false).map Grid.toRows)
private def box19941_2_gram103_left : Option (Grid 12) := box19941_2_gram103_leftRows.map Grid.ofRows
private theorem box19941_2_gram103_left_eq : splitChild? row19941Orientation.signs box19941_2_gram102_left 0 0 4 11 (62096059921958) false = box19941_2_gram103_left := by decide +kernel

private def box19941_2_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram102_left 0 0 4 11 (62096059921958) true).map Grid.toRows)
private def box19941_2_gram103_right : Option (Grid 12) := box19941_2_gram103_rightRows.map Grid.ofRows
private theorem box19941_2_gram103_right_eq : splitChild? row19941Orientation.signs box19941_2_gram102_left 0 0 4 11 (62096059921958) true = box19941_2_gram103_right := by decide +kernel

private theorem box19941_2_gram104_run : box19941_2_gram103_left.bind (run row19941Orientation.signs 0 0x0) = box19941_2_gram103_left :=
  run_from_zero row19941Orientation.signs 0 box19941_2_gram103_left

private def box19941_2_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram103_left 0 0 1 11 (85803722768117) false).map Grid.toRows)
private def box19941_2_gram104_left : Option (Grid 12) := box19941_2_gram104_leftRows.map Grid.ofRows
private theorem box19941_2_gram104_left_eq : splitChild? row19941Orientation.signs box19941_2_gram103_left 0 0 1 11 (85803722768117) false = box19941_2_gram104_left := by decide +kernel

private def box19941_2_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram103_left 0 0 1 11 (85803722768117) true).map Grid.toRows)
private def box19941_2_gram104_right : Option (Grid 12) := box19941_2_gram104_rightRows.map Grid.ofRows
private theorem box19941_2_gram104_right_eq : splitChild? row19941Orientation.signs box19941_2_gram103_left 0 0 1 11 (85803722768117) true = box19941_2_gram104_right := by decide +kernel

private def box19941_2_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram104_left.bind (run row19941Orientation.signs 6 0xb2312130321021b5b253b251))).map Grid.toRows)
private def box19941_2_gram105_run0 : Option (Grid 12) := box19941_2_gram105_run0Rows.map Grid.ofRows
private theorem box19941_2_gram105_run0_eq : (box19941_2_gram104_left.bind (run row19941Orientation.signs 6 0xb2312130321021b5b253b251)) = box19941_2_gram105_run0 := by decide +kernel

private theorem box19941_2_gram105_run : box19941_2_gram104_left.bind (run row19941Orientation.signs 6 0xb2312130321021b5b253b251) = box19941_2_gram105_run0 :=
  box19941_2_gram105_run0_eq

def box19941_2_gram105 : Tree 12 := .close 6 0xb2312130321021b5b253b251
private theorem box19941_2_gram105_checked : box19941_2_gram105.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram104_left = true :=
  Tree.checkToFrom_close_eq box19941_2_gram105_run (by decide +kernel)

private def box19941_2_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram104_right.bind (run row19941Orientation.signs 21 0x75bab754a5323210a2b3b253a341b72174302130435175413210a2b521b5a5b4a1b4b25354b1b251b051))).map Grid.toRows)
private def box19941_2_gram106_run0 : Option (Grid 12) := box19941_2_gram106_run0Rows.map Grid.ofRows
private theorem box19941_2_gram106_run0_eq : (box19941_2_gram104_right.bind (run row19941Orientation.signs 21 0x75bab754a5323210a2b3b253a341b72174302130435175413210a2b521b5a5b4a1b4b25354b1b251b051)) = box19941_2_gram106_run0 := by decide +kernel

private theorem box19941_2_gram106_run : box19941_2_gram104_right.bind (run row19941Orientation.signs 21 0x75bab754a5323210a2b3b253a341b72174302130435175413210a2b521b5a5b4a1b4b25354b1b251b051) = box19941_2_gram106_run0 :=
  box19941_2_gram106_run0_eq

private def box19941_2_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram106_run0 0 0 3 11 (-85803722768117) false).map Grid.toRows)
private def box19941_2_gram106_left : Option (Grid 12) := box19941_2_gram106_leftRows.map Grid.ofRows
private theorem box19941_2_gram106_left_eq : splitChild? row19941Orientation.signs box19941_2_gram106_run0 0 0 3 11 (-85803722768117) false = box19941_2_gram106_left := by decide +kernel

private def box19941_2_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram106_run0 0 0 3 11 (-85803722768117) true).map Grid.toRows)
private def box19941_2_gram106_right : Option (Grid 12) := box19941_2_gram106_rightRows.map Grid.ofRows
private theorem box19941_2_gram106_right_eq : splitChild? row19941Orientation.signs box19941_2_gram106_run0 0 0 3 11 (-85803722768117) true = box19941_2_gram106_right := by decide +kernel

private def box19941_2_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram106_left.bind (run row19941Orientation.signs 32 0x536263b0b630b6206320321065a721b575b460b4a5b3b073b2535362605250b1b73063203210b6a765a721b574a575b470b3b073b2536052a63250b1b73021303210a27621b574a570b4b75472b3b073a653b253705121306320321075ba21b574a5b754a5b3))).map Grid.toRows)
private def box19941_2_gram107_run0 : Option (Grid 12) := box19941_2_gram107_run0Rows.map Grid.ofRows
private theorem box19941_2_gram107_run0_eq : (box19941_2_gram106_left.bind (run row19941Orientation.signs 32 0x536263b0b630b6206320321065a721b575b460b4a5b3b073b2535362605250b1b73063203210b6a765a721b574a575b470b3b073b2536052a63250b1b73021303210a27621b574a570b4b75472b3b073a653b253705121306320321075ba21b574a5b754a5b3)) = box19941_2_gram107_run0 := by decide +kernel

private def box19941_2_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram107_run0.bind (run row19941Orientation.signs 19 0x536263b0b630b6206320321065a721b575b460b4a5b3b073b2535362605250b1b73063203210))).map Grid.toRows)
private def box19941_2_gram107_run32 : Option (Grid 12) := box19941_2_gram107_run32Rows.map Grid.ofRows
private theorem box19941_2_gram107_run32_eq : (box19941_2_gram107_run0.bind (run row19941Orientation.signs 19 0x536263b0b630b6206320321065a721b575b460b4a5b3b073b2535362605250b1b73063203210)) = box19941_2_gram107_run32 := by decide +kernel

private theorem box19941_2_gram107_run : box19941_2_gram106_left.bind (run row19941Orientation.signs 51 0x536263b0b630b6206320321065a721b575b460b4a5b3b073b2535362605250b1b73063203210b6a765a721b574a575b470b3b073b2536052a63250b1b73021303210a27621b574a570b4b75472b3b073a653b253705121306320321075ba21b574a5b754a5b3) = box19941_2_gram107_run32 :=
  run_from_eq row19941Orientation.signs 32 19 0x536263b0b630b6206320321065a721b575b460b4a5b3b073b2535362605250b1b73063203210b6a765a721b574a575b470b3b073b2536052a63250b1b73021303210a27621b574a570b4b75472b3b073a653b253705121306320321075ba21b574a5b754a5b3 box19941_2_gram107_run0_eq (box19941_2_gram107_run32_eq)

def box19941_2_gram107 : Tree 12 := .close 51 0x536263b0b630b6206320321065a721b575b460b4a5b3b073b2535362605250b1b73063203210b6a765a721b574a575b470b3b073b2536052a63250b1b73021303210a27621b574a570b4b75472b3b073a653b253705121306320321075ba21b574a5b754a5b3
private theorem box19941_2_gram107_checked : box19941_2_gram107.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram106_left = true :=
  Tree.checkToFrom_close_eq box19941_2_gram107_run (by decide +kernel)

private def box19941_2_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram106_right.bind (run row19941Orientation.signs 6 0xb251b2312130321021b3b253))).map Grid.toRows)
private def box19941_2_gram108_run0 : Option (Grid 12) := box19941_2_gram108_run0Rows.map Grid.ofRows
private theorem box19941_2_gram108_run0_eq : (box19941_2_gram106_right.bind (run row19941Orientation.signs 6 0xb251b2312130321021b3b253)) = box19941_2_gram108_run0 := by decide +kernel

private theorem box19941_2_gram108_run : box19941_2_gram106_right.bind (run row19941Orientation.signs 6 0xb251b2312130321021b3b253) = box19941_2_gram108_run0 :=
  box19941_2_gram108_run0_eq

def box19941_2_gram108 : Tree 12 := .close 6 0xb251b2312130321021b3b253
private theorem box19941_2_gram108_checked : box19941_2_gram108.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram106_right = true :=
  Tree.checkToFrom_close_eq box19941_2_gram108_run (by decide +kernel)

def box19941_2_gram106 : Tree 12 := .split 21 0x75bab754a5323210a2b3b253a341b72174302130435175413210a2b521b5a5b4a1b4b25354b1b251b051 3 11 (-85803722768117) box19941_2_gram107 box19941_2_gram108
private theorem box19941_2_gram106_checked : box19941_2_gram106.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram104_right = true :=
  Tree.checkToFrom_split_eq box19941_2_gram106_run box19941_2_gram106_left_eq box19941_2_gram106_right_eq box19941_2_gram107_checked box19941_2_gram108_checked

def box19941_2_gram104 : Tree 12 := .split 0 0x0 1 11 (85803722768117) box19941_2_gram105 box19941_2_gram106
private theorem box19941_2_gram104_checked : box19941_2_gram104.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram103_left = true :=
  Tree.checkToFrom_split_eq box19941_2_gram104_run box19941_2_gram104_left_eq box19941_2_gram104_right_eq box19941_2_gram105_checked box19941_2_gram106_checked

private theorem box19941_2_gram109_run : box19941_2_gram103_right.bind (run row19941Orientation.signs 0 0x0) = box19941_2_gram103_right :=
  run_from_zero row19941Orientation.signs 0 box19941_2_gram103_right

private def box19941_2_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram103_right 0 0 1 11 (85803722768117) false).map Grid.toRows)
private def box19941_2_gram109_left : Option (Grid 12) := box19941_2_gram109_leftRows.map Grid.ofRows
private theorem box19941_2_gram109_left_eq : splitChild? row19941Orientation.signs box19941_2_gram103_right 0 0 1 11 (85803722768117) false = box19941_2_gram109_left := by decide +kernel

private def box19941_2_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram103_right 0 0 1 11 (85803722768117) true).map Grid.toRows)
private def box19941_2_gram109_right : Option (Grid 12) := box19941_2_gram109_rightRows.map Grid.ofRows
private theorem box19941_2_gram109_right_eq : splitChild? row19941Orientation.signs box19941_2_gram103_right 0 0 1 11 (85803722768117) true = box19941_2_gram109_right := by decide +kernel

private def box19941_2_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram109_left.bind (run row19941Orientation.signs 6 0xb2312130321021b5b253b251))).map Grid.toRows)
private def box19941_2_gram110_run0 : Option (Grid 12) := box19941_2_gram110_run0Rows.map Grid.ofRows
private theorem box19941_2_gram110_run0_eq : (box19941_2_gram109_left.bind (run row19941Orientation.signs 6 0xb2312130321021b5b253b251)) = box19941_2_gram110_run0 := by decide +kernel

private theorem box19941_2_gram110_run : box19941_2_gram109_left.bind (run row19941Orientation.signs 6 0xb2312130321021b5b253b251) = box19941_2_gram110_run0 :=
  box19941_2_gram110_run0_eq

def box19941_2_gram110 : Tree 12 := .close 6 0xb2312130321021b5b253b251
private theorem box19941_2_gram110_checked : box19941_2_gram110.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram109_left = true :=
  Tree.checkToFrom_close_eq box19941_2_gram110_run (by decide +kernel)

private def box19941_2_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram109_right.bind (run row19941Orientation.signs 32 0x5362635265a7637575b4a674a5b364b154b1b671b47174baa3b7b6a7a653b74174baa3b7b74174bab73070b4b073b74174ba70b4b74174bab7212130b2537253a5b1321021b5a1b4b253b251b051))).map Grid.toRows)
private def box19941_2_gram111_run0 : Option (Grid 12) := box19941_2_gram111_run0Rows.map Grid.ofRows
private theorem box19941_2_gram111_run0_eq : (box19941_2_gram109_right.bind (run row19941Orientation.signs 32 0x5362635265a7637575b4a674a5b364b154b1b671b47174baa3b7b6a7a653b74174baa3b7b74174bab73070b4b073b74174ba70b4b74174bab7212130b2537253a5b1321021b5a1b4b253b251b051)) = box19941_2_gram111_run0 := by decide +kernel

private def box19941_2_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram111_run0.bind (run row19941Orientation.signs 7 0x5362635265a7637575b4a674a5b3))).map Grid.toRows)
private def box19941_2_gram111_run32 : Option (Grid 12) := box19941_2_gram111_run32Rows.map Grid.ofRows
private theorem box19941_2_gram111_run32_eq : (box19941_2_gram111_run0.bind (run row19941Orientation.signs 7 0x5362635265a7637575b4a674a5b3)) = box19941_2_gram111_run32 := by decide +kernel

private theorem box19941_2_gram111_run : box19941_2_gram109_right.bind (run row19941Orientation.signs 39 0x5362635265a7637575b4a674a5b364b154b1b671b47174baa3b7b6a7a653b74174baa3b7b74174bab73070b4b073b74174ba70b4b74174bab7212130b2537253a5b1321021b5a1b4b253b251b051) = box19941_2_gram111_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0x5362635265a7637575b4a674a5b364b154b1b671b47174baa3b7b6a7a653b74174baa3b7b74174bab73070b4b073b74174ba70b4b74174bab7212130b2537253a5b1321021b5a1b4b253b251b051 box19941_2_gram111_run0_eq (box19941_2_gram111_run32_eq)

def box19941_2_gram111 : Tree 12 := .close 39 0x5362635265a7637575b4a674a5b364b154b1b671b47174baa3b7b6a7a653b74174baa3b7b74174bab73070b4b073b74174ba70b4b74174bab7212130b2537253a5b1321021b5a1b4b253b251b051
private theorem box19941_2_gram111_checked : box19941_2_gram111.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram109_right = true :=
  Tree.checkToFrom_close_eq box19941_2_gram111_run (by decide +kernel)

def box19941_2_gram109 : Tree 12 := .split 0 0x0 1 11 (85803722768117) box19941_2_gram110 box19941_2_gram111
private theorem box19941_2_gram109_checked : box19941_2_gram109.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram103_right = true :=
  Tree.checkToFrom_split_eq box19941_2_gram109_run box19941_2_gram109_left_eq box19941_2_gram109_right_eq box19941_2_gram110_checked box19941_2_gram111_checked

def box19941_2_gram103 : Tree 12 := .split 0 0x0 4 11 (62096059921958) box19941_2_gram104 box19941_2_gram109
private theorem box19941_2_gram103_checked : box19941_2_gram103.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram102_left = true :=
  Tree.checkToFrom_split_eq box19941_2_gram103_run box19941_2_gram103_left_eq box19941_2_gram103_right_eq box19941_2_gram104_checked box19941_2_gram109_checked

private def box19941_2_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram102_right.bind (run row19941Orientation.signs 2 0xb352b231))).map Grid.toRows)
private def box19941_2_gram112_run0 : Option (Grid 12) := box19941_2_gram112_run0Rows.map Grid.ofRows
private theorem box19941_2_gram112_run0_eq : (box19941_2_gram102_right.bind (run row19941Orientation.signs 2 0xb352b231)) = box19941_2_gram112_run0 := by decide +kernel

private theorem box19941_2_gram112_run : box19941_2_gram102_right.bind (run row19941Orientation.signs 2 0xb352b231) = box19941_2_gram112_run0 :=
  box19941_2_gram112_run0_eq

def box19941_2_gram112 : Tree 12 := .close 2 0xb352b231
private theorem box19941_2_gram112_checked : box19941_2_gram112.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram102_right = true :=
  Tree.checkToFrom_close_eq box19941_2_gram112_run (by decide +kernel)

def box19941_2_gram102 : Tree 12 := .split 0 0x0 3 11 (-62096059921958) box19941_2_gram103 box19941_2_gram112
private theorem box19941_2_gram102_checked : box19941_2_gram102.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram100_right = true :=
  Tree.checkToFrom_split_eq box19941_2_gram102_run box19941_2_gram102_left_eq box19941_2_gram102_right_eq box19941_2_gram103_checked box19941_2_gram112_checked

def box19941_2_gram100 : Tree 12 := .split 0 0x0 1 11 (62096059921958) box19941_2_gram101 box19941_2_gram102
private theorem box19941_2_gram100_checked : box19941_2_gram100.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram99_left = true :=
  Tree.checkToFrom_split_eq box19941_2_gram100_run box19941_2_gram100_left_eq box19941_2_gram100_right_eq box19941_2_gram101_checked box19941_2_gram102_checked

private theorem box19941_2_gram113_run : box19941_2_gram99_right.bind (run row19941Orientation.signs 0 0x0) = box19941_2_gram99_right :=
  run_from_zero row19941Orientation.signs 0 box19941_2_gram99_right

private def box19941_2_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram99_right 0 0 1 11 (62096059921958) false).map Grid.toRows)
private def box19941_2_gram113_left : Option (Grid 12) := box19941_2_gram113_leftRows.map Grid.ofRows
private theorem box19941_2_gram113_left_eq : splitChild? row19941Orientation.signs box19941_2_gram99_right 0 0 1 11 (62096059921958) false = box19941_2_gram113_left := by decide +kernel

private def box19941_2_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram99_right 0 0 1 11 (62096059921958) true).map Grid.toRows)
private def box19941_2_gram113_right : Option (Grid 12) := box19941_2_gram113_rightRows.map Grid.ofRows
private theorem box19941_2_gram113_right_eq : splitChild? row19941Orientation.signs box19941_2_gram99_right 0 0 1 11 (62096059921958) true = box19941_2_gram113_right := by decide +kernel

private def box19941_2_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram113_left.bind (run row19941Orientation.signs 3 0x312032b5b231))).map Grid.toRows)
private def box19941_2_gram114_run0 : Option (Grid 12) := box19941_2_gram114_run0Rows.map Grid.ofRows
private theorem box19941_2_gram114_run0_eq : (box19941_2_gram113_left.bind (run row19941Orientation.signs 3 0x312032b5b231)) = box19941_2_gram114_run0 := by decide +kernel

private theorem box19941_2_gram114_run : box19941_2_gram113_left.bind (run row19941Orientation.signs 3 0x312032b5b231) = box19941_2_gram114_run0 :=
  box19941_2_gram114_run0_eq

def box19941_2_gram114 : Tree 12 := .close 3 0x312032b5b231
private theorem box19941_2_gram114_checked : box19941_2_gram114.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram113_left = true :=
  Tree.checkToFrom_close_eq box19941_2_gram114_run (by decide +kernel)

private theorem box19941_2_gram115_run : box19941_2_gram113_right.bind (run row19941Orientation.signs 0 0x0) = box19941_2_gram113_right :=
  run_from_zero row19941Orientation.signs 0 box19941_2_gram113_right

private def box19941_2_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram113_right 0 0 3 11 (-62096059921958) false).map Grid.toRows)
private def box19941_2_gram115_left : Option (Grid 12) := box19941_2_gram115_leftRows.map Grid.ofRows
private theorem box19941_2_gram115_left_eq : splitChild? row19941Orientation.signs box19941_2_gram113_right 0 0 3 11 (-62096059921958) false = box19941_2_gram115_left := by decide +kernel

private def box19941_2_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram113_right 0 0 3 11 (-62096059921958) true).map Grid.toRows)
private def box19941_2_gram115_right : Option (Grid 12) := box19941_2_gram115_rightRows.map Grid.ofRows
private theorem box19941_2_gram115_right_eq : splitChild? row19941Orientation.signs box19941_2_gram113_right 0 0 3 11 (-62096059921958) true = box19941_2_gram115_right := by decide +kernel

private theorem box19941_2_gram116_run : box19941_2_gram115_left.bind (run row19941Orientation.signs 0 0x0) = box19941_2_gram115_left :=
  run_from_zero row19941Orientation.signs 0 box19941_2_gram115_left

private def box19941_2_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram115_left 0 0 4 11 (156926711306594) false).map Grid.toRows)
private def box19941_2_gram116_left : Option (Grid 12) := box19941_2_gram116_leftRows.map Grid.ofRows
private theorem box19941_2_gram116_left_eq : splitChild? row19941Orientation.signs box19941_2_gram115_left 0 0 4 11 (156926711306594) false = box19941_2_gram116_left := by decide +kernel

private def box19941_2_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram115_left 0 0 4 11 (156926711306594) true).map Grid.toRows)
private def box19941_2_gram116_right : Option (Grid 12) := box19941_2_gram116_rightRows.map Grid.ofRows
private theorem box19941_2_gram116_right_eq : splitChild? row19941Orientation.signs box19941_2_gram115_left 0 0 4 11 (156926711306594) true = box19941_2_gram116_right := by decide +kernel

private theorem box19941_2_gram117_run : box19941_2_gram116_left.bind (run row19941Orientation.signs 0 0x0) = box19941_2_gram116_left :=
  run_from_zero row19941Orientation.signs 0 box19941_2_gram116_left

private def box19941_2_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram116_left 0 0 1 11 (85803722768117) false).map Grid.toRows)
private def box19941_2_gram117_left : Option (Grid 12) := box19941_2_gram117_leftRows.map Grid.ofRows
private theorem box19941_2_gram117_left_eq : splitChild? row19941Orientation.signs box19941_2_gram116_left 0 0 1 11 (85803722768117) false = box19941_2_gram117_left := by decide +kernel

private def box19941_2_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram116_left 0 0 1 11 (85803722768117) true).map Grid.toRows)
private def box19941_2_gram117_right : Option (Grid 12) := box19941_2_gram117_rightRows.map Grid.ofRows
private theorem box19941_2_gram117_right_eq : splitChild? row19941Orientation.signs box19941_2_gram116_left 0 0 1 11 (85803722768117) true = box19941_2_gram117_right := by decide +kernel

private def box19941_2_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram117_left.bind (run row19941Orientation.signs 6 0xb2312130321021b5b253b251))).map Grid.toRows)
private def box19941_2_gram118_run0 : Option (Grid 12) := box19941_2_gram118_run0Rows.map Grid.ofRows
private theorem box19941_2_gram118_run0_eq : (box19941_2_gram117_left.bind (run row19941Orientation.signs 6 0xb2312130321021b5b253b251)) = box19941_2_gram118_run0 := by decide +kernel

private theorem box19941_2_gram118_run : box19941_2_gram117_left.bind (run row19941Orientation.signs 6 0xb2312130321021b5b253b251) = box19941_2_gram118_run0 :=
  box19941_2_gram118_run0_eq

def box19941_2_gram118 : Tree 12 := .close 6 0xb2312130321021b5b253b251
private theorem box19941_2_gram118_checked : box19941_2_gram118.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram117_left = true :=
  Tree.checkToFrom_close_eq box19941_2_gram118_run (by decide +kernel)

private def box19941_2_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram117_right.bind (run row19941Orientation.signs 7 0xb7a474b1b74174bab721b253b251))).map Grid.toRows)
private def box19941_2_gram119_run0 : Option (Grid 12) := box19941_2_gram119_run0Rows.map Grid.ofRows
private theorem box19941_2_gram119_run0_eq : (box19941_2_gram117_right.bind (run row19941Orientation.signs 7 0xb7a474b1b74174bab721b253b251)) = box19941_2_gram119_run0 := by decide +kernel

private theorem box19941_2_gram119_run : box19941_2_gram117_right.bind (run row19941Orientation.signs 7 0xb7a474b1b74174bab721b253b251) = box19941_2_gram119_run0 :=
  box19941_2_gram119_run0_eq

def box19941_2_gram119 : Tree 12 := .close 7 0xb7a474b1b74174bab721b253b251
private theorem box19941_2_gram119_checked : box19941_2_gram119.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram117_right = true :=
  Tree.checkToFrom_close_eq box19941_2_gram119_run (by decide +kernel)

def box19941_2_gram117 : Tree 12 := .split 0 0x0 1 11 (85803722768117) box19941_2_gram118 box19941_2_gram119
private theorem box19941_2_gram117_checked : box19941_2_gram117.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram116_left = true :=
  Tree.checkToFrom_split_eq box19941_2_gram117_run box19941_2_gram117_left_eq box19941_2_gram117_right_eq box19941_2_gram118_checked box19941_2_gram119_checked

private theorem box19941_2_gram120_run : box19941_2_gram116_right.bind (run row19941Orientation.signs 0 0x0) = box19941_2_gram116_right :=
  run_from_zero row19941Orientation.signs 0 box19941_2_gram116_right

private def box19941_2_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram116_right 0 0 1 11 (85803722768117) false).map Grid.toRows)
private def box19941_2_gram120_left : Option (Grid 12) := box19941_2_gram120_leftRows.map Grid.ofRows
private theorem box19941_2_gram120_left_eq : splitChild? row19941Orientation.signs box19941_2_gram116_right 0 0 1 11 (85803722768117) false = box19941_2_gram120_left := by decide +kernel

private def box19941_2_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram116_right 0 0 1 11 (85803722768117) true).map Grid.toRows)
private def box19941_2_gram120_right : Option (Grid 12) := box19941_2_gram120_rightRows.map Grid.ofRows
private theorem box19941_2_gram120_right_eq : splitChild? row19941Orientation.signs box19941_2_gram116_right 0 0 1 11 (85803722768117) true = box19941_2_gram120_right := by decide +kernel

private def box19941_2_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram120_left.bind (run row19941Orientation.signs 6 0xb2312130321021b5b253b251))).map Grid.toRows)
private def box19941_2_gram121_run0 : Option (Grid 12) := box19941_2_gram121_run0Rows.map Grid.ofRows
private theorem box19941_2_gram121_run0_eq : (box19941_2_gram120_left.bind (run row19941Orientation.signs 6 0xb2312130321021b5b253b251)) = box19941_2_gram121_run0 := by decide +kernel

private theorem box19941_2_gram121_run : box19941_2_gram120_left.bind (run row19941Orientation.signs 6 0xb2312130321021b5b253b251) = box19941_2_gram121_run0 :=
  box19941_2_gram121_run0_eq

def box19941_2_gram121 : Tree 12 := .close 6 0xb2312130321021b5b253b251
private theorem box19941_2_gram121_checked : box19941_2_gram121.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram120_left = true :=
  Tree.checkToFrom_close_eq box19941_2_gram121_run (by decide +kernel)

private def box19941_2_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram120_right.bind (run row19941Orientation.signs 10 0xa1b7b1a7b7a4b7a1b74174bab721a1b4b253b251))).map Grid.toRows)
private def box19941_2_gram122_run0 : Option (Grid 12) := box19941_2_gram122_run0Rows.map Grid.ofRows
private theorem box19941_2_gram122_run0_eq : (box19941_2_gram120_right.bind (run row19941Orientation.signs 10 0xa1b7b1a7b7a4b7a1b74174bab721a1b4b253b251)) = box19941_2_gram122_run0 := by decide +kernel

private theorem box19941_2_gram122_run : box19941_2_gram120_right.bind (run row19941Orientation.signs 10 0xa1b7b1a7b7a4b7a1b74174bab721a1b4b253b251) = box19941_2_gram122_run0 :=
  box19941_2_gram122_run0_eq

def box19941_2_gram122 : Tree 12 := .close 10 0xa1b7b1a7b7a4b7a1b74174bab721a1b4b253b251
private theorem box19941_2_gram122_checked : box19941_2_gram122.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram120_right = true :=
  Tree.checkToFrom_close_eq box19941_2_gram122_run (by decide +kernel)

def box19941_2_gram120 : Tree 12 := .split 0 0x0 1 11 (85803722768117) box19941_2_gram121 box19941_2_gram122
private theorem box19941_2_gram120_checked : box19941_2_gram120.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram116_right = true :=
  Tree.checkToFrom_split_eq box19941_2_gram120_run box19941_2_gram120_left_eq box19941_2_gram120_right_eq box19941_2_gram121_checked box19941_2_gram122_checked

def box19941_2_gram116 : Tree 12 := .split 0 0x0 4 11 (156926711306594) box19941_2_gram117 box19941_2_gram120
private theorem box19941_2_gram116_checked : box19941_2_gram116.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram115_left = true :=
  Tree.checkToFrom_split_eq box19941_2_gram116_run box19941_2_gram116_left_eq box19941_2_gram116_right_eq box19941_2_gram117_checked box19941_2_gram120_checked

private def box19941_2_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram115_right.bind (run row19941Orientation.signs 2 0xb352b231))).map Grid.toRows)
private def box19941_2_gram123_run0 : Option (Grid 12) := box19941_2_gram123_run0Rows.map Grid.ofRows
private theorem box19941_2_gram123_run0_eq : (box19941_2_gram115_right.bind (run row19941Orientation.signs 2 0xb352b231)) = box19941_2_gram123_run0 := by decide +kernel

private theorem box19941_2_gram123_run : box19941_2_gram115_right.bind (run row19941Orientation.signs 2 0xb352b231) = box19941_2_gram123_run0 :=
  box19941_2_gram123_run0_eq

def box19941_2_gram123 : Tree 12 := .close 2 0xb352b231
private theorem box19941_2_gram123_checked : box19941_2_gram123.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram115_right = true :=
  Tree.checkToFrom_close_eq box19941_2_gram123_run (by decide +kernel)

def box19941_2_gram115 : Tree 12 := .split 0 0x0 3 11 (-62096059921958) box19941_2_gram116 box19941_2_gram123
private theorem box19941_2_gram115_checked : box19941_2_gram115.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram113_right = true :=
  Tree.checkToFrom_split_eq box19941_2_gram115_run box19941_2_gram115_left_eq box19941_2_gram115_right_eq box19941_2_gram116_checked box19941_2_gram123_checked

def box19941_2_gram113 : Tree 12 := .split 0 0x0 1 11 (62096059921958) box19941_2_gram114 box19941_2_gram115
private theorem box19941_2_gram113_checked : box19941_2_gram113.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram99_right = true :=
  Tree.checkToFrom_split_eq box19941_2_gram113_run box19941_2_gram113_left_eq box19941_2_gram113_right_eq box19941_2_gram114_checked box19941_2_gram115_checked

def box19941_2_gram99 : Tree 12 := .split 0 0x0 4 11 (109511385614276) box19941_2_gram100 box19941_2_gram113
theorem box19941_2_gram99_checked : box19941_2_gram99.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box19941_2_gram99_run box19941_2_gram99_left_eq box19941_2_gram99_right_eq box19941_2_gram100_checked box19941_2_gram113_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
