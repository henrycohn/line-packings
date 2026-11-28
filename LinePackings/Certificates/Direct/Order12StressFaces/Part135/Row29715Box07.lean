module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29715 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29715_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29715Pattern row29715Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box29715_7_start : Option (Grid 12) := box29715_7_startRows.map Grid.ofRows
private theorem box29715_7_start_eq : (some (angleStart row29715Pattern row29715Cuts (206743370393976, 207112806300908))) = box29715_7_start := by decide +kernel

private def box29715_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_7_start.bind (run row29715Orientation.signs 2 0x73a5a470))).map Grid.toRows)
private def box29715_7_gram0_run0 : Option (Grid 12) := box29715_7_gram0_run0Rows.map Grid.ofRows
private theorem box29715_7_gram0_run0_eq : (box29715_7_start.bind (run row29715Orientation.signs 2 0x73a5a470)) = box29715_7_gram0_run0 := by decide +kernel

private theorem box29715_7_gram0_run : box29715_7_start.bind (run row29715Orientation.signs 2 0x73a5a470) = box29715_7_gram0_run0 :=
  box29715_7_gram0_run0_eq

private def box29715_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_7_gram0_run0 0 0 2 4 (-109058195224598) false).map Grid.toRows)
private def box29715_7_gram0_left : Option (Grid 12) := box29715_7_gram0_leftRows.map Grid.ofRows
private theorem box29715_7_gram0_left_eq : splitChild? row29715Orientation.signs box29715_7_gram0_run0 0 0 2 4 (-109058195224598) false = box29715_7_gram0_left := by decide +kernel

private def box29715_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_7_gram0_run0 0 0 2 4 (-109058195224598) true).map Grid.toRows)
private def box29715_7_gram0_right : Option (Grid 12) := box29715_7_gram0_rightRows.map Grid.ofRows
private theorem box29715_7_gram0_right_eq : splitChild? row29715Orientation.signs box29715_7_gram0_run0 0 0 2 4 (-109058195224598) true = box29715_7_gram0_right := by decide +kernel

private def box29715_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_7_gram0_left.bind (run row29715Orientation.signs 1 0x2140))).map Grid.toRows)
private def box29715_7_gram1_run0 : Option (Grid 12) := box29715_7_gram1_run0Rows.map Grid.ofRows
private theorem box29715_7_gram1_run0_eq : (box29715_7_gram0_left.bind (run row29715Orientation.signs 1 0x2140)) = box29715_7_gram1_run0 := by decide +kernel

private theorem box29715_7_gram1_run : box29715_7_gram0_left.bind (run row29715Orientation.signs 1 0x2140) = box29715_7_gram1_run0 :=
  box29715_7_gram1_run0_eq

private def box29715_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_7_gram1_run0 0 0 1 2 (80640117754488) false).map Grid.toRows)
private def box29715_7_gram1_left : Option (Grid 12) := box29715_7_gram1_leftRows.map Grid.ofRows
private theorem box29715_7_gram1_left_eq : splitChild? row29715Orientation.signs box29715_7_gram1_run0 0 0 1 2 (80640117754488) false = box29715_7_gram1_left := by decide +kernel

private def box29715_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_7_gram1_run0 0 0 1 2 (80640117754488) true).map Grid.toRows)
private def box29715_7_gram1_right : Option (Grid 12) := box29715_7_gram1_rightRows.map Grid.ofRows
private theorem box29715_7_gram1_right_eq : splitChild? row29715Orientation.signs box29715_7_gram1_run0 0 0 1 2 (80640117754488) true = box29715_7_gram1_right := by decide +kernel

private def box29715_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_7_gram1_left.bind (run row29715Orientation.signs 1 0x5241))).map Grid.toRows)
private def box29715_7_gram2_run0 : Option (Grid 12) := box29715_7_gram2_run0Rows.map Grid.ofRows
private theorem box29715_7_gram2_run0_eq : (box29715_7_gram1_left.bind (run row29715Orientation.signs 1 0x5241)) = box29715_7_gram2_run0 := by decide +kernel

private theorem box29715_7_gram2_run : box29715_7_gram1_left.bind (run row29715Orientation.signs 1 0x5241) = box29715_7_gram2_run0 :=
  box29715_7_gram2_run0_eq

private def box29715_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_7_gram2_run0 0 0 2 4 (-141105861493912) false).map Grid.toRows)
private def box29715_7_gram2_left : Option (Grid 12) := box29715_7_gram2_leftRows.map Grid.ofRows
private theorem box29715_7_gram2_left_eq : splitChild? row29715Orientation.signs box29715_7_gram2_run0 0 0 2 4 (-141105861493912) false = box29715_7_gram2_left := by decide +kernel

private def box29715_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_7_gram2_run0 0 0 2 4 (-141105861493912) true).map Grid.toRows)
private def box29715_7_gram2_right : Option (Grid 12) := box29715_7_gram2_rightRows.map Grid.ofRows
private theorem box29715_7_gram2_right_eq : splitChild? row29715Orientation.signs box29715_7_gram2_run0 0 0 2 4 (-141105861493912) true = box29715_7_gram2_right := by decide +kernel

private def box29715_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_7_gram2_left.bind (run row29715Orientation.signs 2 0x61426042))).map Grid.toRows)
private def box29715_7_gram3_run0 : Option (Grid 12) := box29715_7_gram3_run0Rows.map Grid.ofRows
private theorem box29715_7_gram3_run0_eq : (box29715_7_gram2_left.bind (run row29715Orientation.signs 2 0x61426042)) = box29715_7_gram3_run0 := by decide +kernel

private theorem box29715_7_gram3_run : box29715_7_gram2_left.bind (run row29715Orientation.signs 2 0x61426042) = box29715_7_gram3_run0 :=
  box29715_7_gram3_run0_eq

private def box29715_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_7_gram3_run0 0 0 1 2 (51435576076290) false).map Grid.toRows)
private def box29715_7_gram3_left : Option (Grid 12) := box29715_7_gram3_leftRows.map Grid.ofRows
private theorem box29715_7_gram3_left_eq : splitChild? row29715Orientation.signs box29715_7_gram3_run0 0 0 1 2 (51435576076290) false = box29715_7_gram3_left := by decide +kernel

private def box29715_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_7_gram3_run0 0 0 1 2 (51435576076290) true).map Grid.toRows)
private def box29715_7_gram3_right : Option (Grid 12) := box29715_7_gram3_rightRows.map Grid.ofRows
private theorem box29715_7_gram3_right_eq : splitChild? row29715Orientation.signs box29715_7_gram3_run0 0 0 1 2 (51435576076290) true = box29715_7_gram3_right := by decide +kernel

private def box29715_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_7_gram3_left.bind (run row29715Orientation.signs 11 0x73a5815485215321b165857261528742425152413210))).map Grid.toRows)
private def box29715_7_gram4_run0 : Option (Grid 12) := box29715_7_gram4_run0Rows.map Grid.ofRows
private theorem box29715_7_gram4_run0_eq : (box29715_7_gram3_left.bind (run row29715Orientation.signs 11 0x73a5815485215321b165857261528742425152413210)) = box29715_7_gram4_run0 := by decide +kernel

private theorem box29715_7_gram4_run : box29715_7_gram3_left.bind (run row29715Orientation.signs 11 0x73a5815485215321b165857261528742425152413210) = box29715_7_gram4_run0 :=
  box29715_7_gram4_run0_eq

private def box29715_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_7_gram4_run0 0 0 1 2 (36833305237191) false).map Grid.toRows)
private def box29715_7_gram4_left : Option (Grid 12) := box29715_7_gram4_leftRows.map Grid.ofRows
private theorem box29715_7_gram4_left_eq : splitChild? row29715Orientation.signs box29715_7_gram4_run0 0 0 1 2 (36833305237191) false = box29715_7_gram4_left := by decide +kernel

private def box29715_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_7_gram4_run0 0 0 1 2 (36833305237191) true).map Grid.toRows)
private def box29715_7_gram4_right : Option (Grid 12) := box29715_7_gram4_rightRows.map Grid.ofRows
private theorem box29715_7_gram4_right_eq : splitChild? row29715Orientation.signs box29715_7_gram4_run0 0 0 1 2 (36833305237191) true = box29715_7_gram4_right := by decide +kernel

private def box29715_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_7_gram4_left.bind (run row29715Orientation.signs 32 0x73ba73b9b365b79363929782738292b192815321b7a083ba73baa8b983b9638752b6839673a5b365815497a3a872b062a952b7527352913292b1b891b291b7819281b821852153216310a275b265b16576848154a2537182857271528742b8914251524185215321b02161203210))).map Grid.toRows)
private def box29715_7_gram5_run0 : Option (Grid 12) := box29715_7_gram5_run0Rows.map Grid.ofRows
private theorem box29715_7_gram5_run0_eq : (box29715_7_gram4_left.bind (run row29715Orientation.signs 32 0x73ba73b9b365b79363929782738292b192815321b7a083ba73baa8b983b9638752b6839673a5b365815497a3a872b062a952b7527352913292b1b891b291b7819281b821852153216310a275b265b16576848154a2537182857271528742b8914251524185215321b02161203210)) = box29715_7_gram5_run0 := by decide +kernel

private def box29715_7_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_7_gram5_run0.bind (run row29715Orientation.signs 23 0x73ba73b9b365b79363929782738292b192815321b7a083ba73baa8b983b9638752b6839673a5b365815497a3a872))).map Grid.toRows)
private def box29715_7_gram5_run32 : Option (Grid 12) := box29715_7_gram5_run32Rows.map Grid.ofRows
private theorem box29715_7_gram5_run32_eq : (box29715_7_gram5_run0.bind (run row29715Orientation.signs 23 0x73ba73b9b365b79363929782738292b192815321b7a083ba73baa8b983b9638752b6839673a5b365815497a3a872)) = box29715_7_gram5_run32 := by decide +kernel

private theorem box29715_7_gram5_run : box29715_7_gram4_left.bind (run row29715Orientation.signs 55 0x73ba73b9b365b79363929782738292b192815321b7a083ba73baa8b983b9638752b6839673a5b365815497a3a872b062a952b7527352913292b1b891b291b7819281b821852153216310a275b265b16576848154a2537182857271528742b8914251524185215321b02161203210) = box29715_7_gram5_run32 :=
  run_from_eq row29715Orientation.signs 32 23 0x73ba73b9b365b79363929782738292b192815321b7a083ba73baa8b983b9638752b6839673a5b365815497a3a872b062a952b7527352913292b1b891b291b7819281b821852153216310a275b265b16576848154a2537182857271528742b8914251524185215321b02161203210 box29715_7_gram5_run0_eq (box29715_7_gram5_run32_eq)

def box29715_7_gram5 : Tree 12 := .close 55 0x73ba73b9b365b79363929782738292b192815321b7a083ba73baa8b983b9638752b6839673a5b365815497a3a872b062a952b7527352913292b1b891b291b7819281b821852153216310a275b265b16576848154a2537182857271528742b8914251524185215321b02161203210
private theorem box29715_7_gram5_checked : box29715_7_gram5.checkToFrom row29715Orientation.signs (fun _ => false) box29715_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box29715_7_gram5_run (by decide +kernel)

private def box29715_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_7_gram4_right.bind (run row29715Orientation.signs 8 0x43727352435242515241532143213210))).map Grid.toRows)
private def box29715_7_gram6_run0 : Option (Grid 12) := box29715_7_gram6_run0Rows.map Grid.ofRows
private theorem box29715_7_gram6_run0_eq : (box29715_7_gram4_right.bind (run row29715Orientation.signs 8 0x43727352435242515241532143213210)) = box29715_7_gram6_run0 := by decide +kernel

private theorem box29715_7_gram6_run : box29715_7_gram4_right.bind (run row29715Orientation.signs 8 0x43727352435242515241532143213210) = box29715_7_gram6_run0 :=
  box29715_7_gram6_run0_eq

def box29715_7_gram6 : Tree 12 := .close 8 0x43727352435242515241532143213210
private theorem box29715_7_gram6_checked : box29715_7_gram6.checkToFrom row29715Orientation.signs (fun _ => false) box29715_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box29715_7_gram6_run (by decide +kernel)

def box29715_7_gram4 : Tree 12 := .split 11 0x73a5815485215321b165857261528742425152413210 1 2 (36833305237191) box29715_7_gram5 box29715_7_gram6
private theorem box29715_7_gram4_checked : box29715_7_gram4.checkToFrom row29715Orientation.signs (fun _ => false) box29715_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box29715_7_gram4_run box29715_7_gram4_left_eq box29715_7_gram4_right_eq box29715_7_gram5_checked box29715_7_gram6_checked

private def box29715_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_7_gram3_right.bind (run row29715Orientation.signs 1 0x5142))).map Grid.toRows)
private def box29715_7_gram7_run0 : Option (Grid 12) := box29715_7_gram7_run0Rows.map Grid.ofRows
private theorem box29715_7_gram7_run0_eq : (box29715_7_gram3_right.bind (run row29715Orientation.signs 1 0x5142)) = box29715_7_gram7_run0 := by decide +kernel

private theorem box29715_7_gram7_run : box29715_7_gram3_right.bind (run row29715Orientation.signs 1 0x5142) = box29715_7_gram7_run0 :=
  box29715_7_gram7_run0_eq

def box29715_7_gram7 : Tree 12 := .close 1 0x5142
private theorem box29715_7_gram7_checked : box29715_7_gram7.checkToFrom row29715Orientation.signs (fun _ => false) box29715_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box29715_7_gram7_run (by decide +kernel)

def box29715_7_gram3 : Tree 12 := .split 2 0x61426042 1 2 (51435576076290) box29715_7_gram4 box29715_7_gram7
private theorem box29715_7_gram3_checked : box29715_7_gram3.checkToFrom row29715Orientation.signs (fun _ => false) box29715_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box29715_7_gram3_run box29715_7_gram3_left_eq box29715_7_gram3_right_eq box29715_7_gram4_checked box29715_7_gram7_checked

private def box29715_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_7_gram2_right.bind (run row29715Orientation.signs 1 0x8742))).map Grid.toRows)
private def box29715_7_gram8_run0 : Option (Grid 12) := box29715_7_gram8_run0Rows.map Grid.ofRows
private theorem box29715_7_gram8_run0_eq : (box29715_7_gram2_right.bind (run row29715Orientation.signs 1 0x8742)) = box29715_7_gram8_run0 := by decide +kernel

private theorem box29715_7_gram8_run : box29715_7_gram2_right.bind (run row29715Orientation.signs 1 0x8742) = box29715_7_gram8_run0 :=
  box29715_7_gram8_run0_eq

private def box29715_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_7_gram8_run0 0 0 1 2 (51435576076290) false).map Grid.toRows)
private def box29715_7_gram8_left : Option (Grid 12) := box29715_7_gram8_leftRows.map Grid.ofRows
private theorem box29715_7_gram8_left_eq : splitChild? row29715Orientation.signs box29715_7_gram8_run0 0 0 1 2 (51435576076290) false = box29715_7_gram8_left := by decide +kernel

private def box29715_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_7_gram8_run0 0 0 1 2 (51435576076290) true).map Grid.toRows)
private def box29715_7_gram8_right : Option (Grid 12) := box29715_7_gram8_rightRows.map Grid.ofRows
private theorem box29715_7_gram8_right_eq : splitChild? row29715Orientation.signs box29715_7_gram8_run0 0 0 1 2 (51435576076290) true = box29715_7_gram8_right := by decide +kernel

private theorem box29715_7_gram9_run : box29715_7_gram8_left.bind (run row29715Orientation.signs 0 0x0) = box29715_7_gram8_left :=
  run_from_zero row29715Orientation.signs 0 box29715_7_gram8_left

private def box29715_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_7_gram8_left 0 0 2 4 (-125082028359255) false).map Grid.toRows)
private def box29715_7_gram9_left : Option (Grid 12) := box29715_7_gram9_leftRows.map Grid.ofRows
private theorem box29715_7_gram9_left_eq : splitChild? row29715Orientation.signs box29715_7_gram8_left 0 0 2 4 (-125082028359255) false = box29715_7_gram9_left := by decide +kernel

private def box29715_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_7_gram8_left 0 0 2 4 (-125082028359255) true).map Grid.toRows)
private def box29715_7_gram9_right : Option (Grid 12) := box29715_7_gram9_rightRows.map Grid.ofRows
private theorem box29715_7_gram9_right_eq : splitChild? row29715Orientation.signs box29715_7_gram8_left 0 0 2 4 (-125082028359255) true = box29715_7_gram9_right := by decide +kernel

private def box29715_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_7_gram9_left.bind (run row29715Orientation.signs 6 0xa87471828742614260425241))).map Grid.toRows)
private def box29715_7_gram10_run0 : Option (Grid 12) := box29715_7_gram10_run0Rows.map Grid.ofRows
private theorem box29715_7_gram10_run0_eq : (box29715_7_gram9_left.bind (run row29715Orientation.signs 6 0xa87471828742614260425241)) = box29715_7_gram10_run0 := by decide +kernel

private theorem box29715_7_gram10_run : box29715_7_gram9_left.bind (run row29715Orientation.signs 6 0xa87471828742614260425241) = box29715_7_gram10_run0 :=
  box29715_7_gram10_run0_eq

private def box29715_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_7_gram10_run0 0 0 1 2 (36833305237191) false).map Grid.toRows)
private def box29715_7_gram10_left : Option (Grid 12) := box29715_7_gram10_leftRows.map Grid.ofRows
private theorem box29715_7_gram10_left_eq : splitChild? row29715Orientation.signs box29715_7_gram10_run0 0 0 1 2 (36833305237191) false = box29715_7_gram10_left := by decide +kernel

private def box29715_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_7_gram10_run0 0 0 1 2 (36833305237191) true).map Grid.toRows)
private def box29715_7_gram10_right : Option (Grid 12) := box29715_7_gram10_rightRows.map Grid.ofRows
private theorem box29715_7_gram10_right_eq : splitChild? row29715Orientation.signs box29715_7_gram10_run0 0 0 1 2 (36833305237191) true = box29715_7_gram10_right := by decide +kernel

private def box29715_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_7_gram10_left.bind (run row29715Orientation.signs 32 0x96329230632032bab3a83296a875a275b365b26575846392b891b291928185215321639852b6b165a893a25361929062a9529132b291928183218396a275b265817471425241952183216321632061203210))).map Grid.toRows)
private def box29715_7_gram11_run0 : Option (Grid 12) := box29715_7_gram11_run0Rows.map Grid.ofRows
private theorem box29715_7_gram11_run0_eq : (box29715_7_gram10_left.bind (run row29715Orientation.signs 32 0x96329230632032bab3a83296a875a275b365b26575846392b891b291928185215321639852b6b165a893a25361929062a9529132b291928183218396a275b265817471425241952183216321632061203210)) = box29715_7_gram11_run0 := by decide +kernel

private def box29715_7_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_7_gram11_run0.bind (run row29715Orientation.signs 9 0x96329230632032bab3a83296a875a275b365))).map Grid.toRows)
private def box29715_7_gram11_run32 : Option (Grid 12) := box29715_7_gram11_run32Rows.map Grid.ofRows
private theorem box29715_7_gram11_run32_eq : (box29715_7_gram11_run0.bind (run row29715Orientation.signs 9 0x96329230632032bab3a83296a875a275b365)) = box29715_7_gram11_run32 := by decide +kernel

private theorem box29715_7_gram11_run : box29715_7_gram10_left.bind (run row29715Orientation.signs 41 0x96329230632032bab3a83296a875a275b365b26575846392b891b291928185215321639852b6b165a893a25361929062a9529132b291928183218396a275b265817471425241952183216321632061203210) = box29715_7_gram11_run32 :=
  run_from_eq row29715Orientation.signs 32 9 0x96329230632032bab3a83296a875a275b365b26575846392b891b291928185215321639852b6b165a893a25361929062a9529132b291928183218396a275b265817471425241952183216321632061203210 box29715_7_gram11_run0_eq (box29715_7_gram11_run32_eq)

def box29715_7_gram11 : Tree 12 := .close 41 0x96329230632032bab3a83296a875a275b365b26575846392b891b291928185215321639852b6b165a893a25361929062a9529132b291928183218396a275b265817471425241952183216321632061203210
private theorem box29715_7_gram11_checked : box29715_7_gram11.checkToFrom row29715Orientation.signs (fun _ => false) box29715_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box29715_7_gram11_run (by decide +kernel)

private def box29715_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_7_gram10_right.bind (run row29715Orientation.signs 6 0x715475a37382832153213210))).map Grid.toRows)
private def box29715_7_gram12_run0 : Option (Grid 12) := box29715_7_gram12_run0Rows.map Grid.ofRows
private theorem box29715_7_gram12_run0_eq : (box29715_7_gram10_right.bind (run row29715Orientation.signs 6 0x715475a37382832153213210)) = box29715_7_gram12_run0 := by decide +kernel

private theorem box29715_7_gram12_run : box29715_7_gram10_right.bind (run row29715Orientation.signs 6 0x715475a37382832153213210) = box29715_7_gram12_run0 :=
  box29715_7_gram12_run0_eq

def box29715_7_gram12 : Tree 12 := .close 6 0x715475a37382832153213210
private theorem box29715_7_gram12_checked : box29715_7_gram12.checkToFrom row29715Orientation.signs (fun _ => false) box29715_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box29715_7_gram12_run (by decide +kernel)

def box29715_7_gram10 : Tree 12 := .split 6 0xa87471828742614260425241 1 2 (36833305237191) box29715_7_gram11 box29715_7_gram12
private theorem box29715_7_gram10_checked : box29715_7_gram10.checkToFrom row29715Orientation.signs (fun _ => false) box29715_7_gram9_left = true :=
  Tree.checkToFrom_split_eq box29715_7_gram10_run box29715_7_gram10_left_eq box29715_7_gram10_right_eq box29715_7_gram11_checked box29715_7_gram12_checked

private def box29715_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_7_gram9_right.bind (run row29715Orientation.signs 17 0x21b9b265b1656152928152b6b265817461927182b291928181747182874281425241))).map Grid.toRows)
private def box29715_7_gram13_run0 : Option (Grid 12) := box29715_7_gram13_run0Rows.map Grid.ofRows
private theorem box29715_7_gram13_run0_eq : (box29715_7_gram9_right.bind (run row29715Orientation.signs 17 0x21b9b265b1656152928152b6b265817461927182b291928181747182874281425241)) = box29715_7_gram13_run0 := by decide +kernel

private theorem box29715_7_gram13_run : box29715_7_gram9_right.bind (run row29715Orientation.signs 17 0x21b9b265b1656152928152b6b265817461927182b291928181747182874281425241) = box29715_7_gram13_run0 :=
  box29715_7_gram13_run0_eq

def box29715_7_gram13 : Tree 12 := .close 17 0x21b9b265b1656152928152b6b265817461927182b291928181747182874281425241
private theorem box29715_7_gram13_checked : box29715_7_gram13.checkToFrom row29715Orientation.signs (fun _ => false) box29715_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box29715_7_gram13_run (by decide +kernel)

def box29715_7_gram9 : Tree 12 := .split 0 0x0 2 4 (-125082028359255) box29715_7_gram10 box29715_7_gram13
private theorem box29715_7_gram9_checked : box29715_7_gram9.checkToFrom row29715Orientation.signs (fun _ => false) box29715_7_gram8_left = true :=
  Tree.checkToFrom_split_eq box29715_7_gram9_run box29715_7_gram9_left_eq box29715_7_gram9_right_eq box29715_7_gram10_checked box29715_7_gram13_checked

private def box29715_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_7_gram8_right.bind (run row29715Orientation.signs 9 0x43828372437273a573828321532143213210))).map Grid.toRows)
private def box29715_7_gram14_run0 : Option (Grid 12) := box29715_7_gram14_run0Rows.map Grid.ofRows
private theorem box29715_7_gram14_run0_eq : (box29715_7_gram8_right.bind (run row29715Orientation.signs 9 0x43828372437273a573828321532143213210)) = box29715_7_gram14_run0 := by decide +kernel

private theorem box29715_7_gram14_run : box29715_7_gram8_right.bind (run row29715Orientation.signs 9 0x43828372437273a573828321532143213210) = box29715_7_gram14_run0 :=
  box29715_7_gram14_run0_eq

def box29715_7_gram14 : Tree 12 := .close 9 0x43828372437273a573828321532143213210
private theorem box29715_7_gram14_checked : box29715_7_gram14.checkToFrom row29715Orientation.signs (fun _ => false) box29715_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box29715_7_gram14_run (by decide +kernel)

def box29715_7_gram8 : Tree 12 := .split 1 0x8742 1 2 (51435576076290) box29715_7_gram9 box29715_7_gram14
private theorem box29715_7_gram8_checked : box29715_7_gram8.checkToFrom row29715Orientation.signs (fun _ => false) box29715_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box29715_7_gram8_run box29715_7_gram8_left_eq box29715_7_gram8_right_eq box29715_7_gram9_checked box29715_7_gram14_checked

def box29715_7_gram2 : Tree 12 := .split 1 0x5241 2 4 (-141105861493912) box29715_7_gram3 box29715_7_gram8
private theorem box29715_7_gram2_checked : box29715_7_gram2.checkToFrom row29715Orientation.signs (fun _ => false) box29715_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box29715_7_gram2_run box29715_7_gram2_left_eq box29715_7_gram2_right_eq box29715_7_gram3_checked box29715_7_gram8_checked

private def box29715_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_7_gram1_right.bind (run row29715Orientation.signs 13 0x4273738243828372437273528742425152418321432121303210))).map Grid.toRows)
private def box29715_7_gram15_run0 : Option (Grid 12) := box29715_7_gram15_run0Rows.map Grid.ofRows
private theorem box29715_7_gram15_run0_eq : (box29715_7_gram1_right.bind (run row29715Orientation.signs 13 0x4273738243828372437273528742425152418321432121303210)) = box29715_7_gram15_run0 := by decide +kernel

private theorem box29715_7_gram15_run : box29715_7_gram1_right.bind (run row29715Orientation.signs 13 0x4273738243828372437273528742425152418321432121303210) = box29715_7_gram15_run0 :=
  box29715_7_gram15_run0_eq

def box29715_7_gram15 : Tree 12 := .close 13 0x4273738243828372437273528742425152418321432121303210
private theorem box29715_7_gram15_checked : box29715_7_gram15.checkToFrom row29715Orientation.signs (fun _ => false) box29715_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box29715_7_gram15_run (by decide +kernel)

def box29715_7_gram1 : Tree 12 := .split 1 0x2140 1 2 (80640117754488) box29715_7_gram2 box29715_7_gram15
private theorem box29715_7_gram1_checked : box29715_7_gram1.checkToFrom row29715Orientation.signs (fun _ => false) box29715_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box29715_7_gram1_run box29715_7_gram1_left_eq box29715_7_gram1_right_eq box29715_7_gram2_checked box29715_7_gram15_checked

private def box29715_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_7_gram0_right.bind (run row29715Orientation.signs 1 0x8742))).map Grid.toRows)
private def box29715_7_gram16_run0 : Option (Grid 12) := box29715_7_gram16_run0Rows.map Grid.ofRows
private theorem box29715_7_gram16_run0_eq : (box29715_7_gram0_right.bind (run row29715Orientation.signs 1 0x8742)) = box29715_7_gram16_run0 := by decide +kernel

private theorem box29715_7_gram16_run : box29715_7_gram0_right.bind (run row29715Orientation.signs 1 0x8742) = box29715_7_gram16_run0 :=
  box29715_7_gram16_run0_eq

private def box29715_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_7_gram16_run0 0 0 1 2 (87516924846800) false).map Grid.toRows)
private def box29715_7_gram16_left : Option (Grid 12) := box29715_7_gram16_leftRows.map Grid.ofRows
private theorem box29715_7_gram16_left_eq : splitChild? row29715Orientation.signs box29715_7_gram16_run0 0 0 1 2 (87516924846800) false = box29715_7_gram16_left := by decide +kernel

private def box29715_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_7_gram16_run0 0 0 1 2 (87516924846800) true).map Grid.toRows)
private def box29715_7_gram16_right : Option (Grid 12) := box29715_7_gram16_rightRows.map Grid.ofRows
private theorem box29715_7_gram16_right_eq : splitChild? row29715Orientation.signs box29715_7_gram16_run0 0 0 1 2 (87516924846800) true = box29715_7_gram16_right := by decide +kernel

private theorem box29715_7_gram17_run : box29715_7_gram16_left.bind (run row29715Orientation.signs 0 0x0) = box29715_7_gram16_left :=
  run_from_zero row29715Orientation.signs 0 box29715_7_gram16_left

private def box29715_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_7_gram16_left 0 0 2 4 (-65996749442504) false).map Grid.toRows)
private def box29715_7_gram17_left : Option (Grid 12) := box29715_7_gram17_leftRows.map Grid.ofRows
private theorem box29715_7_gram17_left_eq : splitChild? row29715Orientation.signs box29715_7_gram16_left 0 0 2 4 (-65996749442504) false = box29715_7_gram17_left := by decide +kernel

private def box29715_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_7_gram16_left 0 0 2 4 (-65996749442504) true).map Grid.toRows)
private def box29715_7_gram17_right : Option (Grid 12) := box29715_7_gram17_rightRows.map Grid.ofRows
private theorem box29715_7_gram17_right_eq : splitChild? row29715Orientation.signs box29715_7_gram16_left 0 0 2 4 (-65996749442504) true = box29715_7_gram17_right := by decide +kernel

private def box29715_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_7_gram17_left.bind (run row29715Orientation.signs 1 0x8742))).map Grid.toRows)
private def box29715_7_gram18_run0 : Option (Grid 12) := box29715_7_gram18_run0Rows.map Grid.ofRows
private theorem box29715_7_gram18_run0_eq : (box29715_7_gram17_left.bind (run row29715Orientation.signs 1 0x8742)) = box29715_7_gram18_run0 := by decide +kernel

private theorem box29715_7_gram18_run : box29715_7_gram17_left.bind (run row29715Orientation.signs 1 0x8742) = box29715_7_gram18_run0 :=
  box29715_7_gram18_run0_eq

private def box29715_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_7_gram18_run0 0 0 1 2 (54873979622446) false).map Grid.toRows)
private def box29715_7_gram18_left : Option (Grid 12) := box29715_7_gram18_leftRows.map Grid.ofRows
private theorem box29715_7_gram18_left_eq : splitChild? row29715Orientation.signs box29715_7_gram18_run0 0 0 1 2 (54873979622446) false = box29715_7_gram18_left := by decide +kernel

private def box29715_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_7_gram18_run0 0 0 1 2 (54873979622446) true).map Grid.toRows)
private def box29715_7_gram18_right : Option (Grid 12) := box29715_7_gram18_rightRows.map Grid.ofRows
private theorem box29715_7_gram18_right_eq : splitChild? row29715Orientation.signs box29715_7_gram18_run0 0 0 1 2 (54873979622446) true = box29715_7_gram18_right := by decide +kernel

private def box29715_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_7_gram18_left.bind (run row29715Orientation.signs 23 0x542121b952b6b265b152b291928152b6b265817471b2b152714292b1425152b6b26552b6b2657182b29192815241))).map Grid.toRows)
private def box29715_7_gram19_run0 : Option (Grid 12) := box29715_7_gram19_run0Rows.map Grid.ofRows
private theorem box29715_7_gram19_run0_eq : (box29715_7_gram18_left.bind (run row29715Orientation.signs 23 0x542121b952b6b265b152b291928152b6b265817471b2b152714292b1425152b6b26552b6b2657182b29192815241)) = box29715_7_gram19_run0 := by decide +kernel

private theorem box29715_7_gram19_run : box29715_7_gram18_left.bind (run row29715Orientation.signs 23 0x542121b952b6b265b152b291928152b6b265817471b2b152714292b1425152b6b26552b6b2657182b29192815241) = box29715_7_gram19_run0 :=
  box29715_7_gram19_run0_eq

def box29715_7_gram19 : Tree 12 := .close 23 0x542121b952b6b265b152b291928152b6b265817471b2b152714292b1425152b6b26552b6b2657182b29192815241
private theorem box29715_7_gram19_checked : box29715_7_gram19.checkToFrom row29715Orientation.signs (fun _ => false) box29715_7_gram18_left = true :=
  Tree.checkToFrom_close_eq box29715_7_gram19_run (by decide +kernel)

private def box29715_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_7_gram18_right.bind (run row29715Orientation.signs 8 0xb321b293b321b2939281832163203210))).map Grid.toRows)
private def box29715_7_gram20_run0 : Option (Grid 12) := box29715_7_gram20_run0Rows.map Grid.ofRows
private theorem box29715_7_gram20_run0_eq : (box29715_7_gram18_right.bind (run row29715Orientation.signs 8 0xb321b293b321b2939281832163203210)) = box29715_7_gram20_run0 := by decide +kernel

private theorem box29715_7_gram20_run : box29715_7_gram18_right.bind (run row29715Orientation.signs 8 0xb321b293b321b2939281832163203210) = box29715_7_gram20_run0 :=
  box29715_7_gram20_run0_eq

private def box29715_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_7_gram20_run0 0 0 2 4 (-87527472333551) false).map Grid.toRows)
private def box29715_7_gram20_left : Option (Grid 12) := box29715_7_gram20_leftRows.map Grid.ofRows
private theorem box29715_7_gram20_left_eq : splitChild? row29715Orientation.signs box29715_7_gram20_run0 0 0 2 4 (-87527472333551) false = box29715_7_gram20_left := by decide +kernel

private def box29715_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_7_gram20_run0 0 0 2 4 (-87527472333551) true).map Grid.toRows)
private def box29715_7_gram20_right : Option (Grid 12) := box29715_7_gram20_rightRows.map Grid.ofRows
private theorem box29715_7_gram20_right_eq : splitChild? row29715Orientation.signs box29715_7_gram20_run0 0 0 2 4 (-87527472333551) true = box29715_7_gram20_right := by decide +kernel

private def box29715_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_7_gram20_left.bind (run row29715Orientation.signs 26 0x105350435362639883968374524343726342634063ba73a5a672867276425321432150217684a253738243828372874260425241))).map Grid.toRows)
private def box29715_7_gram21_run0 : Option (Grid 12) := box29715_7_gram21_run0Rows.map Grid.ofRows
private theorem box29715_7_gram21_run0_eq : (box29715_7_gram20_left.bind (run row29715Orientation.signs 26 0x105350435362639883968374524343726342634063ba73a5a672867276425321432150217684a253738243828372874260425241)) = box29715_7_gram21_run0 := by decide +kernel

private theorem box29715_7_gram21_run : box29715_7_gram20_left.bind (run row29715Orientation.signs 26 0x105350435362639883968374524343726342634063ba73a5a672867276425321432150217684a253738243828372874260425241) = box29715_7_gram21_run0 :=
  box29715_7_gram21_run0_eq

def box29715_7_gram21 : Tree 12 := .close 26 0x105350435362639883968374524343726342634063ba73a5a672867276425321432150217684a253738243828372874260425241
private theorem box29715_7_gram21_checked : box29715_7_gram21.checkToFrom row29715Orientation.signs (fun _ => false) box29715_7_gram20_left = true :=
  Tree.checkToFrom_close_eq box29715_7_gram21_run (by decide +kernel)

private def box29715_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_7_gram20_right.bind (run row29715Orientation.signs 28 0x875475a385637382639883968672837263727632532163ba52b673a5b265a67276428532b321532152b6b2657684a2538742634252414321))).map Grid.toRows)
private def box29715_7_gram22_run0 : Option (Grid 12) := box29715_7_gram22_run0Rows.map Grid.ofRows
private theorem box29715_7_gram22_run0_eq : (box29715_7_gram20_right.bind (run row29715Orientation.signs 28 0x875475a385637382639883968672837263727632532163ba52b673a5b265a67276428532b321532152b6b2657684a2538742634252414321)) = box29715_7_gram22_run0 := by decide +kernel

private theorem box29715_7_gram22_run : box29715_7_gram20_right.bind (run row29715Orientation.signs 28 0x875475a385637382639883968672837263727632532163ba52b673a5b265a67276428532b321532152b6b2657684a2538742634252414321) = box29715_7_gram22_run0 :=
  box29715_7_gram22_run0_eq

def box29715_7_gram22 : Tree 12 := .close 28 0x875475a385637382639883968672837263727632532163ba52b673a5b265a67276428532b321532152b6b2657684a2538742634252414321
private theorem box29715_7_gram22_checked : box29715_7_gram22.checkToFrom row29715Orientation.signs (fun _ => false) box29715_7_gram20_right = true :=
  Tree.checkToFrom_close_eq box29715_7_gram22_run (by decide +kernel)

def box29715_7_gram20 : Tree 12 := .split 8 0xb321b293b321b2939281832163203210 2 4 (-87527472333551) box29715_7_gram21 box29715_7_gram22
private theorem box29715_7_gram20_checked : box29715_7_gram20.checkToFrom row29715Orientation.signs (fun _ => false) box29715_7_gram18_right = true :=
  Tree.checkToFrom_split_eq box29715_7_gram20_run box29715_7_gram20_left_eq box29715_7_gram20_right_eq box29715_7_gram21_checked box29715_7_gram22_checked

def box29715_7_gram18 : Tree 12 := .split 1 0x8742 1 2 (54873979622446) box29715_7_gram19 box29715_7_gram20
private theorem box29715_7_gram18_checked : box29715_7_gram18.checkToFrom row29715Orientation.signs (fun _ => false) box29715_7_gram17_left = true :=
  Tree.checkToFrom_split_eq box29715_7_gram18_run box29715_7_gram18_left_eq box29715_7_gram18_right_eq box29715_7_gram19_checked box29715_7_gram20_checked

private def box29715_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_7_gram17_right.bind (run row29715Orientation.signs 3 0x874242878742))).map Grid.toRows)
private def box29715_7_gram23_run0 : Option (Grid 12) := box29715_7_gram23_run0Rows.map Grid.ofRows
private theorem box29715_7_gram23_run0_eq : (box29715_7_gram17_right.bind (run row29715Orientation.signs 3 0x874242878742)) = box29715_7_gram23_run0 := by decide +kernel

private theorem box29715_7_gram23_run : box29715_7_gram17_right.bind (run row29715Orientation.signs 3 0x874242878742) = box29715_7_gram23_run0 :=
  box29715_7_gram23_run0_eq

def box29715_7_gram23 : Tree 12 := .close 3 0x874242878742
private theorem box29715_7_gram23_checked : box29715_7_gram23.checkToFrom row29715Orientation.signs (fun _ => false) box29715_7_gram17_right = true :=
  Tree.checkToFrom_close_eq box29715_7_gram23_run (by decide +kernel)

def box29715_7_gram17 : Tree 12 := .split 0 0x0 2 4 (-65996749442504) box29715_7_gram18 box29715_7_gram23
private theorem box29715_7_gram17_checked : box29715_7_gram17.checkToFrom row29715Orientation.signs (fun _ => false) box29715_7_gram16_left = true :=
  Tree.checkToFrom_split_eq box29715_7_gram17_run box29715_7_gram17_left_eq box29715_7_gram17_right_eq box29715_7_gram18_checked box29715_7_gram23_checked

private def box29715_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_7_gram16_right.bind (run row29715Orientation.signs 16 0x715475a37382713283215321321052b6b2655273738283212130321021303210))).map Grid.toRows)
private def box29715_7_gram24_run0 : Option (Grid 12) := box29715_7_gram24_run0Rows.map Grid.ofRows
private theorem box29715_7_gram24_run0_eq : (box29715_7_gram16_right.bind (run row29715Orientation.signs 16 0x715475a37382713283215321321052b6b2655273738283212130321021303210)) = box29715_7_gram24_run0 := by decide +kernel

private theorem box29715_7_gram24_run : box29715_7_gram16_right.bind (run row29715Orientation.signs 16 0x715475a37382713283215321321052b6b2655273738283212130321021303210) = box29715_7_gram24_run0 :=
  box29715_7_gram24_run0_eq

def box29715_7_gram24 : Tree 12 := .close 16 0x715475a37382713283215321321052b6b2655273738283212130321021303210
private theorem box29715_7_gram24_checked : box29715_7_gram24.checkToFrom row29715Orientation.signs (fun _ => false) box29715_7_gram16_right = true :=
  Tree.checkToFrom_close_eq box29715_7_gram24_run (by decide +kernel)

def box29715_7_gram16 : Tree 12 := .split 1 0x8742 1 2 (87516924846800) box29715_7_gram17 box29715_7_gram24
private theorem box29715_7_gram16_checked : box29715_7_gram16.checkToFrom row29715Orientation.signs (fun _ => false) box29715_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box29715_7_gram16_run box29715_7_gram16_left_eq box29715_7_gram16_right_eq box29715_7_gram17_checked box29715_7_gram24_checked

def box29715_7_gram0 : Tree 12 := .split 2 0x73a5a470 2 4 (-109058195224598) box29715_7_gram1 box29715_7_gram16
private theorem box29715_7_gram0_checked : box29715_7_gram0.checkToFrom row29715Orientation.signs (fun _ => false) box29715_7_start = true :=
  Tree.checkToFrom_split_eq box29715_7_gram0_run box29715_7_gram0_left_eq box29715_7_gram0_right_eq box29715_7_gram1_checked box29715_7_gram16_checked

def box29715_7 : CoherenceTree 12 := .box box29715_7_gram0

theorem box29715_7_checked : box29715_7.withAngles row29715Pattern row29715Orientation.signs row29715Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29715Pattern) (s := row29715Orientation.signs) (cuts := row29715Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box29715_7_gram0)
    box29715_7_start_eq box29715_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
