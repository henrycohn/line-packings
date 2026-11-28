module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box06.Bounds

/-! # Gram checks for row 28422 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box28422_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_6_gram6_right.bind (run row28422Orientation.signs 2 0x97817140))).map Grid.toRows)
private def box28422_6_gram22_run0 : Option (Grid 12) := box28422_6_gram22_run0Rows.map Grid.ofRows
private theorem box28422_6_gram22_run0_eq : (box28422_6_gram6_right.bind (run row28422Orientation.signs 2 0x97817140)) = box28422_6_gram22_run0 := by decide +kernel

private theorem box28422_6_gram22_run : box28422_6_gram6_right.bind (run row28422Orientation.signs 2 0x97817140) = box28422_6_gram22_run0 :=
  box28422_6_gram22_run0_eq

private def box28422_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_6_gram22_run0 0 0 0 7 (159796477886776) false).map Grid.toRows)
private def box28422_6_gram22_left : Option (Grid 12) := box28422_6_gram22_leftRows.map Grid.ofRows
private theorem box28422_6_gram22_left_eq : splitChild? row28422Orientation.signs box28422_6_gram22_run0 0 0 0 7 (159796477886776) false = box28422_6_gram22_left := by decide +kernel

private def box28422_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_6_gram22_run0 0 0 0 7 (159796477886776) true).map Grid.toRows)
private def box28422_6_gram22_right : Option (Grid 12) := box28422_6_gram22_rightRows.map Grid.ofRows
private theorem box28422_6_gram22_right_eq : splitChild? row28422Orientation.signs box28422_6_gram22_run0 0 0 0 7 (159796477886776) true = box28422_6_gram22_right := by decide +kernel

private def box28422_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_6_gram22_left.bind (run row28422Orientation.signs 32 0x108481748074849380937481987197a074a07190a94071a970a9a097a0919781a940a140a09771a497817481a1907190a940a087a89397817190a9409783a072a291219073409276a194a9747692739074809740))).map Grid.toRows)
private def box28422_6_gram23_run0 : Option (Grid 12) := box28422_6_gram23_run0Rows.map Grid.ofRows
private theorem box28422_6_gram23_run0_eq : (box28422_6_gram22_left.bind (run row28422Orientation.signs 32 0x108481748074849380937481987197a074a07190a94071a970a9a097a0919781a940a140a09771a497817481a1907190a940a087a89397817190a9409783a072a291219073409276a194a9747692739074809740)) = box28422_6_gram23_run0 := by decide +kernel

private def box28422_6_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_6_gram23_run0.bind (run row28422Orientation.signs 10 0x108481748074849380937481987197a074a07190))).map Grid.toRows)
private def box28422_6_gram23_run32 : Option (Grid 12) := box28422_6_gram23_run32Rows.map Grid.ofRows
private theorem box28422_6_gram23_run32_eq : (box28422_6_gram23_run0.bind (run row28422Orientation.signs 10 0x108481748074849380937481987197a074a07190)) = box28422_6_gram23_run32 := by decide +kernel

private theorem box28422_6_gram23_run : box28422_6_gram22_left.bind (run row28422Orientation.signs 42 0x108481748074849380937481987197a074a07190a94071a970a9a097a0919781a940a140a09771a497817481a1907190a940a087a89397817190a9409783a072a291219073409276a194a9747692739074809740) = box28422_6_gram23_run32 :=
  run_from_eq row28422Orientation.signs 32 10 0x108481748074849380937481987197a074a07190a94071a970a9a097a0919781a940a140a09771a497817481a1907190a940a087a89397817190a9409783a072a291219073409276a194a9747692739074809740 box28422_6_gram23_run0_eq (box28422_6_gram23_run32_eq)

def box28422_6_gram23 : Tree 12 := .close 42 0x108481748074849380937481987197a074a07190a94071a970a9a097a0919781a940a140a09771a497817481a1907190a940a087a89397817190a9409783a072a291219073409276a194a9747692739074809740
private theorem box28422_6_gram23_checked : box28422_6_gram23.checkToFrom row28422Orientation.signs (fun _ => false) box28422_6_gram22_left = true :=
  Tree.checkToFrom_close_eq box28422_6_gram23_run (by decide +kernel)

private def box28422_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_6_gram22_right.bind (run row28422Orientation.signs 3 0x978171909740))).map Grid.toRows)
private def box28422_6_gram24_run0 : Option (Grid 12) := box28422_6_gram24_run0Rows.map Grid.ofRows
private theorem box28422_6_gram24_run0_eq : (box28422_6_gram22_right.bind (run row28422Orientation.signs 3 0x978171909740)) = box28422_6_gram24_run0 := by decide +kernel

private theorem box28422_6_gram24_run : box28422_6_gram22_right.bind (run row28422Orientation.signs 3 0x978171909740) = box28422_6_gram24_run0 :=
  box28422_6_gram24_run0_eq

private def box28422_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_6_gram24_run0 0 0 4 7 (-66641564686245) false).map Grid.toRows)
private def box28422_6_gram24_left : Option (Grid 12) := box28422_6_gram24_leftRows.map Grid.ofRows
private theorem box28422_6_gram24_left_eq : splitChild? row28422Orientation.signs box28422_6_gram24_run0 0 0 4 7 (-66641564686245) false = box28422_6_gram24_left := by decide +kernel

private def box28422_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_6_gram24_run0 0 0 4 7 (-66641564686245) true).map Grid.toRows)
private def box28422_6_gram24_right : Option (Grid 12) := box28422_6_gram24_rightRows.map Grid.ofRows
private theorem box28422_6_gram24_right_eq : splitChild? row28422Orientation.signs box28422_6_gram24_run0 0 0 4 7 (-66641564686245) true = box28422_6_gram24_right := by decide +kernel

private def box28422_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_6_gram24_left.bind (run row28422Orientation.signs 2 0x42979740))).map Grid.toRows)
private def box28422_6_gram25_run0 : Option (Grid 12) := box28422_6_gram25_run0Rows.map Grid.ofRows
private theorem box28422_6_gram25_run0_eq : (box28422_6_gram24_left.bind (run row28422Orientation.signs 2 0x42979740)) = box28422_6_gram25_run0 := by decide +kernel

private theorem box28422_6_gram25_run : box28422_6_gram24_left.bind (run row28422Orientation.signs 2 0x42979740) = box28422_6_gram25_run0 :=
  box28422_6_gram25_run0_eq

private def box28422_6_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_6_gram25_run0 0 0 0 7 (183085206186909) false).map Grid.toRows)
private def box28422_6_gram25_left : Option (Grid 12) := box28422_6_gram25_leftRows.map Grid.ofRows
private theorem box28422_6_gram25_left_eq : splitChild? row28422Orientation.signs box28422_6_gram25_run0 0 0 0 7 (183085206186909) false = box28422_6_gram25_left := by decide +kernel

private def box28422_6_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_6_gram25_run0 0 0 0 7 (183085206186909) true).map Grid.toRows)
private def box28422_6_gram25_right : Option (Grid 12) := box28422_6_gram25_rightRows.map Grid.ofRows
private theorem box28422_6_gram25_right_eq : splitChild? row28422Orientation.signs box28422_6_gram25_run0 0 0 0 7 (183085206186909) true = box28422_6_gram25_right := by decide +kernel

private def box28422_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_6_gram25_left.bind (run row28422Orientation.signs 32 0x61a565a3a653654354a1a69064906190a940a640a34063a960a9a6976197a0976493a6726072a091a290a190a9407620612063a960a9a697a097607297819871a0416390a1907190a940a097a0879276a974769297819871719092709740))).map Grid.toRows)
private def box28422_6_gram26_run0 : Option (Grid 12) := box28422_6_gram26_run0Rows.map Grid.ofRows
private theorem box28422_6_gram26_run0_eq : (box28422_6_gram25_left.bind (run row28422Orientation.signs 32 0x61a565a3a653654354a1a69064906190a940a640a34063a960a9a6976197a0976493a6726072a091a290a190a9407620612063a960a9a697a097607297819871a0416390a1907190a940a097a0879276a974769297819871719092709740)) = box28422_6_gram26_run0 := by decide +kernel

private def box28422_6_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_6_gram26_run0.bind (run row28422Orientation.signs 15 0x61a565a3a653654354a1a69064906190a940a640a34063a960a9a6976197))).map Grid.toRows)
private def box28422_6_gram26_run32 : Option (Grid 12) := box28422_6_gram26_run32Rows.map Grid.ofRows
private theorem box28422_6_gram26_run32_eq : (box28422_6_gram26_run0.bind (run row28422Orientation.signs 15 0x61a565a3a653654354a1a69064906190a940a640a34063a960a9a6976197)) = box28422_6_gram26_run32 := by decide +kernel

private theorem box28422_6_gram26_run : box28422_6_gram25_left.bind (run row28422Orientation.signs 47 0x61a565a3a653654354a1a69064906190a940a640a34063a960a9a6976197a0976493a6726072a091a290a190a9407620612063a960a9a697a097607297819871a0416390a1907190a940a097a0879276a974769297819871719092709740) = box28422_6_gram26_run32 :=
  run_from_eq row28422Orientation.signs 32 15 0x61a565a3a653654354a1a69064906190a940a640a34063a960a9a6976197a0976493a6726072a091a290a190a9407620612063a960a9a697a097607297819871a0416390a1907190a940a097a0879276a974769297819871719092709740 box28422_6_gram26_run0_eq (box28422_6_gram26_run32_eq)

def box28422_6_gram26 : Tree 12 := .close 47 0x61a565a3a653654354a1a69064906190a940a640a34063a960a9a6976197a0976493a6726072a091a290a190a9407620612063a960a9a697a097607297819871a0416390a1907190a940a097a0879276a974769297819871719092709740
private theorem box28422_6_gram26_checked : box28422_6_gram26.checkToFrom row28422Orientation.signs (fun _ => false) box28422_6_gram25_left = true :=
  Tree.checkToFrom_close_eq box28422_6_gram26_run (by decide +kernel)

private def box28422_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_6_gram25_right.bind (run row28422Orientation.signs 22 0x6072a0979276b1a56390a190a940a097a940a097a940a097a094a97476929781428171909270827097407320))).map Grid.toRows)
private def box28422_6_gram27_run0 : Option (Grid 12) := box28422_6_gram27_run0Rows.map Grid.ofRows
private theorem box28422_6_gram27_run0_eq : (box28422_6_gram25_right.bind (run row28422Orientation.signs 22 0x6072a0979276b1a56390a190a940a097a940a097a940a097a094a97476929781428171909270827097407320)) = box28422_6_gram27_run0 := by decide +kernel

private theorem box28422_6_gram27_run : box28422_6_gram25_right.bind (run row28422Orientation.signs 22 0x6072a0979276b1a56390a190a940a097a940a097a940a097a094a97476929781428171909270827097407320) = box28422_6_gram27_run0 :=
  box28422_6_gram27_run0_eq

private def box28422_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_6_gram27_run0 0 0 4 7 (-89930292986378) false).map Grid.toRows)
private def box28422_6_gram27_left : Option (Grid 12) := box28422_6_gram27_leftRows.map Grid.ofRows
private theorem box28422_6_gram27_left_eq : splitChild? row28422Orientation.signs box28422_6_gram27_run0 0 0 4 7 (-89930292986378) false = box28422_6_gram27_left := by decide +kernel

private def box28422_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_6_gram27_run0 0 0 4 7 (-89930292986378) true).map Grid.toRows)
private def box28422_6_gram27_right : Option (Grid 12) := box28422_6_gram27_rightRows.map Grid.ofRows
private theorem box28422_6_gram27_right_eq : splitChild? row28422Orientation.signs box28422_6_gram27_run0 0 0 4 7 (-89930292986378) true = box28422_6_gram27_right := by decide +kernel

private def box28422_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_6_gram27_left.bind (run row28422Orientation.signs 32 0x60a9b296a6b5b1a565a3b983ba91a6b5b3a5b1a565a3ba91ba90b1a5b084b451ba90a690a190a94063a9a097b496b1a5b0845491b451ba906490b1a5b08495a35491b451ba90a94060a9a097b496b1a5b08495a3b451ba906490b1a5b0845491b451ba90a94060a9a097b496b1a5b08495a3b451ba906490a940a64060a9a6976197a097b4969276b084607276425491b451b0515041649095a36493619360725491a94063a960a9a697a09795a37692a0914231a190a9402130a097b4717190927042703270a94097407340))).map Grid.toRows)
private def box28422_6_gram28_run0 : Option (Grid 12) := box28422_6_gram28_run0Rows.map Grid.ofRows
private theorem box28422_6_gram28_run0_eq : (box28422_6_gram27_left.bind (run row28422Orientation.signs 32 0x60a9b296a6b5b1a565a3b983ba91a6b5b3a5b1a565a3ba91ba90b1a5b084b451ba90a690a190a94063a9a097b496b1a5b0845491b451ba906490b1a5b08495a35491b451ba90a94060a9a097b496b1a5b08495a3b451ba906490b1a5b0845491b451ba90a94060a9a097b496b1a5b08495a3b451ba906490a940a64060a9a6976197a097b4969276b084607276425491b451b0515041649095a36493619360725491a94063a960a9a697a09795a37692a0914231a190a9402130a097b4717190927042703270a94097407340)) = box28422_6_gram28_run0 := by decide +kernel

private def box28422_6_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_6_gram28_run0.bind (run row28422Orientation.signs 32 0x60a9b296a6b5b1a565a3b983ba91a6b5b3a5b1a565a3ba91ba90b1a5b084b451ba90a690a190a94063a9a097b496b1a5b0845491b451ba906490b1a5b08495a35491b451ba90a94060a9a097b496b1a5b08495a3b451ba906490b1a5b0845491b451ba90a94060a9a097b496b1a5b08495a3b451ba906490a940a64060a9a6976197a097b4969276b0846072))).map Grid.toRows)
private def box28422_6_gram28_run32 : Option (Grid 12) := box28422_6_gram28_run32Rows.map Grid.ofRows
private theorem box28422_6_gram28_run32_eq : (box28422_6_gram28_run0.bind (run row28422Orientation.signs 32 0x60a9b296a6b5b1a565a3b983ba91a6b5b3a5b1a565a3ba91ba90b1a5b084b451ba90a690a190a94063a9a097b496b1a5b0845491b451ba906490b1a5b08495a35491b451ba90a94060a9a097b496b1a5b08495a3b451ba906490b1a5b0845491b451ba90a94060a9a097b496b1a5b08495a3b451ba906490a940a64060a9a6976197a097b4969276b0846072)) = box28422_6_gram28_run32 := by decide +kernel

private def box28422_6_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_6_gram28_run32.bind (run row28422Orientation.signs 32 0x60a9b296a6b5b1a565a3b983ba91a6b5b3a5b1a565a3ba91ba90b1a5b084b451ba90a690a190a94063a9a097b496b1a5b0845491b451ba906490b1a5b08495a35491b451ba90a94060a9a097))).map Grid.toRows)
private def box28422_6_gram28_run64 : Option (Grid 12) := box28422_6_gram28_run64Rows.map Grid.ofRows
private theorem box28422_6_gram28_run64_eq : (box28422_6_gram28_run32.bind (run row28422Orientation.signs 32 0x60a9b296a6b5b1a565a3b983ba91a6b5b3a5b1a565a3ba91ba90b1a5b084b451ba90a690a190a94063a9a097b496b1a5b0845491b451ba906490b1a5b08495a35491b451ba90a94060a9a097)) = box28422_6_gram28_run64 := by decide +kernel

private def box28422_6_gram28_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_6_gram28_run64.bind (run row28422Orientation.signs 6 0x60a9b296a6b5b1a565a3b983))).map Grid.toRows)
private def box28422_6_gram28_run96 : Option (Grid 12) := box28422_6_gram28_run96Rows.map Grid.ofRows
private theorem box28422_6_gram28_run96_eq : (box28422_6_gram28_run64.bind (run row28422Orientation.signs 6 0x60a9b296a6b5b1a565a3b983)) = box28422_6_gram28_run96 := by decide +kernel

private theorem box28422_6_gram28_run : box28422_6_gram27_left.bind (run row28422Orientation.signs 102 0x60a9b296a6b5b1a565a3b983ba91a6b5b3a5b1a565a3ba91ba90b1a5b084b451ba90a690a190a94063a9a097b496b1a5b0845491b451ba906490b1a5b08495a35491b451ba90a94060a9a097b496b1a5b08495a3b451ba906490b1a5b0845491b451ba90a94060a9a097b496b1a5b08495a3b451ba906490a940a64060a9a6976197a097b4969276b084607276425491b451b0515041649095a36493619360725491a94063a960a9a697a09795a37692a0914231a190a9402130a097b4717190927042703270a94097407340) = box28422_6_gram28_run96 :=
  run_from_eq row28422Orientation.signs 32 70 0x60a9b296a6b5b1a565a3b983ba91a6b5b3a5b1a565a3ba91ba90b1a5b084b451ba90a690a190a94063a9a097b496b1a5b0845491b451ba906490b1a5b08495a35491b451ba90a94060a9a097b496b1a5b08495a3b451ba906490b1a5b0845491b451ba90a94060a9a097b496b1a5b08495a3b451ba906490a940a64060a9a6976197a097b4969276b084607276425491b451b0515041649095a36493619360725491a94063a960a9a697a09795a37692a0914231a190a9402130a097b4717190927042703270a94097407340 box28422_6_gram28_run0_eq (run_from_eq row28422Orientation.signs 32 38 0x60a9b296a6b5b1a565a3b983ba91a6b5b3a5b1a565a3ba91ba90b1a5b084b451ba90a690a190a94063a9a097b496b1a5b0845491b451ba906490b1a5b08495a35491b451ba90a94060a9a097b496b1a5b08495a3b451ba906490b1a5b0845491b451ba90a94060a9a097b496b1a5b08495a3b451ba906490a940a64060a9a6976197a097b4969276b0846072 box28422_6_gram28_run32_eq (run_from_eq row28422Orientation.signs 32 6 0x60a9b296a6b5b1a565a3b983ba91a6b5b3a5b1a565a3ba91ba90b1a5b084b451ba90a690a190a94063a9a097b496b1a5b0845491b451ba906490b1a5b08495a35491b451ba90a94060a9a097 box28422_6_gram28_run64_eq (box28422_6_gram28_run96_eq)))

private def box28422_6_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_6_gram28_run96 0 0 0 7 (194729570336976) false).map Grid.toRows)
private def box28422_6_gram28_left : Option (Grid 12) := box28422_6_gram28_leftRows.map Grid.ofRows
private theorem box28422_6_gram28_left_eq : splitChild? row28422Orientation.signs box28422_6_gram28_run96 0 0 0 7 (194729570336976) false = box28422_6_gram28_left := by decide +kernel

private def box28422_6_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_6_gram28_run96 0 0 0 7 (194729570336976) true).map Grid.toRows)
private def box28422_6_gram28_right : Option (Grid 12) := box28422_6_gram28_rightRows.map Grid.ofRows
private theorem box28422_6_gram28_right_eq : splitChild? row28422Orientation.signs box28422_6_gram28_run96 0 0 0 7 (194729570336976) true = box28422_6_gram28_right := by decide +kernel

private def box28422_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_6_gram28_left.bind (run row28422Orientation.signs 4 0xb791b78197407140))).map Grid.toRows)
private def box28422_6_gram29_run0 : Option (Grid 12) := box28422_6_gram29_run0Rows.map Grid.ofRows
private theorem box28422_6_gram29_run0_eq : (box28422_6_gram28_left.bind (run row28422Orientation.signs 4 0xb791b78197407140)) = box28422_6_gram29_run0 := by decide +kernel

private theorem box28422_6_gram29_run : box28422_6_gram28_left.bind (run row28422Orientation.signs 4 0xb791b78197407140) = box28422_6_gram29_run0 :=
  box28422_6_gram29_run0_eq

def box28422_6_gram29 : Tree 12 := .close 4 0xb791b78197407140
private theorem box28422_6_gram29_checked : box28422_6_gram29.checkToFrom row28422Orientation.signs (fun _ => false) box28422_6_gram28_left = true :=
  Tree.checkToFrom_close_eq box28422_6_gram29_run (by decide +kernel)

private def box28422_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_6_gram28_right.bind (run row28422Orientation.signs 13 0xb072b062b791b091b781b2818271b06171906190219092709740))).map Grid.toRows)
private def box28422_6_gram30_run0 : Option (Grid 12) := box28422_6_gram30_run0Rows.map Grid.ofRows
private theorem box28422_6_gram30_run0_eq : (box28422_6_gram28_right.bind (run row28422Orientation.signs 13 0xb072b062b791b091b781b2818271b06171906190219092709740)) = box28422_6_gram30_run0 := by decide +kernel

private theorem box28422_6_gram30_run : box28422_6_gram28_right.bind (run row28422Orientation.signs 13 0xb072b062b791b091b781b2818271b06171906190219092709740) = box28422_6_gram30_run0 :=
  box28422_6_gram30_run0_eq

def box28422_6_gram30 : Tree 12 := .close 13 0xb072b062b791b091b781b2818271b06171906190219092709740
private theorem box28422_6_gram30_checked : box28422_6_gram30.checkToFrom row28422Orientation.signs (fun _ => false) box28422_6_gram28_right = true :=
  Tree.checkToFrom_close_eq box28422_6_gram30_run (by decide +kernel)

def box28422_6_gram28 : Tree 12 := .split 102 0x60a9b296a6b5b1a565a3b983ba91a6b5b3a5b1a565a3ba91ba90b1a5b084b451ba90a690a190a94063a9a097b496b1a5b0845491b451ba906490b1a5b08495a35491b451ba90a94060a9a097b496b1a5b08495a3b451ba906490b1a5b0845491b451ba90a94060a9a097b496b1a5b08495a3b451ba906490a940a64060a9a6976197a097b4969276b084607276425491b451b0515041649095a36493619360725491a94063a960a9a697a09795a37692a0914231a190a9402130a097b4717190927042703270a94097407340 0 7 (194729570336976) box28422_6_gram29 box28422_6_gram30
private theorem box28422_6_gram28_checked : box28422_6_gram28.checkToFrom row28422Orientation.signs (fun _ => false) box28422_6_gram27_left = true :=
  Tree.checkToFrom_split_eq box28422_6_gram28_run box28422_6_gram28_left_eq box28422_6_gram28_right_eq box28422_6_gram29_checked box28422_6_gram30_checked

private def box28422_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_6_gram27_right.bind (run row28422Orientation.signs 32 0x409660946492647260729281428198718271423171902190927081309720762060a9a697a08792767184a8748074a893849381937692978198717190a9409740))).map Grid.toRows)
private def box28422_6_gram31_run0 : Option (Grid 12) := box28422_6_gram31_run0Rows.map Grid.ofRows
private theorem box28422_6_gram31_run0_eq : (box28422_6_gram27_right.bind (run row28422Orientation.signs 32 0x409660946492647260729281428198718271423171902190927081309720762060a9a697a08792767184a8748074a893849381937692978198717190a9409740)) = box28422_6_gram31_run0 := by decide +kernel

private theorem box28422_6_gram31_run : box28422_6_gram27_right.bind (run row28422Orientation.signs 32 0x409660946492647260729281428198718271423171902190927081309720762060a9a697a08792767184a8748074a893849381937692978198717190a9409740) = box28422_6_gram31_run0 :=
  box28422_6_gram31_run0_eq

def box28422_6_gram31 : Tree 12 := .close 32 0x409660946492647260729281428198718271423171902190927081309720762060a9a697a08792767184a8748074a893849381937692978198717190a9409740
private theorem box28422_6_gram31_checked : box28422_6_gram31.checkToFrom row28422Orientation.signs (fun _ => false) box28422_6_gram27_right = true :=
  Tree.checkToFrom_close_eq box28422_6_gram31_run (by decide +kernel)

def box28422_6_gram27 : Tree 12 := .split 22 0x6072a0979276b1a56390a190a940a097a940a097a940a097a094a97476929781428171909270827097407320 4 7 (-89930292986378) box28422_6_gram28 box28422_6_gram31
private theorem box28422_6_gram27_checked : box28422_6_gram27.checkToFrom row28422Orientation.signs (fun _ => false) box28422_6_gram25_right = true :=
  Tree.checkToFrom_split_eq box28422_6_gram27_run box28422_6_gram27_left_eq box28422_6_gram27_right_eq box28422_6_gram28_checked box28422_6_gram31_checked

def box28422_6_gram25 : Tree 12 := .split 2 0x42979740 0 7 (183085206186909) box28422_6_gram26 box28422_6_gram27
private theorem box28422_6_gram25_checked : box28422_6_gram25.checkToFrom row28422Orientation.signs (fun _ => false) box28422_6_gram24_left = true :=
  Tree.checkToFrom_split_eq box28422_6_gram25_run box28422_6_gram25_left_eq box28422_6_gram25_right_eq box28422_6_gram26_checked box28422_6_gram27_checked

private def box28422_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_6_gram24_right.bind (run row28422Orientation.signs 5 0x80748093987197407140))).map Grid.toRows)
private def box28422_6_gram32_run0 : Option (Grid 12) := box28422_6_gram32_run0Rows.map Grid.ofRows
private theorem box28422_6_gram32_run0_eq : (box28422_6_gram24_right.bind (run row28422Orientation.signs 5 0x80748093987197407140)) = box28422_6_gram32_run0 := by decide +kernel

private theorem box28422_6_gram32_run : box28422_6_gram24_right.bind (run row28422Orientation.signs 5 0x80748093987197407140) = box28422_6_gram32_run0 :=
  box28422_6_gram32_run0_eq

def box28422_6_gram32 : Tree 12 := .close 5 0x80748093987197407140
private theorem box28422_6_gram32_checked : box28422_6_gram32.checkToFrom row28422Orientation.signs (fun _ => false) box28422_6_gram24_right = true :=
  Tree.checkToFrom_close_eq box28422_6_gram32_run (by decide +kernel)

def box28422_6_gram24 : Tree 12 := .split 3 0x978171909740 4 7 (-66641564686245) box28422_6_gram25 box28422_6_gram32
private theorem box28422_6_gram24_checked : box28422_6_gram24.checkToFrom row28422Orientation.signs (fun _ => false) box28422_6_gram22_right = true :=
  Tree.checkToFrom_split_eq box28422_6_gram24_run box28422_6_gram24_left_eq box28422_6_gram24_right_eq box28422_6_gram25_checked box28422_6_gram32_checked

def box28422_6_gram22 : Tree 12 := .split 2 0x97817140 0 7 (159796477886776) box28422_6_gram23 box28422_6_gram24
theorem box28422_6_gram22_checked : box28422_6_gram22.checkToFrom row28422Orientation.signs (fun _ => false) box28422_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box28422_6_gram22_run box28422_6_gram22_left_eq box28422_6_gram22_right_eq box28422_6_gram23_checked box28422_6_gram24_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
