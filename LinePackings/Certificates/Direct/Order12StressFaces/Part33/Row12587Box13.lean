module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12587Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12587Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12587 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12587_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12587Pattern row12587Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box12587_13_start : Option (Grid 12) := box12587_13_startRows.map Grid.ofRows
private theorem box12587_13_start_eq : (some (angleStart row12587Pattern row12587Cuts (208590549928640, 208959985835573))) = box12587_13_start := by decide +kernel

private def box12587_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_13_start.bind (run row12587Orientation.signs 22 0xb384b49381434031439842a5a265b3849384b493b08398433210b39843985394b384b4939083984365a24381))).map Grid.toRows)
private def box12587_13_gram0_run0 : Option (Grid 12) := box12587_13_gram0_run0Rows.map Grid.ofRows
private theorem box12587_13_gram0_run0_eq : (box12587_13_start.bind (run row12587Orientation.signs 22 0xb384b49381434031439842a5a265b3849384b493b08398433210b39843985394b384b4939083984365a24381)) = box12587_13_gram0_run0 := by decide +kernel

private theorem box12587_13_gram0_run : box12587_13_start.bind (run row12587Orientation.signs 22 0xb384b49381434031439842a5a265b3849384b493b08398433210b39843985394b384b4939083984365a24381) = box12587_13_gram0_run0 :=
  box12587_13_gram0_run0_eq

private def box12587_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_13_gram0_run0 0 0 3 10 (-123428460949305) false).map Grid.toRows)
private def box12587_13_gram0_left : Option (Grid 12) := box12587_13_gram0_leftRows.map Grid.ofRows
private theorem box12587_13_gram0_left_eq : splitChild? row12587Orientation.signs box12587_13_gram0_run0 0 0 3 10 (-123428460949305) false = box12587_13_gram0_left := by decide +kernel

private def box12587_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_13_gram0_run0 0 0 3 10 (-123428460949305) true).map Grid.toRows)
private def box12587_13_gram0_right : Option (Grid 12) := box12587_13_gram0_rightRows.map Grid.ofRows
private theorem box12587_13_gram0_right_eq : splitChild? row12587Orientation.signs box12587_13_gram0_run0 0 0 3 10 (-123428460949305) true = box12587_13_gram0_right := by decide +kernel

private def box12587_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_13_gram0_left.bind (run row12587Orientation.signs 32 0xa3945394a9848493819365a2324064ba93a7a26595a4a394a984ba64849365a264b9b49893a7a394a9849184849393a7659795a4a394a984849396ba64baba98a943))).map Grid.toRows)
private def box12587_13_gram1_run0 : Option (Grid 12) := box12587_13_gram1_run0Rows.map Grid.ofRows
private theorem box12587_13_gram1_run0_eq : (box12587_13_gram0_left.bind (run row12587Orientation.signs 32 0xa3945394a9848493819365a2324064ba93a7a26595a4a394a984ba64849365a264b9b49893a7a394a9849184849393a7659795a4a394a984849396ba64baba98a943)) = box12587_13_gram1_run0 := by decide +kernel

private def box12587_13_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_13_gram1_run0.bind (run row12587Orientation.signs 1 0xa394))).map Grid.toRows)
private def box12587_13_gram1_run32 : Option (Grid 12) := box12587_13_gram1_run32Rows.map Grid.ofRows
private theorem box12587_13_gram1_run32_eq : (box12587_13_gram1_run0.bind (run row12587Orientation.signs 1 0xa394)) = box12587_13_gram1_run32 := by decide +kernel

private theorem box12587_13_gram1_run : box12587_13_gram0_left.bind (run row12587Orientation.signs 33 0xa3945394a9848493819365a2324064ba93a7a26595a4a394a984ba64849365a264b9b49893a7a394a9849184849393a7659795a4a394a984849396ba64baba98a943) = box12587_13_gram1_run32 :=
  run_from_eq row12587Orientation.signs 32 1 0xa3945394a9848493819365a2324064ba93a7a26595a4a394a984ba64849365a264b9b49893a7a394a9849184849393a7659795a4a394a984849396ba64baba98a943 box12587_13_gram1_run0_eq (box12587_13_gram1_run32_eq)

private def box12587_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_13_gram1_run32 0 0 3 10 (-159454156867389) false).map Grid.toRows)
private def box12587_13_gram1_left : Option (Grid 12) := box12587_13_gram1_leftRows.map Grid.ofRows
private theorem box12587_13_gram1_left_eq : splitChild? row12587Orientation.signs box12587_13_gram1_run32 0 0 3 10 (-159454156867389) false = box12587_13_gram1_left := by decide +kernel

private def box12587_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_13_gram1_run32 0 0 3 10 (-159454156867389) true).map Grid.toRows)
private def box12587_13_gram1_right : Option (Grid 12) := box12587_13_gram1_rightRows.map Grid.ofRows
private theorem box12587_13_gram1_right_eq : splitChild? row12587Orientation.signs box12587_13_gram1_run32 0 0 3 10 (-159454156867389) true = box12587_13_gram1_right := by decide +kernel

private def box12587_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_13_gram1_left.bind (run row12587Orientation.signs 32 0x5094906340639053605396436043536250626052653263a1a67161a032406430613060ba64b963b943a8ba98b49893a7a6976597b0a640a664a542a5a26595a4a3945394a9849084a05440a38493a173a07350739843b043604365a25362b062506260524031324064b963b943a8ba98b498b39893a7a6976597b2a642a5a26595a4a3945394a9846084849371835073984381437081403196ba86ba64b943a8ba9893a7a697659796a495a453a487a3a943))).map Grid.toRows)
private def box12587_13_gram2_run0 : Option (Grid 12) := box12587_13_gram2_run0Rows.map Grid.ofRows
private theorem box12587_13_gram2_run0_eq : (box12587_13_gram1_left.bind (run row12587Orientation.signs 32 0x5094906340639053605396436043536250626052653263a1a67161a032406430613060ba64b963b943a8ba98b49893a7a6976597b0a640a664a542a5a26595a4a3945394a9849084a05440a38493a173a07350739843b043604365a25362b062506260524031324064b963b943a8ba98b498b39893a7a6976597b2a642a5a26595a4a3945394a9846084849371835073984381437081403196ba86ba64b943a8ba9893a7a697659796a495a453a487a3a943)) = box12587_13_gram2_run0 := by decide +kernel

private def box12587_13_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_13_gram2_run0.bind (run row12587Orientation.signs 32 0x5094906340639053605396436043536250626052653263a1a67161a032406430613060ba64b963b943a8ba98b49893a7a6976597b0a640a664a542a5a26595a4a3945394a9849084a05440a38493a173a07350739843b043604365a25362b062506260524031324064b963b943a8ba98b498))).map Grid.toRows)
private def box12587_13_gram2_run32 : Option (Grid 12) := box12587_13_gram2_run32Rows.map Grid.ofRows
private theorem box12587_13_gram2_run32_eq : (box12587_13_gram2_run0.bind (run row12587Orientation.signs 32 0x5094906340639053605396436043536250626052653263a1a67161a032406430613060ba64b963b943a8ba98b49893a7a6976597b0a640a664a542a5a26595a4a3945394a9849084a05440a38493a173a07350739843b043604365a25362b062506260524031324064b963b943a8ba98b498)) = box12587_13_gram2_run32 := by decide +kernel

private def box12587_13_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_13_gram2_run32.bind (run row12587Orientation.signs 25 0x5094906340639053605396436043536250626052653263a1a67161a032406430613060ba64b963b943a8ba98b49893a7a697))).map Grid.toRows)
private def box12587_13_gram2_run64 : Option (Grid 12) := box12587_13_gram2_run64Rows.map Grid.ofRows
private theorem box12587_13_gram2_run64_eq : (box12587_13_gram2_run32.bind (run row12587Orientation.signs 25 0x5094906340639053605396436043536250626052653263a1a67161a032406430613060ba64b963b943a8ba98b49893a7a697)) = box12587_13_gram2_run64 := by decide +kernel

private theorem box12587_13_gram2_run : box12587_13_gram1_left.bind (run row12587Orientation.signs 89 0x5094906340639053605396436043536250626052653263a1a67161a032406430613060ba64b963b943a8ba98b49893a7a6976597b0a640a664a542a5a26595a4a3945394a9849084a05440a38493a173a07350739843b043604365a25362b062506260524031324064b963b943a8ba98b498b39893a7a6976597b2a642a5a26595a4a3945394a9846084849371835073984381437081403196ba86ba64b943a8ba9893a7a697659796a495a453a487a3a943) = box12587_13_gram2_run64 :=
  run_from_eq row12587Orientation.signs 32 57 0x5094906340639053605396436043536250626052653263a1a67161a032406430613060ba64b963b943a8ba98b49893a7a6976597b0a640a664a542a5a26595a4a3945394a9849084a05440a38493a173a07350739843b043604365a25362b062506260524031324064b963b943a8ba98b498b39893a7a6976597b2a642a5a26595a4a3945394a9846084849371835073984381437081403196ba86ba64b943a8ba9893a7a697659796a495a453a487a3a943 box12587_13_gram2_run0_eq (run_from_eq row12587Orientation.signs 32 25 0x5094906340639053605396436043536250626052653263a1a67161a032406430613060ba64b963b943a8ba98b49893a7a6976597b0a640a664a542a5a26595a4a3945394a9849084a05440a38493a173a07350739843b043604365a25362b062506260524031324064b963b943a8ba98b498 box12587_13_gram2_run32_eq (box12587_13_gram2_run64_eq))

def box12587_13_gram2 : Tree 12 := .close 89 0x5094906340639053605396436043536250626052653263a1a67161a032406430613060ba64b963b943a8ba98b49893a7a6976597b0a640a664a542a5a26595a4a3945394a9849084a05440a38493a173a07350739843b043604365a25362b062506260524031324064b963b943a8ba98b498b39893a7a6976597b2a642a5a26595a4a3945394a9846084849371835073984381437081403196ba86ba64b943a8ba9893a7a697659796a495a453a487a3a943
private theorem box12587_13_gram2_checked : box12587_13_gram2.checkToFrom row12587Orientation.signs (fun _ => false) box12587_13_gram1_left = true :=
  Tree.checkToFrom_close_eq box12587_13_gram2_run (by decide +kernel)

private def box12587_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_13_gram1_right.bind (run row12587Orientation.signs 32 0x60436352605264b963a7a697659795a4a95450739653954353627081324053a8659742a5a26595a460848593a983536263a893a763a78697659795a487a3a983))).map Grid.toRows)
private def box12587_13_gram3_run0 : Option (Grid 12) := box12587_13_gram3_run0Rows.map Grid.ofRows
private theorem box12587_13_gram3_run0_eq : (box12587_13_gram1_right.bind (run row12587Orientation.signs 32 0x60436352605264b963a7a697659795a4a95450739653954353627081324053a8659742a5a26595a460848593a983536263a893a763a78697659795a487a3a983)) = box12587_13_gram3_run0 := by decide +kernel

private theorem box12587_13_gram3_run : box12587_13_gram1_right.bind (run row12587Orientation.signs 32 0x60436352605264b963a7a697659795a4a95450739653954353627081324053a8659742a5a26595a460848593a983536263a893a763a78697659795a487a3a983) = box12587_13_gram3_run0 :=
  box12587_13_gram3_run0_eq

def box12587_13_gram3 : Tree 12 := .close 32 0x60436352605264b963a7a697659795a4a95450739653954353627081324053a8659742a5a26595a460848593a983536263a893a763a78697659795a487a3a983
private theorem box12587_13_gram3_checked : box12587_13_gram3.checkToFrom row12587Orientation.signs (fun _ => false) box12587_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box12587_13_gram3_run (by decide +kernel)

def box12587_13_gram1 : Tree 12 := .split 33 0xa3945394a9848493819365a2324064ba93a7a26595a4a394a984ba64849365a264b9b49893a7a394a9849184849393a7659795a4a394a984849396ba64baba98a943 3 10 (-159454156867389) box12587_13_gram2 box12587_13_gram3
private theorem box12587_13_gram1_checked : box12587_13_gram1.checkToFrom row12587Orientation.signs (fun _ => false) box12587_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box12587_13_gram1_run box12587_13_gram1_left_eq box12587_13_gram1_right_eq box12587_13_gram2_checked box12587_13_gram3_checked

private def box12587_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_13_gram0_right.bind (run row12587Orientation.signs 10 0x536253a963a863a76597a397968787a3a9833240))).map Grid.toRows)
private def box12587_13_gram4_run0 : Option (Grid 12) := box12587_13_gram4_run0Rows.map Grid.ofRows
private theorem box12587_13_gram4_run0_eq : (box12587_13_gram0_right.bind (run row12587Orientation.signs 10 0x536253a963a863a76597a397968787a3a9833240)) = box12587_13_gram4_run0 := by decide +kernel

private theorem box12587_13_gram4_run : box12587_13_gram0_right.bind (run row12587Orientation.signs 10 0x536253a963a863a76597a397968787a3a9833240) = box12587_13_gram4_run0 :=
  box12587_13_gram4_run0_eq

def box12587_13_gram4 : Tree 12 := .close 10 0x536253a963a863a76597a397968787a3a9833240
private theorem box12587_13_gram4_checked : box12587_13_gram4.checkToFrom row12587Orientation.signs (fun _ => false) box12587_13_gram0_right = true :=
  Tree.checkToFrom_close_eq box12587_13_gram4_run (by decide +kernel)

def box12587_13_gram0 : Tree 12 := .split 22 0xb384b49381434031439842a5a265b3849384b493b08398433210b39843985394b384b4939083984365a24381 3 10 (-123428460949305) box12587_13_gram1 box12587_13_gram4
private theorem box12587_13_gram0_checked : box12587_13_gram0.checkToFrom row12587Orientation.signs (fun _ => false) box12587_13_start = true :=
  Tree.checkToFrom_split_eq box12587_13_gram0_run box12587_13_gram0_left_eq box12587_13_gram0_right_eq box12587_13_gram1_checked box12587_13_gram4_checked

def box12587_13 : CoherenceTree 12 := .box box12587_13_gram0

theorem box12587_13_checked : box12587_13.withAngles row12587Pattern row12587Orientation.signs row12587Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12587Pattern) (s := row12587Orientation.signs) (cuts := row12587Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box12587_13_gram0)
    box12587_13_start_eq box12587_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
