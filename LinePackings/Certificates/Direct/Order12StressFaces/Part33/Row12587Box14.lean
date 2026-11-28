module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12587Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12587Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12587 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12587_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12587Pattern row12587Cuts (208959985835573, 209698857649439)))).map Grid.toRows)
private def box12587_14_start : Option (Grid 12) := box12587_14_startRows.map Grid.ofRows
private theorem box12587_14_start_eq : (some (angleStart row12587Pattern row12587Cuts (208959985835573, 209698857649439))) = box12587_14_start := by decide +kernel

private def box12587_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_14_start.bind (run row12587Orientation.signs 27 0x4031b498439885a4a394a984b384b493849381939843814363b94398b38493849184b4938493984332104398b3849384b49398439031))).map Grid.toRows)
private def box12587_14_gram0_run0 : Option (Grid 12) := box12587_14_gram0_run0Rows.map Grid.ofRows
private theorem box12587_14_gram0_run0_eq : (box12587_14_start.bind (run row12587Orientation.signs 27 0x4031b498439885a4a394a984b384b493849381939843814363b94398b38493849184b4938493984332104398b3849384b49398439031)) = box12587_14_gram0_run0 := by decide +kernel

private theorem box12587_14_gram0_run : box12587_14_start.bind (run row12587Orientation.signs 27 0x4031b498439885a4a394a984b384b493849381939843814363b94398b38493849184b4938493984332104398b3849384b49398439031) = box12587_14_gram0_run0 :=
  box12587_14_gram0_run0_eq

private def box12587_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_14_gram0_run0 0 0 3 10 (-121863092675507) false).map Grid.toRows)
private def box12587_14_gram0_left : Option (Grid 12) := box12587_14_gram0_leftRows.map Grid.ofRows
private theorem box12587_14_gram0_left_eq : splitChild? row12587Orientation.signs box12587_14_gram0_run0 0 0 3 10 (-121863092675507) false = box12587_14_gram0_left := by decide +kernel

private def box12587_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_14_gram0_run0 0 0 3 10 (-121863092675507) true).map Grid.toRows)
private def box12587_14_gram0_right : Option (Grid 12) := box12587_14_gram0_rightRows.map Grid.ofRows
private theorem box12587_14_gram0_right_eq : splitChild? row12587Orientation.signs box12587_14_gram0_run0 0 0 3 10 (-121863092675507) true = box12587_14_gram0_right := by decide +kernel

private def box12587_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_14_gram0_left.bind (run row12587Orientation.signs 23 0x324042a5a2656084864365a264baa265ba64859365a25362324064b9659742a5a265539496ba64ba95a4a94365a2))).map Grid.toRows)
private def box12587_14_gram1_run0 : Option (Grid 12) := box12587_14_gram1_run0Rows.map Grid.ofRows
private theorem box12587_14_gram1_run0_eq : (box12587_14_gram0_left.bind (run row12587Orientation.signs 23 0x324042a5a2656084864365a264baa265ba64859365a25362324064b9659742a5a265539496ba64ba95a4a94365a2)) = box12587_14_gram1_run0 := by decide +kernel

private theorem box12587_14_gram1_run : box12587_14_gram0_left.bind (run row12587Orientation.signs 23 0x324042a5a2656084864365a264baa265ba64859365a25362324064b9659742a5a265539496ba64ba95a4a94365a2) = box12587_14_gram1_run0 :=
  box12587_14_gram1_run0_eq

private def box12587_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_14_gram1_run0 0 0 3 10 (-155112570724224) false).map Grid.toRows)
private def box12587_14_gram1_left : Option (Grid 12) := box12587_14_gram1_leftRows.map Grid.ofRows
private theorem box12587_14_gram1_left_eq : splitChild? row12587Orientation.signs box12587_14_gram1_run0 0 0 3 10 (-155112570724224) false = box12587_14_gram1_left := by decide +kernel

private def box12587_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_14_gram1_run0 0 0 3 10 (-155112570724224) true).map Grid.toRows)
private def box12587_14_gram1_right : Option (Grid 12) := box12587_14_gram1_rightRows.map Grid.ofRows
private theorem box12587_14_gram1_right_eq : splitChild? row12587Orientation.signs box12587_14_gram1_run0 0 0 3 10 (-155112570724224) true = box12587_14_gram1_right := by decide +kernel

private def box12587_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_14_gram1_left.bind (run row12587Orientation.signs 32 0x635063405340652053a863a7a69765976097907640a5709595a485a4a39485938493a983a0735073905360435362506260527081324063b993a763a7a697659742a5a26595a4a3945394a984908484935073874360435362708196ba64b963b993a763a7a6976597749596a495a487a3a943))).map Grid.toRows)
private def box12587_14_gram2_run0 : Option (Grid 12) := box12587_14_gram2_run0Rows.map Grid.ofRows
private theorem box12587_14_gram2_run0_eq : (box12587_14_gram1_left.bind (run row12587Orientation.signs 32 0x635063405340652053a863a7a69765976097907640a5709595a485a4a39485938493a983a0735073905360435362506260527081324063b993a763a7a697659742a5a26595a4a3945394a984908484935073874360435362708196ba64b963b993a763a7a6976597749596a495a487a3a943)) = box12587_14_gram2_run0 := by decide +kernel

private def box12587_14_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_14_gram2_run0.bind (run row12587Orientation.signs 25 0x635063405340652053a863a7a69765976097907640a5709595a485a4a39485938493a983a073507390536043536250626052))).map Grid.toRows)
private def box12587_14_gram2_run32 : Option (Grid 12) := box12587_14_gram2_run32Rows.map Grid.ofRows
private theorem box12587_14_gram2_run32_eq : (box12587_14_gram2_run0.bind (run row12587Orientation.signs 25 0x635063405340652053a863a7a69765976097907640a5709595a485a4a39485938493a983a073507390536043536250626052)) = box12587_14_gram2_run32 := by decide +kernel

private theorem box12587_14_gram2_run : box12587_14_gram1_left.bind (run row12587Orientation.signs 57 0x635063405340652053a863a7a69765976097907640a5709595a485a4a39485938493a983a0735073905360435362506260527081324063b993a763a7a697659742a5a26595a4a3945394a984908484935073874360435362708196ba64b963b993a763a7a6976597749596a495a487a3a943) = box12587_14_gram2_run32 :=
  run_from_eq row12587Orientation.signs 32 25 0x635063405340652053a863a7a69765976097907640a5709595a485a4a39485938493a983a0735073905360435362506260527081324063b993a763a7a697659742a5a26595a4a3945394a984908484935073874360435362708196ba64b963b993a763a7a6976597749596a495a487a3a943 box12587_14_gram2_run0_eq (box12587_14_gram2_run32_eq)

def box12587_14_gram2 : Tree 12 := .close 57 0x635063405340652053a863a7a69765976097907640a5709595a485a4a39485938493a983a0735073905360435362506260527081324063b993a763a7a697659742a5a26595a4a3945394a984908484935073874360435362708196ba64b963b993a763a7a6976597749596a495a487a3a943
private theorem box12587_14_gram2_checked : box12587_14_gram2.checkToFrom row12587Orientation.signs (fun _ => false) box12587_14_gram1_left = true :=
  Tree.checkToFrom_close_eq box12587_14_gram2_run (by decide +kernel)

private def box12587_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_14_gram1_right.bind (run row12587Orientation.signs 24 0x536263526532324053a863a7a697659742a5a26596a495a4a95495438543536263a853a863a76597968795a487a3a983))).map Grid.toRows)
private def box12587_14_gram3_run0 : Option (Grid 12) := box12587_14_gram3_run0Rows.map Grid.ofRows
private theorem box12587_14_gram3_run0_eq : (box12587_14_gram1_right.bind (run row12587Orientation.signs 24 0x536263526532324053a863a7a697659742a5a26596a495a4a95495438543536263a853a863a76597968795a487a3a983)) = box12587_14_gram3_run0 := by decide +kernel

private theorem box12587_14_gram3_run : box12587_14_gram1_right.bind (run row12587Orientation.signs 24 0x536263526532324053a863a7a697659742a5a26596a495a4a95495438543536263a853a863a76597968795a487a3a983) = box12587_14_gram3_run0 :=
  box12587_14_gram3_run0_eq

def box12587_14_gram3 : Tree 12 := .close 24 0x536263526532324053a863a7a697659742a5a26596a495a4a95495438543536263a853a863a76597968795a487a3a983
private theorem box12587_14_gram3_checked : box12587_14_gram3.checkToFrom row12587Orientation.signs (fun _ => false) box12587_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box12587_14_gram3_run (by decide +kernel)

def box12587_14_gram1 : Tree 12 := .split 23 0x324042a5a2656084864365a264baa265ba64859365a25362324064b9659742a5a265539496ba64ba95a4a94365a2 3 10 (-155112570724224) box12587_14_gram2 box12587_14_gram3
private theorem box12587_14_gram1_checked : box12587_14_gram1.checkToFrom row12587Orientation.signs (fun _ => false) box12587_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box12587_14_gram1_run box12587_14_gram1_left_eq box12587_14_gram1_right_eq box12587_14_gram2_checked box12587_14_gram3_checked

private def box12587_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_14_gram0_right.bind (run row12587Orientation.signs 15 0x5362324053a963a853a863a76597a397968742a5a26595a487a3a983a973))).map Grid.toRows)
private def box12587_14_gram4_run0 : Option (Grid 12) := box12587_14_gram4_run0Rows.map Grid.ofRows
private theorem box12587_14_gram4_run0_eq : (box12587_14_gram0_right.bind (run row12587Orientation.signs 15 0x5362324053a963a853a863a76597a397968742a5a26595a487a3a983a973)) = box12587_14_gram4_run0 := by decide +kernel

private theorem box12587_14_gram4_run : box12587_14_gram0_right.bind (run row12587Orientation.signs 15 0x5362324053a963a853a863a76597a397968742a5a26595a487a3a983a973) = box12587_14_gram4_run0 :=
  box12587_14_gram4_run0_eq

def box12587_14_gram4 : Tree 12 := .close 15 0x5362324053a963a853a863a76597a397968742a5a26595a487a3a983a973
private theorem box12587_14_gram4_checked : box12587_14_gram4.checkToFrom row12587Orientation.signs (fun _ => false) box12587_14_gram0_right = true :=
  Tree.checkToFrom_close_eq box12587_14_gram4_run (by decide +kernel)

def box12587_14_gram0 : Tree 12 := .split 27 0x4031b498439885a4a394a984b384b493849381939843814363b94398b38493849184b4938493984332104398b3849384b49398439031 3 10 (-121863092675507) box12587_14_gram1 box12587_14_gram4
private theorem box12587_14_gram0_checked : box12587_14_gram0.checkToFrom row12587Orientation.signs (fun _ => false) box12587_14_start = true :=
  Tree.checkToFrom_split_eq box12587_14_gram0_run box12587_14_gram0_left_eq box12587_14_gram0_right_eq box12587_14_gram1_checked box12587_14_gram4_checked

def box12587_14 : CoherenceTree 12 := .box box12587_14_gram0

theorem box12587_14_checked : box12587_14.withAngles row12587Pattern row12587Orientation.signs row12587Cuts
    (fun _ _ => false) (208959985835573, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12587Pattern) (s := row12587Orientation.signs) (cuts := row12587Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209698857649439)) (t := box12587_14_gram0)
    box12587_14_start_eq box12587_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
