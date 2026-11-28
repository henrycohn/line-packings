module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box07.Bounds

/-! # Gram checks for row 27758 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27758_7_gram58_run : box27758_7_gram22_right.bind (run row27758Orientation.signs 0 0x0) = box27758_7_gram22_right :=
  run_from_zero row27758Orientation.signs 0 box27758_7_gram22_right

private def box27758_7_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram22_right 0 0 4 6 (-70838004121503) false).map Grid.toRows)
private def box27758_7_gram58_left : Option (Grid 12) := box27758_7_gram58_leftRows.map Grid.ofRows
private theorem box27758_7_gram58_left_eq : splitChild? row27758Orientation.signs box27758_7_gram22_right 0 0 4 6 (-70838004121503) false = box27758_7_gram58_left := by decide +kernel

private def box27758_7_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram22_right 0 0 4 6 (-70838004121503) true).map Grid.toRows)
private def box27758_7_gram58_right : Option (Grid 12) := box27758_7_gram58_rightRows.map Grid.ofRows
private theorem box27758_7_gram58_right_eq : splitChild? row27758Orientation.signs box27758_7_gram22_right 0 0 4 6 (-70838004121503) true = box27758_7_gram58_right := by decide +kernel

private theorem box27758_7_gram59_run : box27758_7_gram58_left.bind (run row27758Orientation.signs 0 0x0) = box27758_7_gram58_left :=
  run_from_zero row27758Orientation.signs 0 box27758_7_gram58_left

private def box27758_7_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram58_left 0 0 1 9 (167736528519519) false).map Grid.toRows)
private def box27758_7_gram59_left : Option (Grid 12) := box27758_7_gram59_leftRows.map Grid.ofRows
private theorem box27758_7_gram59_left_eq : splitChild? row27758Orientation.signs box27758_7_gram58_left 0 0 1 9 (167736528519519) false = box27758_7_gram59_left := by decide +kernel

private def box27758_7_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram58_left 0 0 1 9 (167736528519519) true).map Grid.toRows)
private def box27758_7_gram59_right : Option (Grid 12) := box27758_7_gram59_rightRows.map Grid.ofRows
private theorem box27758_7_gram59_right_eq : splitChild? row27758Orientation.signs box27758_7_gram58_left 0 0 1 9 (167736528519519) true = box27758_7_gram59_right := by decide +kernel

private def box27758_7_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram59_left.bind (run row27758Orientation.signs 3 0x738143818193))).map Grid.toRows)
private def box27758_7_gram60_run0 : Option (Grid 12) := box27758_7_gram60_run0Rows.map Grid.ofRows
private theorem box27758_7_gram60_run0_eq : (box27758_7_gram59_left.bind (run row27758Orientation.signs 3 0x738143818193)) = box27758_7_gram60_run0 := by decide +kernel

private theorem box27758_7_gram60_run : box27758_7_gram59_left.bind (run row27758Orientation.signs 3 0x738143818193) = box27758_7_gram60_run0 :=
  box27758_7_gram60_run0_eq

private def box27758_7_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram60_run0 0 0 4 6 (-93488898500249) false).map Grid.toRows)
private def box27758_7_gram60_left : Option (Grid 12) := box27758_7_gram60_leftRows.map Grid.ofRows
private theorem box27758_7_gram60_left_eq : splitChild? row27758Orientation.signs box27758_7_gram60_run0 0 0 4 6 (-93488898500249) false = box27758_7_gram60_left := by decide +kernel

private def box27758_7_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram60_run0 0 0 4 6 (-93488898500249) true).map Grid.toRows)
private def box27758_7_gram60_right : Option (Grid 12) := box27758_7_gram60_rightRows.map Grid.ofRows
private theorem box27758_7_gram60_right_eq : splitChild? row27758Orientation.signs box27758_7_gram60_run0 0 0 4 6 (-93488898500249) true = box27758_7_gram60_right := by decide +kernel

private theorem box27758_7_gram61_run : box27758_7_gram60_left.bind (run row27758Orientation.signs 0 0x0) = box27758_7_gram60_left :=
  run_from_zero row27758Orientation.signs 0 box27758_7_gram60_left

private def box27758_7_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram60_left 0 0 1 9 (148233107582290) false).map Grid.toRows)
private def box27758_7_gram61_left : Option (Grid 12) := box27758_7_gram61_leftRows.map Grid.ofRows
private theorem box27758_7_gram61_left_eq : splitChild? row27758Orientation.signs box27758_7_gram60_left 0 0 1 9 (148233107582290) false = box27758_7_gram61_left := by decide +kernel

private def box27758_7_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram60_left 0 0 1 9 (148233107582290) true).map Grid.toRows)
private def box27758_7_gram61_right : Option (Grid 12) := box27758_7_gram61_rightRows.map Grid.ofRows
private theorem box27758_7_gram61_right_eq : splitChild? row27758Orientation.signs box27758_7_gram60_left 0 0 1 9 (148233107582290) true = box27758_7_gram61_right := by decide +kernel

private def box27758_7_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram61_left.bind (run row27758Orientation.signs 18 0x705475949764762070627081403160948043438187418031403181934391509195419031))).map Grid.toRows)
private def box27758_7_gram62_run0 : Option (Grid 12) := box27758_7_gram62_run0Rows.map Grid.ofRows
private theorem box27758_7_gram62_run0_eq : (box27758_7_gram61_left.bind (run row27758Orientation.signs 18 0x705475949764762070627081403160948043438187418031403181934391509195419031)) = box27758_7_gram62_run0 := by decide +kernel

private theorem box27758_7_gram62_run : box27758_7_gram61_left.bind (run row27758Orientation.signs 18 0x705475949764762070627081403160948043438187418031403181934391509195419031) = box27758_7_gram62_run0 :=
  box27758_7_gram62_run0_eq

private def box27758_7_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram62_run0 0 0 4 6 (-104814345689622) false).map Grid.toRows)
private def box27758_7_gram62_left : Option (Grid 12) := box27758_7_gram62_leftRows.map Grid.ofRows
private theorem box27758_7_gram62_left_eq : splitChild? row27758Orientation.signs box27758_7_gram62_run0 0 0 4 6 (-104814345689622) false = box27758_7_gram62_left := by decide +kernel

private def box27758_7_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram62_run0 0 0 4 6 (-104814345689622) true).map Grid.toRows)
private def box27758_7_gram62_right : Option (Grid 12) := box27758_7_gram62_rightRows.map Grid.ofRows
private theorem box27758_7_gram62_right_eq : splitChild? row27758Orientation.signs box27758_7_gram62_run0 0 0 4 6 (-104814345689622) true = box27758_7_gram62_right := by decide +kernel

private def box27758_7_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram62_left.bind (run row27758Orientation.signs 28 0xa062a28182718261a061874182702170a1657194657461749764715460727062708180712160754076208710607270627641719461946094))).map Grid.toRows)
private def box27758_7_gram63_run0 : Option (Grid 12) := box27758_7_gram63_run0Rows.map Grid.ofRows
private theorem box27758_7_gram63_run0_eq : (box27758_7_gram62_left.bind (run row27758Orientation.signs 28 0xa062a28182718261a061874182702170a1657194657461749764715460727062708180712160754076208710607270627641719461946094)) = box27758_7_gram63_run0 := by decide +kernel

private theorem box27758_7_gram63_run : box27758_7_gram62_left.bind (run row27758Orientation.signs 28 0xa062a28182718261a061874182702170a1657194657461749764715460727062708180712160754076208710607270627641719461946094) = box27758_7_gram63_run0 :=
  box27758_7_gram63_run0_eq

def box27758_7_gram63 : Tree 12 := .close 28 0xa062a28182718261a061874182702170a1657194657461749764715460727062708180712160754076208710607270627641719461946094
private theorem box27758_7_gram63_checked : box27758_7_gram63.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram62_left = true :=
  Tree.checkToFrom_close_eq box27758_7_gram63_run (by decide +kernel)

private def box27758_7_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram62_right.bind (run row27758Orientation.signs 7 0x82b7657497647621216061946094))).map Grid.toRows)
private def box27758_7_gram64_run0 : Option (Grid 12) := box27758_7_gram64_run0Rows.map Grid.ofRows
private theorem box27758_7_gram64_run0_eq : (box27758_7_gram62_right.bind (run row27758Orientation.signs 7 0x82b7657497647621216061946094)) = box27758_7_gram64_run0 := by decide +kernel

private theorem box27758_7_gram64_run : box27758_7_gram62_right.bind (run row27758Orientation.signs 7 0x82b7657497647621216061946094) = box27758_7_gram64_run0 :=
  box27758_7_gram64_run0_eq

private def box27758_7_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram64_run0 0 0 1 9 (138481397113676) false).map Grid.toRows)
private def box27758_7_gram64_left : Option (Grid 12) := box27758_7_gram64_leftRows.map Grid.ofRows
private theorem box27758_7_gram64_left_eq : splitChild? row27758Orientation.signs box27758_7_gram64_run0 0 0 1 9 (138481397113676) false = box27758_7_gram64_left := by decide +kernel

private def box27758_7_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram64_run0 0 0 1 9 (138481397113676) true).map Grid.toRows)
private def box27758_7_gram64_right : Option (Grid 12) := box27758_7_gram64_rightRows.map Grid.ofRows
private theorem box27758_7_gram64_right_eq : splitChild? row27758Orientation.signs box27758_7_gram64_run0 0 0 1 9 (138481397113676) true = box27758_7_gram64_right := by decide +kernel

private def box27758_7_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram64_left.bind (run row27758Orientation.signs 28 0xa2818271a261826187412160a165719460946574976460727641403176212160659471946194609470548193864375914391509195419031))).map Grid.toRows)
private def box27758_7_gram65_run0 : Option (Grid 12) := box27758_7_gram65_run0Rows.map Grid.ofRows
private theorem box27758_7_gram65_run0_eq : (box27758_7_gram64_left.bind (run row27758Orientation.signs 28 0xa2818271a261826187412160a165719460946574976460727641403176212160659471946194609470548193864375914391509195419031)) = box27758_7_gram65_run0 := by decide +kernel

private theorem box27758_7_gram65_run : box27758_7_gram64_left.bind (run row27758Orientation.signs 28 0xa2818271a261826187412160a165719460946574976460727641403176212160659471946194609470548193864375914391509195419031) = box27758_7_gram65_run0 :=
  box27758_7_gram65_run0_eq

def box27758_7_gram65 : Tree 12 := .close 28 0xa2818271a261826187412160a165719460946574976460727641403176212160659471946194609470548193864375914391509195419031
private theorem box27758_7_gram65_checked : box27758_7_gram65.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram64_left = true :=
  Tree.checkToFrom_close_eq box27758_7_gram65_run (by decide +kernel)

private def box27758_7_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram64_right.bind (run row27758Orientation.signs 23 0xa2818271a2612180a1656574a1828271a261826187418641803176212160a1657594659461946094819395419031))).map Grid.toRows)
private def box27758_7_gram66_run0 : Option (Grid 12) := box27758_7_gram66_run0Rows.map Grid.ofRows
private theorem box27758_7_gram66_run0_eq : (box27758_7_gram64_right.bind (run row27758Orientation.signs 23 0xa2818271a2612180a1656574a1828271a261826187418641803176212160a1657594659461946094819395419031)) = box27758_7_gram66_run0 := by decide +kernel

private theorem box27758_7_gram66_run : box27758_7_gram64_right.bind (run row27758Orientation.signs 23 0xa2818271a2612180a1656574a1828271a261826187418641803176212160a1657594659461946094819395419031) = box27758_7_gram66_run0 :=
  box27758_7_gram66_run0_eq

def box27758_7_gram66 : Tree 12 := .close 23 0xa2818271a2612180a1656574a1828271a261826187418641803176212160a1657594659461946094819395419031
private theorem box27758_7_gram66_checked : box27758_7_gram66.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram64_right = true :=
  Tree.checkToFrom_close_eq box27758_7_gram66_run (by decide +kernel)

def box27758_7_gram64 : Tree 12 := .split 7 0x82b7657497647621216061946094 1 9 (138481397113676) box27758_7_gram65 box27758_7_gram66
private theorem box27758_7_gram64_checked : box27758_7_gram64.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram62_right = true :=
  Tree.checkToFrom_split_eq box27758_7_gram64_run box27758_7_gram64_left_eq box27758_7_gram64_right_eq box27758_7_gram65_checked box27758_7_gram66_checked

def box27758_7_gram62 : Tree 12 := .split 18 0x705475949764762070627081403160948043438187418031403181934391509195419031 4 6 (-104814345689622) box27758_7_gram63 box27758_7_gram64
private theorem box27758_7_gram62_checked : box27758_7_gram62.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram61_left = true :=
  Tree.checkToFrom_split_eq box27758_7_gram62_run box27758_7_gram62_left_eq box27758_7_gram62_right_eq box27758_7_gram63_checked box27758_7_gram64_checked

private def box27758_7_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram61_right.bind (run row27758Orientation.signs 32 0x85b2b58282b1b281b2718261526121805274b154b593b193b27342818261b980b480b3988296b0955084657473649264b154b593b0839253b98086403210b3987594b98452749764b0838541504176218490b48042602160b3986094b98442814081526153418490b48021608230762060947584b0836543b072708140818741854180316194849381934391809195419031))).map Grid.toRows)
private def box27758_7_gram67_run0 : Option (Grid 12) := box27758_7_gram67_run0Rows.map Grid.ofRows
private theorem box27758_7_gram67_run0_eq : (box27758_7_gram61_right.bind (run row27758Orientation.signs 32 0x85b2b58282b1b281b2718261526121805274b154b593b193b27342818261b980b480b3988296b0955084657473649264b154b593b0839253b98086403210b3987594b98452749764b0838541504176218490b48042602160b3986094b98442814081526153418490b48021608230762060947584b0836543b072708140818741854180316194849381934391809195419031)) = box27758_7_gram67_run0 := by decide +kernel

private def box27758_7_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram67_run0.bind (run row27758Orientation.signs 32 0x85b2b58282b1b281b2718261526121805274b154b593b193b27342818261b980b480b3988296b0955084657473649264b154b593b0839253b98086403210b3987594b98452749764b0838541504176218490))).map Grid.toRows)
private def box27758_7_gram67_run32 : Option (Grid 12) := box27758_7_gram67_run32Rows.map Grid.ofRows
private theorem box27758_7_gram67_run32_eq : (box27758_7_gram67_run0.bind (run row27758Orientation.signs 32 0x85b2b58282b1b281b2718261526121805274b154b593b193b27342818261b980b480b3988296b0955084657473649264b154b593b0839253b98086403210b3987594b98452749764b0838541504176218490)) = box27758_7_gram67_run32 := by decide +kernel

private def box27758_7_gram67_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram67_run32.bind (run row27758Orientation.signs 9 0x85b2b58282b1b281b2718261526121805274))).map Grid.toRows)
private def box27758_7_gram67_run64 : Option (Grid 12) := box27758_7_gram67_run64Rows.map Grid.ofRows
private theorem box27758_7_gram67_run64_eq : (box27758_7_gram67_run32.bind (run row27758Orientation.signs 9 0x85b2b58282b1b281b2718261526121805274)) = box27758_7_gram67_run64 := by decide +kernel

private theorem box27758_7_gram67_run : box27758_7_gram61_right.bind (run row27758Orientation.signs 73 0x85b2b58282b1b281b2718261526121805274b154b593b193b27342818261b980b480b3988296b0955084657473649264b154b593b0839253b98086403210b3987594b98452749764b0838541504176218490b48042602160b3986094b98442814081526153418490b48021608230762060947584b0836543b072708140818741854180316194849381934391809195419031) = box27758_7_gram67_run64 :=
  run_from_eq row27758Orientation.signs 32 41 0x85b2b58282b1b281b2718261526121805274b154b593b193b27342818261b980b480b3988296b0955084657473649264b154b593b0839253b98086403210b3987594b98452749764b0838541504176218490b48042602160b3986094b98442814081526153418490b48021608230762060947584b0836543b072708140818741854180316194849381934391809195419031 box27758_7_gram67_run0_eq (run_from_eq row27758Orientation.signs 32 9 0x85b2b58282b1b281b2718261526121805274b154b593b193b27342818261b980b480b3988296b0955084657473649264b154b593b0839253b98086403210b3987594b98452749764b0838541504176218490 box27758_7_gram67_run32_eq (box27758_7_gram67_run64_eq))

def box27758_7_gram67 : Tree 12 := .close 73 0x85b2b58282b1b281b2718261526121805274b154b593b193b27342818261b980b480b3988296b0955084657473649264b154b593b0839253b98086403210b3987594b98452749764b0838541504176218490b48042602160b3986094b98442814081526153418490b48021608230762060947584b0836543b072708140818741854180316194849381934391809195419031
private theorem box27758_7_gram67_checked : box27758_7_gram67.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram61_right = true :=
  Tree.checkToFrom_close_eq box27758_7_gram67_run (by decide +kernel)

def box27758_7_gram61 : Tree 12 := .split 0 0x0 1 9 (148233107582290) box27758_7_gram62 box27758_7_gram67
private theorem box27758_7_gram61_checked : box27758_7_gram61.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram60_left = true :=
  Tree.checkToFrom_split_eq box27758_7_gram61_run box27758_7_gram61_left_eq box27758_7_gram61_right_eq box27758_7_gram62_checked box27758_7_gram67_checked

private theorem box27758_7_gram68_run : box27758_7_gram60_right.bind (run row27758Orientation.signs 0 0x0) = box27758_7_gram60_right :=
  run_from_zero row27758Orientation.signs 0 box27758_7_gram60_right

private def box27758_7_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram60_right 0 0 1 9 (148233107582290) false).map Grid.toRows)
private def box27758_7_gram68_left : Option (Grid 12) := box27758_7_gram68_leftRows.map Grid.ofRows
private theorem box27758_7_gram68_left_eq : splitChild? row27758Orientation.signs box27758_7_gram60_right 0 0 1 9 (148233107582290) false = box27758_7_gram68_left := by decide +kernel

private def box27758_7_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram60_right 0 0 1 9 (148233107582290) true).map Grid.toRows)
private def box27758_7_gram68_right : Option (Grid 12) := box27758_7_gram68_rightRows.map Grid.ofRows
private theorem box27758_7_gram68_right_eq : splitChild? row27758Orientation.signs box27758_7_gram60_right 0 0 1 9 (148233107582290) true = box27758_7_gram68_right := by decide +kernel

private def box27758_7_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram68_left.bind (run row27758Orientation.signs 11 0x70815341403182308043438187418031819343919031))).map Grid.toRows)
private def box27758_7_gram69_run0 : Option (Grid 12) := box27758_7_gram69_run0Rows.map Grid.ofRows
private theorem box27758_7_gram69_run0_eq : (box27758_7_gram68_left.bind (run row27758Orientation.signs 11 0x70815341403182308043438187418031819343919031)) = box27758_7_gram69_run0 := by decide +kernel

private theorem box27758_7_gram69_run : box27758_7_gram68_left.bind (run row27758Orientation.signs 11 0x70815341403182308043438187418031819343919031) = box27758_7_gram69_run0 :=
  box27758_7_gram69_run0_eq

private def box27758_7_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram69_run0 0 0 4 6 (-82163451310876) false).map Grid.toRows)
private def box27758_7_gram69_left : Option (Grid 12) := box27758_7_gram69_leftRows.map Grid.ofRows
private theorem box27758_7_gram69_left_eq : splitChild? row27758Orientation.signs box27758_7_gram69_run0 0 0 4 6 (-82163451310876) false = box27758_7_gram69_left := by decide +kernel

private def box27758_7_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram69_run0 0 0 4 6 (-82163451310876) true).map Grid.toRows)
private def box27758_7_gram69_right : Option (Grid 12) := box27758_7_gram69_rightRows.map Grid.ofRows
private theorem box27758_7_gram69_right_eq : splitChild? row27758Orientation.signs box27758_7_gram69_run0 0 0 4 6 (-82163451310876) true = box27758_7_gram69_right := by decide +kernel

private def box27758_7_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram69_left.bind (run row27758Orientation.signs 8 0x97648261864121607620619470946094))).map Grid.toRows)
private def box27758_7_gram70_run0 : Option (Grid 12) := box27758_7_gram70_run0Rows.map Grid.ofRows
private theorem box27758_7_gram70_run0_eq : (box27758_7_gram69_left.bind (run row27758Orientation.signs 8 0x97648261864121607620619470946094)) = box27758_7_gram70_run0 := by decide +kernel

private theorem box27758_7_gram70_run : box27758_7_gram69_left.bind (run row27758Orientation.signs 8 0x97648261864121607620619470946094) = box27758_7_gram70_run0 :=
  box27758_7_gram70_run0_eq

private def box27758_7_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram70_run0 0 0 1 9 (138481397113676) false).map Grid.toRows)
private def box27758_7_gram70_left : Option (Grid 12) := box27758_7_gram70_leftRows.map Grid.ofRows
private theorem box27758_7_gram70_left_eq : splitChild? row27758Orientation.signs box27758_7_gram70_run0 0 0 1 9 (138481397113676) false = box27758_7_gram70_left := by decide +kernel

private def box27758_7_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram70_run0 0 0 1 9 (138481397113676) true).map Grid.toRows)
private def box27758_7_gram70_right : Option (Grid 12) := box27758_7_gram70_rightRows.map Grid.ofRows
private theorem box27758_7_gram70_right_eq : splitChild? row27758Orientation.signs box27758_7_gram70_run0 0 0 1 9 (138481397113676) true = box27758_7_gram70_right := by decide +kernel

private def box27758_7_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram70_left.bind (run row27758Orientation.signs 24 0x41a5a162a2818271826187412180a1657194657497647591809182618031762121606594719461946094819395419031))).map Grid.toRows)
private def box27758_7_gram71_run0 : Option (Grid 12) := box27758_7_gram71_run0Rows.map Grid.ofRows
private theorem box27758_7_gram71_run0_eq : (box27758_7_gram70_left.bind (run row27758Orientation.signs 24 0x41a5a162a2818271826187412180a1657194657497647591809182618031762121606594719461946094819395419031)) = box27758_7_gram71_run0 := by decide +kernel

private theorem box27758_7_gram71_run : box27758_7_gram70_left.bind (run row27758Orientation.signs 24 0x41a5a162a2818271826187412180a1657194657497647591809182618031762121606594719461946094819395419031) = box27758_7_gram71_run0 :=
  box27758_7_gram71_run0_eq

def box27758_7_gram71 : Tree 12 := .close 24 0x41a5a162a2818271826187412180a1657194657497647591809182618031762121606594719461946094819395419031
private theorem box27758_7_gram71_checked : box27758_7_gram71.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram70_left = true :=
  Tree.checkToFrom_close_eq box27758_7_gram71_run (by decide +kernel)

private def box27758_7_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram70_right.bind (run row27758Orientation.signs 16 0x41a5a18282a1a2818271a26182612180a1656594619481936543804343919541))).map Grid.toRows)
private def box27758_7_gram72_run0 : Option (Grid 12) := box27758_7_gram72_run0Rows.map Grid.ofRows
private theorem box27758_7_gram72_run0_eq : (box27758_7_gram70_right.bind (run row27758Orientation.signs 16 0x41a5a18282a1a2818271a26182612180a1656594619481936543804343919541)) = box27758_7_gram72_run0 := by decide +kernel

private theorem box27758_7_gram72_run : box27758_7_gram70_right.bind (run row27758Orientation.signs 16 0x41a5a18282a1a2818271a26182612180a1656594619481936543804343919541) = box27758_7_gram72_run0 :=
  box27758_7_gram72_run0_eq

def box27758_7_gram72 : Tree 12 := .close 16 0x41a5a18282a1a2818271a26182612180a1656594619481936543804343919541
private theorem box27758_7_gram72_checked : box27758_7_gram72.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram70_right = true :=
  Tree.checkToFrom_close_eq box27758_7_gram72_run (by decide +kernel)

def box27758_7_gram70 : Tree 12 := .split 8 0x97648261864121607620619470946094 1 9 (138481397113676) box27758_7_gram71 box27758_7_gram72
private theorem box27758_7_gram70_checked : box27758_7_gram70.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram69_left = true :=
  Tree.checkToFrom_split_eq box27758_7_gram70_run box27758_7_gram70_left_eq box27758_7_gram70_right_eq box27758_7_gram71_checked box27758_7_gram72_checked

private def box27758_7_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram69_right.bind (run row27758Orientation.signs 6 0x826186412160639461946094))).map Grid.toRows)
private def box27758_7_gram73_run0 : Option (Grid 12) := box27758_7_gram73_run0Rows.map Grid.ofRows
private theorem box27758_7_gram73_run0_eq : (box27758_7_gram69_right.bind (run row27758Orientation.signs 6 0x826186412160639461946094)) = box27758_7_gram73_run0 := by decide +kernel

private theorem box27758_7_gram73_run : box27758_7_gram69_right.bind (run row27758Orientation.signs 6 0x826186412160639461946094) = box27758_7_gram73_run0 :=
  box27758_7_gram73_run0_eq

private def box27758_7_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram73_run0 0 0 1 9 (138481397113676) false).map Grid.toRows)
private def box27758_7_gram73_left : Option (Grid 12) := box27758_7_gram73_leftRows.map Grid.ofRows
private theorem box27758_7_gram73_left_eq : splitChild? row27758Orientation.signs box27758_7_gram73_run0 0 0 1 9 (138481397113676) false = box27758_7_gram73_left := by decide +kernel

private def box27758_7_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram73_run0 0 0 1 9 (138481397113676) true).map Grid.toRows)
private def box27758_7_gram73_right : Option (Grid 12) := box27758_7_gram73_rightRows.map Grid.ofRows
private theorem box27758_7_gram73_right_eq : splitChild? row27758Orientation.signs box27758_7_gram73_run0 0 0 1 9 (138481397113676) true = box27758_7_gram73_right := by decide +kernel

private def box27758_7_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram73_left.bind (run row27758Orientation.signs 32 0xa06460a2a062a2818271a2618261a0612180a450a165609465936543a182a06280918271a2618261a06187415341803140312160a1656594639461946094819365434391509195419031))).map Grid.toRows)
private def box27758_7_gram74_run0 : Option (Grid 12) := box27758_7_gram74_run0Rows.map Grid.ofRows
private theorem box27758_7_gram74_run0_eq : (box27758_7_gram73_left.bind (run row27758Orientation.signs 32 0xa06460a2a062a2818271a2618261a0612180a450a165609465936543a182a06280918271a2618261a06187415341803140312160a1656594639461946094819365434391509195419031)) = box27758_7_gram74_run0 := by decide +kernel

private def box27758_7_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram74_run0.bind (run row27758Orientation.signs 5 0xa06460a2a062a2818271))).map Grid.toRows)
private def box27758_7_gram74_run32 : Option (Grid 12) := box27758_7_gram74_run32Rows.map Grid.ofRows
private theorem box27758_7_gram74_run32_eq : (box27758_7_gram74_run0.bind (run row27758Orientation.signs 5 0xa06460a2a062a2818271)) = box27758_7_gram74_run32 := by decide +kernel

private theorem box27758_7_gram74_run : box27758_7_gram73_left.bind (run row27758Orientation.signs 37 0xa06460a2a062a2818271a2618261a0612180a450a165609465936543a182a06280918271a2618261a06187415341803140312160a1656594639461946094819365434391509195419031) = box27758_7_gram74_run32 :=
  run_from_eq row27758Orientation.signs 32 5 0xa06460a2a062a2818271a2618261a0612180a450a165609465936543a182a06280918271a2618261a06187415341803140312160a1656594639461946094819365434391509195419031 box27758_7_gram74_run0_eq (box27758_7_gram74_run32_eq)

def box27758_7_gram74 : Tree 12 := .close 37 0xa06460a2a062a2818271a2618261a0612180a450a165609465936543a182a06280918271a2618261a06187415341803140312160a1656594639461946094819365434391509195419031
private theorem box27758_7_gram74_checked : box27758_7_gram74.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram73_left = true :=
  Tree.checkToFrom_close_eq box27758_7_gram74_run (by decide +kernel)

private def box27758_7_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram73_right.bind (run row27758Orientation.signs 21 0x60a560a2a062a2818271a2618261a06187412180a1656594619460948193654380434391509195419031))).map Grid.toRows)
private def box27758_7_gram75_run0 : Option (Grid 12) := box27758_7_gram75_run0Rows.map Grid.ofRows
private theorem box27758_7_gram75_run0_eq : (box27758_7_gram73_right.bind (run row27758Orientation.signs 21 0x60a560a2a062a2818271a2618261a06187412180a1656594619460948193654380434391509195419031)) = box27758_7_gram75_run0 := by decide +kernel

private theorem box27758_7_gram75_run : box27758_7_gram73_right.bind (run row27758Orientation.signs 21 0x60a560a2a062a2818271a2618261a06187412180a1656594619460948193654380434391509195419031) = box27758_7_gram75_run0 :=
  box27758_7_gram75_run0_eq

def box27758_7_gram75 : Tree 12 := .close 21 0x60a560a2a062a2818271a2618261a06187412180a1656594619460948193654380434391509195419031
private theorem box27758_7_gram75_checked : box27758_7_gram75.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram73_right = true :=
  Tree.checkToFrom_close_eq box27758_7_gram75_run (by decide +kernel)

def box27758_7_gram73 : Tree 12 := .split 6 0x826186412160639461946094 1 9 (138481397113676) box27758_7_gram74 box27758_7_gram75
private theorem box27758_7_gram73_checked : box27758_7_gram73.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram69_right = true :=
  Tree.checkToFrom_split_eq box27758_7_gram73_run box27758_7_gram73_left_eq box27758_7_gram73_right_eq box27758_7_gram74_checked box27758_7_gram75_checked

def box27758_7_gram69 : Tree 12 := .split 11 0x70815341403182308043438187418031819343919031 4 6 (-82163451310876) box27758_7_gram70 box27758_7_gram73
private theorem box27758_7_gram69_checked : box27758_7_gram69.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram68_left = true :=
  Tree.checkToFrom_split_eq box27758_7_gram69_run box27758_7_gram69_left_eq box27758_7_gram69_right_eq box27758_7_gram70_checked box27758_7_gram73_checked

private def box27758_7_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram68_right.bind (run row27758Orientation.signs 32 0x81b7b1a5a1656574b593b193a1828271a261826187217621b9802180b398b9847584b1846184b083826185418721b48021808640b398a165b98482618490b4802160864082306094618460846593b0836543b07243817081408187418641534180316394619484938193439180919031))).map Grid.toRows)
private def box27758_7_gram76_run0 : Option (Grid 12) := box27758_7_gram76_run0Rows.map Grid.ofRows
private theorem box27758_7_gram76_run0_eq : (box27758_7_gram68_right.bind (run row27758Orientation.signs 32 0x81b7b1a5a1656574b593b193a1828271a261826187217621b9802180b398b9847584b1846184b083826185418721b48021808640b398a165b98482618490b4802160864082306094618460846593b0836543b07243817081408187418641534180316394619484938193439180919031)) = box27758_7_gram76_run0 := by decide +kernel

private def box27758_7_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram76_run0.bind (run row27758Orientation.signs 24 0x81b7b1a5a1656574b593b193a1828271a261826187217621b9802180b398b9847584b1846184b083826185418721b480))).map Grid.toRows)
private def box27758_7_gram76_run32 : Option (Grid 12) := box27758_7_gram76_run32Rows.map Grid.ofRows
private theorem box27758_7_gram76_run32_eq : (box27758_7_gram76_run0.bind (run row27758Orientation.signs 24 0x81b7b1a5a1656574b593b193a1828271a261826187217621b9802180b398b9847584b1846184b083826185418721b480)) = box27758_7_gram76_run32 := by decide +kernel

private theorem box27758_7_gram76_run : box27758_7_gram68_right.bind (run row27758Orientation.signs 56 0x81b7b1a5a1656574b593b193a1828271a261826187217621b9802180b398b9847584b1846184b083826185418721b48021808640b398a165b98482618490b4802160864082306094618460846593b0836543b07243817081408187418641534180316394619484938193439180919031) = box27758_7_gram76_run32 :=
  run_from_eq row27758Orientation.signs 32 24 0x81b7b1a5a1656574b593b193a1828271a261826187217621b9802180b398b9847584b1846184b083826185418721b48021808640b398a165b98482618490b4802160864082306094618460846593b0836543b07243817081408187418641534180316394619484938193439180919031 box27758_7_gram76_run0_eq (box27758_7_gram76_run32_eq)

def box27758_7_gram76 : Tree 12 := .close 56 0x81b7b1a5a1656574b593b193a1828271a261826187217621b9802180b398b9847584b1846184b083826185418721b48021808640b398a165b98482618490b4802160864082306094618460846593b0836543b07243817081408187418641534180316394619484938193439180919031
private theorem box27758_7_gram76_checked : box27758_7_gram76.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram68_right = true :=
  Tree.checkToFrom_close_eq box27758_7_gram76_run (by decide +kernel)

def box27758_7_gram68 : Tree 12 := .split 0 0x0 1 9 (148233107582290) box27758_7_gram69 box27758_7_gram76
private theorem box27758_7_gram68_checked : box27758_7_gram68.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram60_right = true :=
  Tree.checkToFrom_split_eq box27758_7_gram68_run box27758_7_gram68_left_eq box27758_7_gram68_right_eq box27758_7_gram69_checked box27758_7_gram76_checked

def box27758_7_gram60 : Tree 12 := .split 3 0x738143818193 4 6 (-93488898500249) box27758_7_gram61 box27758_7_gram68
private theorem box27758_7_gram60_checked : box27758_7_gram60.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram59_left = true :=
  Tree.checkToFrom_split_eq box27758_7_gram60_run box27758_7_gram60_left_eq box27758_7_gram60_right_eq box27758_7_gram61_checked box27758_7_gram68_checked

private def box27758_7_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram59_right.bind (run row27758Orientation.signs 15 0xb398b9844081849082304381408180318490819380938043439195419031))).map Grid.toRows)
private def box27758_7_gram77_run0 : Option (Grid 12) := box27758_7_gram77_run0Rows.map Grid.ofRows
private theorem box27758_7_gram77_run0_eq : (box27758_7_gram59_right.bind (run row27758Orientation.signs 15 0xb398b9844081849082304381408180318490819380938043439195419031)) = box27758_7_gram77_run0 := by decide +kernel

private theorem box27758_7_gram77_run : box27758_7_gram59_right.bind (run row27758Orientation.signs 15 0xb398b9844081849082304381408180318490819380938043439195419031) = box27758_7_gram77_run0 :=
  box27758_7_gram77_run0_eq

private def box27758_7_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram77_run0 0 0 4 6 (-93488898500249) false).map Grid.toRows)
private def box27758_7_gram77_left : Option (Grid 12) := box27758_7_gram77_leftRows.map Grid.ofRows
private theorem box27758_7_gram77_left_eq : splitChild? row27758Orientation.signs box27758_7_gram77_run0 0 0 4 6 (-93488898500249) false = box27758_7_gram77_left := by decide +kernel

private def box27758_7_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram77_run0 0 0 4 6 (-93488898500249) true).map Grid.toRows)
private def box27758_7_gram77_right : Option (Grid 12) := box27758_7_gram77_rightRows.map Grid.ofRows
private theorem box27758_7_gram77_right_eq : splitChild? row27758Orientation.signs box27758_7_gram77_run0 0 0 4 6 (-93488898500249) true = box27758_7_gram77_right := by decide +kernel

private def box27758_7_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram77_left.bind (run row27758Orientation.signs 1 0x6194))).map Grid.toRows)
private def box27758_7_gram78_run0 : Option (Grid 12) := box27758_7_gram78_run0Rows.map Grid.ofRows
private theorem box27758_7_gram78_run0_eq : (box27758_7_gram77_left.bind (run row27758Orientation.signs 1 0x6194)) = box27758_7_gram78_run0 := by decide +kernel

private theorem box27758_7_gram78_run : box27758_7_gram77_left.bind (run row27758Orientation.signs 1 0x6194) = box27758_7_gram78_run0 :=
  box27758_7_gram78_run0_eq

private def box27758_7_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram78_run0 0 0 1 9 (187239949456747) false).map Grid.toRows)
private def box27758_7_gram78_left : Option (Grid 12) := box27758_7_gram78_leftRows.map Grid.ofRows
private theorem box27758_7_gram78_left_eq : splitChild? row27758Orientation.signs box27758_7_gram78_run0 0 0 1 9 (187239949456747) false = box27758_7_gram78_left := by decide +kernel

private def box27758_7_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram78_run0 0 0 1 9 (187239949456747) true).map Grid.toRows)
private def box27758_7_gram78_right : Option (Grid 12) := box27758_7_gram78_rightRows.map Grid.ofRows
private theorem box27758_7_gram78_right_eq : splitChild? row27758Orientation.signs box27758_7_gram78_run0 0 0 1 9 (187239949456747) true = box27758_7_gram78_right := by decide +kernel

private def box27758_7_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram78_left.bind (run row27758Orientation.signs 32 0x85bab593a861a821b980a26182612180a165b984826185418490b48021608640823060946184b083b0727081408132618741803184902160659460946184819395419031))).map Grid.toRows)
private def box27758_7_gram79_run0 : Option (Grid 12) := box27758_7_gram79_run0Rows.map Grid.ofRows
private theorem box27758_7_gram79_run0_eq : (box27758_7_gram78_left.bind (run row27758Orientation.signs 32 0x85bab593a861a821b980a26182612180a165b984826185418490b48021608640823060946184b083b0727081408132618741803184902160659460946184819395419031)) = box27758_7_gram79_run0 := by decide +kernel

private def box27758_7_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram79_run0.bind (run row27758Orientation.signs 2 0x85bab593))).map Grid.toRows)
private def box27758_7_gram79_run32 : Option (Grid 12) := box27758_7_gram79_run32Rows.map Grid.ofRows
private theorem box27758_7_gram79_run32_eq : (box27758_7_gram79_run0.bind (run row27758Orientation.signs 2 0x85bab593)) = box27758_7_gram79_run32 := by decide +kernel

private theorem box27758_7_gram79_run : box27758_7_gram78_left.bind (run row27758Orientation.signs 34 0x85bab593a861a821b980a26182612180a165b984826185418490b48021608640823060946184b083b0727081408132618741803184902160659460946184819395419031) = box27758_7_gram79_run32 :=
  run_from_eq row27758Orientation.signs 32 2 0x85bab593a861a821b980a26182612180a165b984826185418490b48021608640823060946184b083b0727081408132618741803184902160659460946184819395419031 box27758_7_gram79_run0_eq (box27758_7_gram79_run32_eq)

def box27758_7_gram79 : Tree 12 := .close 34 0x85bab593a861a821b980a26182612180a165b984826185418490b48021608640823060946184b083b0727081408132618741803184902160659460946184819395419031
private theorem box27758_7_gram79_checked : box27758_7_gram79.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram78_left = true :=
  Tree.checkToFrom_close_eq box27758_7_gram79_run (by decide +kernel)

private def box27758_7_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram78_right.bind (run row27758Orientation.signs 32 0x61a5a18282a1a281a861a26182618231a82121803210a16561846593a182a261826153418490218086404396a1656394609461846593438140818261534180318490216086406594619460946184608481938093439195419031))).map Grid.toRows)
private def box27758_7_gram80_run0 : Option (Grid 12) := box27758_7_gram80_run0Rows.map Grid.ofRows
private theorem box27758_7_gram80_run0_eq : (box27758_7_gram78_right.bind (run row27758Orientation.signs 32 0x61a5a18282a1a281a861a26182618231a82121803210a16561846593a182a261826153418490218086404396a1656394609461846593438140818261534180318490216086406594619460946184608481938093439195419031)) = box27758_7_gram80_run0 := by decide +kernel

private def box27758_7_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram80_run0.bind (run row27758Orientation.signs 13 0x61a5a18282a1a281a861a26182618231a82121803210a1656184))).map Grid.toRows)
private def box27758_7_gram80_run32 : Option (Grid 12) := box27758_7_gram80_run32Rows.map Grid.ofRows
private theorem box27758_7_gram80_run32_eq : (box27758_7_gram80_run0.bind (run row27758Orientation.signs 13 0x61a5a18282a1a281a861a26182618231a82121803210a1656184)) = box27758_7_gram80_run32 := by decide +kernel

private theorem box27758_7_gram80_run : box27758_7_gram78_right.bind (run row27758Orientation.signs 45 0x61a5a18282a1a281a861a26182618231a82121803210a16561846593a182a261826153418490218086404396a1656394609461846593438140818261534180318490216086406594619460946184608481938093439195419031) = box27758_7_gram80_run32 :=
  run_from_eq row27758Orientation.signs 32 13 0x61a5a18282a1a281a861a26182618231a82121803210a16561846593a182a261826153418490218086404396a1656394609461846593438140818261534180318490216086406594619460946184608481938093439195419031 box27758_7_gram80_run0_eq (box27758_7_gram80_run32_eq)

def box27758_7_gram80 : Tree 12 := .close 45 0x61a5a18282a1a281a861a26182618231a82121803210a16561846593a182a261826153418490218086404396a1656394609461846593438140818261534180318490216086406594619460946184608481938093439195419031
private theorem box27758_7_gram80_checked : box27758_7_gram80.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram78_right = true :=
  Tree.checkToFrom_close_eq box27758_7_gram80_run (by decide +kernel)

def box27758_7_gram78 : Tree 12 := .split 1 0x6194 1 9 (187239949456747) box27758_7_gram79 box27758_7_gram80
private theorem box27758_7_gram78_checked : box27758_7_gram78.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram77_left = true :=
  Tree.checkToFrom_split_eq box27758_7_gram78_run box27758_7_gram78_left_eq box27758_7_gram78_right_eq box27758_7_gram79_checked box27758_7_gram80_checked

private def box27758_7_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram77_right.bind (run row27758Orientation.signs 32 0xa065659460945094a0849054659395835081a061a45185bab5635043a182a2618261a8212180b6a8a182a861a26182615341a82121804396a16563946593a261826165415341216043968296a16563946184608492646593436153414260864043966194609460846543))).map Grid.toRows)
private def box27758_7_gram81_run0 : Option (Grid 12) := box27758_7_gram81_run0Rows.map Grid.ofRows
private theorem box27758_7_gram81_run0_eq : (box27758_7_gram77_right.bind (run row27758Orientation.signs 32 0xa065659460945094a0849054659395835081a061a45185bab5635043a182a2618261a8212180b6a8a182a861a26182615341a82121804396a16563946593a261826165415341216043968296a16563946184608492646593436153414260864043966194609460846543)) = box27758_7_gram81_run0 := by decide +kernel

private def box27758_7_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram81_run0.bind (run row27758Orientation.signs 21 0xa065659460945094a0849054659395835081a061a45185bab5635043a182a2618261a8212180b6a8a182))).map Grid.toRows)
private def box27758_7_gram81_run32 : Option (Grid 12) := box27758_7_gram81_run32Rows.map Grid.ofRows
private theorem box27758_7_gram81_run32_eq : (box27758_7_gram81_run0.bind (run row27758Orientation.signs 21 0xa065659460945094a0849054659395835081a061a45185bab5635043a182a2618261a8212180b6a8a182)) = box27758_7_gram81_run32 := by decide +kernel

private theorem box27758_7_gram81_run : box27758_7_gram77_right.bind (run row27758Orientation.signs 53 0xa065659460945094a0849054659395835081a061a45185bab5635043a182a2618261a8212180b6a8a182a861a26182615341a82121804396a16563946593a261826165415341216043968296a16563946184608492646593436153414260864043966194609460846543) = box27758_7_gram81_run32 :=
  run_from_eq row27758Orientation.signs 32 21 0xa065659460945094a0849054659395835081a061a45185bab5635043a182a2618261a8212180b6a8a182a861a26182615341a82121804396a16563946593a261826165415341216043968296a16563946184608492646593436153414260864043966194609460846543 box27758_7_gram81_run0_eq (box27758_7_gram81_run32_eq)

def box27758_7_gram81 : Tree 12 := .close 53 0xa065659460945094a0849054659395835081a061a45185bab5635043a182a2618261a8212180b6a8a182a861a26182615341a82121804396a16563946593a261826165415341216043968296a16563946184608492646593436153414260864043966194609460846543
private theorem box27758_7_gram81_checked : box27758_7_gram81.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram77_right = true :=
  Tree.checkToFrom_close_eq box27758_7_gram81_run (by decide +kernel)

def box27758_7_gram77 : Tree 12 := .split 15 0xb398b9844081849082304381408180318490819380938043439195419031 4 6 (-93488898500249) box27758_7_gram78 box27758_7_gram81
private theorem box27758_7_gram77_checked : box27758_7_gram77.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram59_right = true :=
  Tree.checkToFrom_split_eq box27758_7_gram77_run box27758_7_gram77_left_eq box27758_7_gram77_right_eq box27758_7_gram78_checked box27758_7_gram81_checked

def box27758_7_gram59 : Tree 12 := .split 0 0x0 1 9 (167736528519519) box27758_7_gram60 box27758_7_gram77
private theorem box27758_7_gram59_checked : box27758_7_gram59.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram58_left = true :=
  Tree.checkToFrom_split_eq box27758_7_gram59_run box27758_7_gram59_left_eq box27758_7_gram59_right_eq box27758_7_gram60_checked box27758_7_gram77_checked

private def box27758_7_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram58_right.bind (run row27758Orientation.signs 1 0x4396))).map Grid.toRows)
private def box27758_7_gram82_run0 : Option (Grid 12) := box27758_7_gram82_run0Rows.map Grid.ofRows
private theorem box27758_7_gram82_run0_eq : (box27758_7_gram58_right.bind (run row27758Orientation.signs 1 0x4396)) = box27758_7_gram82_run0 := by decide +kernel

private theorem box27758_7_gram82_run : box27758_7_gram58_right.bind (run row27758Orientation.signs 1 0x4396) = box27758_7_gram82_run0 :=
  box27758_7_gram82_run0_eq

private def box27758_7_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram82_run0 0 0 1 9 (167736528519519) false).map Grid.toRows)
private def box27758_7_gram82_left : Option (Grid 12) := box27758_7_gram82_leftRows.map Grid.ofRows
private theorem box27758_7_gram82_left_eq : splitChild? row27758Orientation.signs box27758_7_gram82_run0 0 0 1 9 (167736528519519) false = box27758_7_gram82_left := by decide +kernel

private def box27758_7_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram82_run0 0 0 1 9 (167736528519519) true).map Grid.toRows)
private def box27758_7_gram82_right : Option (Grid 12) := box27758_7_gram82_rightRows.map Grid.ofRows
private theorem box27758_7_gram82_right_eq : splitChild? row27758Orientation.signs box27758_7_gram82_run0 0 0 1 9 (167736528519519) true = box27758_7_gram82_right := by decide +kernel

private def box27758_7_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram82_left.bind (run row27758Orientation.signs 1 0x4391))).map Grid.toRows)
private def box27758_7_gram83_run0 : Option (Grid 12) := box27758_7_gram83_run0Rows.map Grid.ofRows
private theorem box27758_7_gram83_run0_eq : (box27758_7_gram82_left.bind (run row27758Orientation.signs 1 0x4391)) = box27758_7_gram83_run0 := by decide +kernel

private theorem box27758_7_gram83_run : box27758_7_gram82_left.bind (run row27758Orientation.signs 1 0x4391) = box27758_7_gram83_run0 :=
  box27758_7_gram83_run0_eq

private def box27758_7_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram83_run0 0 0 4 6 (-48187109742758) false).map Grid.toRows)
private def box27758_7_gram83_left : Option (Grid 12) := box27758_7_gram83_leftRows.map Grid.ofRows
private theorem box27758_7_gram83_left_eq : splitChild? row27758Orientation.signs box27758_7_gram83_run0 0 0 4 6 (-48187109742758) false = box27758_7_gram83_left := by decide +kernel

private def box27758_7_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram83_run0 0 0 4 6 (-48187109742758) true).map Grid.toRows)
private def box27758_7_gram83_right : Option (Grid 12) := box27758_7_gram83_rightRows.map Grid.ofRows
private theorem box27758_7_gram83_right_eq : splitChild? row27758Orientation.signs box27758_7_gram83_run0 0 0 4 6 (-48187109742758) true = box27758_7_gram83_right := by decide +kernel

private def box27758_7_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram83_left.bind (run row27758Orientation.signs 4 0x5341403143966194))).map Grid.toRows)
private def box27758_7_gram84_run0 : Option (Grid 12) := box27758_7_gram84_run0Rows.map Grid.ofRows
private theorem box27758_7_gram84_run0_eq : (box27758_7_gram83_left.bind (run row27758Orientation.signs 4 0x5341403143966194)) = box27758_7_gram84_run0 := by decide +kernel

private theorem box27758_7_gram84_run : box27758_7_gram83_left.bind (run row27758Orientation.signs 4 0x5341403143966194) = box27758_7_gram84_run0 :=
  box27758_7_gram84_run0_eq

private def box27758_7_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram84_run0 0 0 1 9 (148233107582290) false).map Grid.toRows)
private def box27758_7_gram84_left : Option (Grid 12) := box27758_7_gram84_leftRows.map Grid.ofRows
private theorem box27758_7_gram84_left_eq : splitChild? row27758Orientation.signs box27758_7_gram84_run0 0 0 1 9 (148233107582290) false = box27758_7_gram84_left := by decide +kernel

private def box27758_7_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram84_run0 0 0 1 9 (148233107582290) true).map Grid.toRows)
private def box27758_7_gram84_right : Option (Grid 12) := box27758_7_gram84_rightRows.map Grid.ofRows
private theorem box27758_7_gram84_right_eq : splitChild? row27758Orientation.signs box27758_7_gram84_run0 0 0 1 9 (148233107582290) true = box27758_7_gram84_right := by decide +kernel

private def box27758_7_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram84_left.bind (run row27758Orientation.signs 21 0xa840a061a165a0626094618485936593534140316541a495869463946184849381938043604343919541))).map Grid.toRows)
private def box27758_7_gram85_run0 : Option (Grid 12) := box27758_7_gram85_run0Rows.map Grid.ofRows
private theorem box27758_7_gram85_run0_eq : (box27758_7_gram84_left.bind (run row27758Orientation.signs 21 0xa840a061a165a0626094618485936593534140316541a495869463946184849381938043604343919541)) = box27758_7_gram85_run0 := by decide +kernel

private theorem box27758_7_gram85_run : box27758_7_gram84_left.bind (run row27758Orientation.signs 21 0xa840a061a165a0626094618485936593534140316541a495869463946184849381938043604343919541) = box27758_7_gram85_run0 :=
  box27758_7_gram85_run0_eq

private def box27758_7_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram85_run0 0 0 4 6 (-59512556932131) false).map Grid.toRows)
private def box27758_7_gram85_left : Option (Grid 12) := box27758_7_gram85_leftRows.map Grid.ofRows
private theorem box27758_7_gram85_left_eq : splitChild? row27758Orientation.signs box27758_7_gram85_run0 0 0 4 6 (-59512556932131) false = box27758_7_gram85_left := by decide +kernel

private def box27758_7_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram85_run0 0 0 4 6 (-59512556932131) true).map Grid.toRows)
private def box27758_7_gram85_right : Option (Grid 12) := box27758_7_gram85_rightRows.map Grid.ofRows
private theorem box27758_7_gram85_right_eq : splitChild? row27758Orientation.signs box27758_7_gram85_run0 0 0 4 6 (-59512556932131) true = box27758_7_gram85_right := by decide +kernel

private def box27758_7_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram85_left.bind (run row27758Orientation.signs 11 0x91434351539885a66593864165415341439663946194))).map Grid.toRows)
private def box27758_7_gram86_run0 : Option (Grid 12) := box27758_7_gram86_run0Rows.map Grid.ofRows
private theorem box27758_7_gram86_run0_eq : (box27758_7_gram85_left.bind (run row27758Orientation.signs 11 0x91434351539885a66593864165415341439663946194)) = box27758_7_gram86_run0 := by decide +kernel

private theorem box27758_7_gram86_run : box27758_7_gram85_left.bind (run row27758Orientation.signs 11 0x91434351539885a66593864165415341439663946194) = box27758_7_gram86_run0 :=
  box27758_7_gram86_run0_eq

def box27758_7_gram86 : Tree 12 := .close 11 0x91434351539885a66593864165415341439663946194
private theorem box27758_7_gram86_checked : box27758_7_gram86.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram85_left = true :=
  Tree.checkToFrom_close_eq box27758_7_gram86_run (by decide +kernel)

private def box27758_7_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram85_right.bind (run row27758Orientation.signs 5 0x5431539885a686416541))).map Grid.toRows)
private def box27758_7_gram87_run0 : Option (Grid 12) := box27758_7_gram87_run0Rows.map Grid.ofRows
private theorem box27758_7_gram87_run0_eq : (box27758_7_gram85_right.bind (run row27758Orientation.signs 5 0x5431539885a686416541)) = box27758_7_gram87_run0 := by decide +kernel

private theorem box27758_7_gram87_run : box27758_7_gram85_right.bind (run row27758Orientation.signs 5 0x5431539885a686416541) = box27758_7_gram87_run0 :=
  box27758_7_gram87_run0_eq

def box27758_7_gram87 : Tree 12 := .close 5 0x5431539885a686416541
private theorem box27758_7_gram87_checked : box27758_7_gram87.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram85_right = true :=
  Tree.checkToFrom_close_eq box27758_7_gram87_run (by decide +kernel)

def box27758_7_gram85 : Tree 12 := .split 21 0xa840a061a165a0626094618485936593534140316541a495869463946184849381938043604343919541 4 6 (-59512556932131) box27758_7_gram86 box27758_7_gram87
private theorem box27758_7_gram85_checked : box27758_7_gram85.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram84_left = true :=
  Tree.checkToFrom_split_eq box27758_7_gram85_run box27758_7_gram85_left_eq box27758_7_gram85_right_eq box27758_7_gram86_checked box27758_7_gram87_checked

private def box27758_7_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram84_right.bind (run row27758Orientation.signs 25 0xa082a06282a1a281a2618261a0618641803121608296a1658694619460946184659384938193654380436043439195419031))).map Grid.toRows)
private def box27758_7_gram88_run0 : Option (Grid 12) := box27758_7_gram88_run0Rows.map Grid.ofRows
private theorem box27758_7_gram88_run0_eq : (box27758_7_gram84_right.bind (run row27758Orientation.signs 25 0xa082a06282a1a281a2618261a0618641803121608296a1658694619460946184659384938193654380436043439195419031)) = box27758_7_gram88_run0 := by decide +kernel

private theorem box27758_7_gram88_run : box27758_7_gram84_right.bind (run row27758Orientation.signs 25 0xa082a06282a1a281a2618261a0618641803121608296a1658694619460946184659384938193654380436043439195419031) = box27758_7_gram88_run0 :=
  box27758_7_gram88_run0_eq

def box27758_7_gram88 : Tree 12 := .close 25 0xa082a06282a1a281a2618261a0618641803121608296a1658694619460946184659384938193654380436043439195419031
private theorem box27758_7_gram88_checked : box27758_7_gram88.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram84_right = true :=
  Tree.checkToFrom_close_eq box27758_7_gram88_run (by decide +kernel)

def box27758_7_gram84 : Tree 12 := .split 4 0x5341403143966194 1 9 (148233107582290) box27758_7_gram85 box27758_7_gram88
private theorem box27758_7_gram84_checked : box27758_7_gram84.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram83_left = true :=
  Tree.checkToFrom_split_eq box27758_7_gram84_run box27758_7_gram84_left_eq box27758_7_gram84_right_eq box27758_7_gram85_checked box27758_7_gram88_checked

private def box27758_7_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram83_right.bind (run row27758Orientation.signs 2 0x94314396))).map Grid.toRows)
private def box27758_7_gram89_run0 : Option (Grid 12) := box27758_7_gram89_run0Rows.map Grid.ofRows
private theorem box27758_7_gram89_run0_eq : (box27758_7_gram83_right.bind (run row27758Orientation.signs 2 0x94314396)) = box27758_7_gram89_run0 := by decide +kernel

private theorem box27758_7_gram89_run : box27758_7_gram83_right.bind (run row27758Orientation.signs 2 0x94314396) = box27758_7_gram89_run0 :=
  box27758_7_gram89_run0_eq

def box27758_7_gram89 : Tree 12 := .close 2 0x94314396
private theorem box27758_7_gram89_checked : box27758_7_gram89.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram83_right = true :=
  Tree.checkToFrom_close_eq box27758_7_gram89_run (by decide +kernel)

def box27758_7_gram83 : Tree 12 := .split 1 0x4391 4 6 (-48187109742758) box27758_7_gram84 box27758_7_gram89
private theorem box27758_7_gram83_checked : box27758_7_gram83.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram82_left = true :=
  Tree.checkToFrom_split_eq box27758_7_gram83_run box27758_7_gram83_left_eq box27758_7_gram83_right_eq box27758_7_gram84_checked box27758_7_gram89_checked

private def box27758_7_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram82_right.bind (run row27758Orientation.signs 3 0x419391434391))).map Grid.toRows)
private def box27758_7_gram90_run0 : Option (Grid 12) := box27758_7_gram90_run0Rows.map Grid.ofRows
private theorem box27758_7_gram90_run0_eq : (box27758_7_gram82_right.bind (run row27758Orientation.signs 3 0x419391434391)) = box27758_7_gram90_run0 := by decide +kernel

private theorem box27758_7_gram90_run : box27758_7_gram82_right.bind (run row27758Orientation.signs 3 0x419391434391) = box27758_7_gram90_run0 :=
  box27758_7_gram90_run0_eq

def box27758_7_gram90 : Tree 12 := .close 3 0x419391434391
private theorem box27758_7_gram90_checked : box27758_7_gram90.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram82_right = true :=
  Tree.checkToFrom_close_eq box27758_7_gram90_run (by decide +kernel)

def box27758_7_gram82 : Tree 12 := .split 1 0x4396 1 9 (167736528519519) box27758_7_gram83 box27758_7_gram90
private theorem box27758_7_gram82_checked : box27758_7_gram82.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram58_right = true :=
  Tree.checkToFrom_split_eq box27758_7_gram82_run box27758_7_gram82_left_eq box27758_7_gram82_right_eq box27758_7_gram83_checked box27758_7_gram90_checked

def box27758_7_gram58 : Tree 12 := .split 0 0x0 4 6 (-70838004121503) box27758_7_gram59 box27758_7_gram82
theorem box27758_7_gram58_checked : box27758_7_gram58.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram22_right = true :=
  Tree.checkToFrom_split_eq box27758_7_gram58_run box27758_7_gram58_left_eq box27758_7_gram58_right_eq box27758_7_gram59_checked box27758_7_gram82_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
