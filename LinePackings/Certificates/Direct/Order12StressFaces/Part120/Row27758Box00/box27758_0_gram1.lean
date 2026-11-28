module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box00.Bounds

/-! # Gram checks for row 27758 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27758_0_gram1_run : box27758_0_gram0_left.bind (run row27758Orientation.signs 0 0x0) = box27758_0_gram0_left :=
  run_from_zero row27758Orientation.signs 0 box27758_0_gram0_left

private def box27758_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_0_gram0_left 0 0 1 9 (124298901499677) false).map Grid.toRows)
private def box27758_0_gram1_left : Option (Grid 12) := box27758_0_gram1_leftRows.map Grid.ofRows
private theorem box27758_0_gram1_left_eq : splitChild? row27758Orientation.signs box27758_0_gram0_left 0 0 1 9 (124298901499677) false = box27758_0_gram1_left := by decide +kernel

private def box27758_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_0_gram0_left 0 0 1 9 (124298901499677) true).map Grid.toRows)
private def box27758_0_gram1_right : Option (Grid 12) := box27758_0_gram1_rightRows.map Grid.ofRows
private theorem box27758_0_gram1_right_eq : splitChild? row27758Orientation.signs box27758_0_gram0_left 0 0 1 9 (124298901499677) true = box27758_0_gram1_right := by decide +kernel

private def box27758_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram1_left.bind (run row27758Orientation.signs 16 0x7620769470946094905360729540971070627694609470549053759150919741))).map Grid.toRows)
private def box27758_0_gram2_run0 : Option (Grid 12) := box27758_0_gram2_run0Rows.map Grid.ofRows
private theorem box27758_0_gram2_run0_eq : (box27758_0_gram1_left.bind (run row27758Orientation.signs 16 0x7620769470946094905360729540971070627694609470549053759150919741)) = box27758_0_gram2_run0 := by decide +kernel

private theorem box27758_0_gram2_run : box27758_0_gram1_left.bind (run row27758Orientation.signs 16 0x7620769470946094905360729540971070627694609470549053759150919741) = box27758_0_gram2_run0 :=
  box27758_0_gram2_run0_eq

def box27758_0_gram2 : Tree 12 := .close 16 0x7620769470946094905360729540971070627694609470549053759150919741
private theorem box27758_0_gram2_checked : box27758_0_gram2.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box27758_0_gram2_run (by decide +kernel)

private theorem box27758_0_gram3_run : box27758_0_gram1_right.bind (run row27758Orientation.signs 0 0x0) = box27758_0_gram1_right :=
  run_from_zero row27758Orientation.signs 0 box27758_0_gram1_right

private def box27758_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_0_gram1_right 0 0 4 6 (-157739010438956) false).map Grid.toRows)
private def box27758_0_gram3_left : Option (Grid 12) := box27758_0_gram3_leftRows.map Grid.ofRows
private theorem box27758_0_gram3_left_eq : splitChild? row27758Orientation.signs box27758_0_gram1_right 0 0 4 6 (-157739010438956) false = box27758_0_gram3_left := by decide +kernel

private def box27758_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_0_gram1_right 0 0 4 6 (-157739010438956) true).map Grid.toRows)
private def box27758_0_gram3_right : Option (Grid 12) := box27758_0_gram3_rightRows.map Grid.ofRows
private theorem box27758_0_gram3_right_eq : splitChild? row27758Orientation.signs box27758_0_gram1_right 0 0 4 6 (-157739010438956) true = box27758_0_gram3_right := by decide +kernel

private def box27758_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram3_left.bind (run row27758Orientation.signs 5 0x97409764706276946094))).map Grid.toRows)
private def box27758_0_gram4_run0 : Option (Grid 12) := box27758_0_gram4_run0Rows.map Grid.ofRows
private theorem box27758_0_gram4_run0_eq : (box27758_0_gram3_left.bind (run row27758Orientation.signs 5 0x97409764706276946094)) = box27758_0_gram4_run0 := by decide +kernel

private theorem box27758_0_gram4_run : box27758_0_gram3_left.bind (run row27758Orientation.signs 5 0x97409764706276946094) = box27758_0_gram4_run0 :=
  box27758_0_gram4_run0_eq

private def box27758_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_0_gram4_run0 0 0 1 9 (164228110272561) false).map Grid.toRows)
private def box27758_0_gram4_left : Option (Grid 12) := box27758_0_gram4_leftRows.map Grid.ofRows
private theorem box27758_0_gram4_left_eq : splitChild? row27758Orientation.signs box27758_0_gram4_run0 0 0 1 9 (164228110272561) false = box27758_0_gram4_left := by decide +kernel

private def box27758_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_0_gram4_run0 0 0 1 9 (164228110272561) true).map Grid.toRows)
private def box27758_0_gram4_right : Option (Grid 12) := box27758_0_gram4_rightRows.map Grid.ofRows
private theorem box27758_0_gram4_right_eq : splitChild? row27758Orientation.signs box27758_0_gram4_run0 0 0 1 9 (164228110272561) true = box27758_0_gram4_right := by decide +kernel

private def box27758_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram4_left.bind (run row27758Orientation.signs 14 0x50966072708190718741971065948193804343918091709150919541))).map Grid.toRows)
private def box27758_0_gram5_run0 : Option (Grid 12) := box27758_0_gram5_run0Rows.map Grid.ofRows
private theorem box27758_0_gram5_run0_eq : (box27758_0_gram4_left.bind (run row27758Orientation.signs 14 0x50966072708190718741971065948193804343918091709150919541)) = box27758_0_gram5_run0 := by decide +kernel

private theorem box27758_0_gram5_run : box27758_0_gram4_left.bind (run row27758Orientation.signs 14 0x50966072708190718741971065948193804343918091709150919541) = box27758_0_gram5_run0 :=
  box27758_0_gram5_run0_eq

def box27758_0_gram5 : Tree 12 := .close 14 0x50966072708190718741971065948193804343918091709150919541
private theorem box27758_0_gram5_checked : box27758_0_gram5.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box27758_0_gram5_run (by decide +kernel)

private def box27758_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram4_right.bind (run row27758Orientation.signs 23 0x85bab563b67153616120b1a5b1a46094a1844081a841854180318490a465a1656594619481938093804343919031))).map Grid.toRows)
private def box27758_0_gram6_run0 : Option (Grid 12) := box27758_0_gram6_run0Rows.map Grid.ofRows
private theorem box27758_0_gram6_run0_eq : (box27758_0_gram4_right.bind (run row27758Orientation.signs 23 0x85bab563b67153616120b1a5b1a46094a1844081a841854180318490a465a1656594619481938093804343919031)) = box27758_0_gram6_run0 := by decide +kernel

private theorem box27758_0_gram6_run : box27758_0_gram4_right.bind (run row27758Orientation.signs 23 0x85bab563b67153616120b1a5b1a46094a1844081a841854180318490a465a1656594619481938093804343919031) = box27758_0_gram6_run0 :=
  box27758_0_gram6_run0_eq

def box27758_0_gram6 : Tree 12 := .close 23 0x85bab563b67153616120b1a5b1a46094a1844081a841854180318490a465a1656594619481938093804343919031
private theorem box27758_0_gram6_checked : box27758_0_gram6.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box27758_0_gram6_run (by decide +kernel)

def box27758_0_gram4 : Tree 12 := .split 5 0x97409764706276946094 1 9 (164228110272561) box27758_0_gram5 box27758_0_gram6
private theorem box27758_0_gram4_checked : box27758_0_gram4.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram3_left = true :=
  Tree.checkToFrom_split_eq box27758_0_gram4_run box27758_0_gram4_left_eq box27758_0_gram4_right_eq box27758_0_gram5_checked box27758_0_gram6_checked

private theorem box27758_0_gram7_run : box27758_0_gram3_right.bind (run row27758Orientation.signs 0 0x0) = box27758_0_gram3_right :=
  run_from_zero row27758Orientation.signs 0 box27758_0_gram3_right

private def box27758_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_0_gram3_right 0 0 1 9 (164228110272561) false).map Grid.toRows)
private def box27758_0_gram7_left : Option (Grid 12) := box27758_0_gram7_leftRows.map Grid.ofRows
private theorem box27758_0_gram7_left_eq : splitChild? row27758Orientation.signs box27758_0_gram3_right 0 0 1 9 (164228110272561) false = box27758_0_gram7_left := by decide +kernel

private def box27758_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_0_gram3_right 0 0 1 9 (164228110272561) true).map Grid.toRows)
private def box27758_0_gram7_right : Option (Grid 12) := box27758_0_gram7_rightRows.map Grid.ofRows
private theorem box27758_0_gram7_right_eq : splitChild? row27758Orientation.signs box27758_0_gram3_right 0 0 1 9 (164228110272561) true = box27758_0_gram7_right := by decide +kernel

private def box27758_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram7_left.bind (run row27758Orientation.signs 10 0x7081403180437381438187416194819343919031))).map Grid.toRows)
private def box27758_0_gram8_run0 : Option (Grid 12) := box27758_0_gram8_run0Rows.map Grid.ofRows
private theorem box27758_0_gram8_run0_eq : (box27758_0_gram7_left.bind (run row27758Orientation.signs 10 0x7081403180437381438187416194819343919031)) = box27758_0_gram8_run0 := by decide +kernel

private theorem box27758_0_gram8_run : box27758_0_gram7_left.bind (run row27758Orientation.signs 10 0x7081403180437381438187416194819343919031) = box27758_0_gram8_run0 :=
  box27758_0_gram8_run0_eq

private def box27758_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_0_gram8_run0 0 0 4 6 (-134529856135711) false).map Grid.toRows)
private def box27758_0_gram8_left : Option (Grid 12) := box27758_0_gram8_leftRows.map Grid.ofRows
private theorem box27758_0_gram8_left_eq : splitChild? row27758Orientation.signs box27758_0_gram8_run0 0 0 4 6 (-134529856135711) false = box27758_0_gram8_left := by decide +kernel

private def box27758_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_0_gram8_run0 0 0 4 6 (-134529856135711) true).map Grid.toRows)
private def box27758_0_gram8_right : Option (Grid 12) := box27758_0_gram8_rightRows.map Grid.ofRows
private theorem box27758_0_gram8_right_eq : splitChild? row27758Orientation.signs box27758_0_gram8_run0 0 0 4 6 (-134529856135711) true = box27758_0_gram8_right := by decide +kernel

private def box27758_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram8_left.bind (run row27758Orientation.signs 13 0x4096907697646072706276417621216076206194609460727641))).map Grid.toRows)
private def box27758_0_gram9_run0 : Option (Grid 12) := box27758_0_gram9_run0Rows.map Grid.ofRows
private theorem box27758_0_gram9_run0_eq : (box27758_0_gram8_left.bind (run row27758Orientation.signs 13 0x4096907697646072706276417621216076206194609460727641)) = box27758_0_gram9_run0 := by decide +kernel

private theorem box27758_0_gram9_run : box27758_0_gram8_left.bind (run row27758Orientation.signs 13 0x4096907697646072706276417621216076206194609460727641) = box27758_0_gram9_run0 :=
  box27758_0_gram9_run0_eq

def box27758_0_gram9 : Tree 12 := .close 13 0x4096907697646072706276417621216076206194609460727641
private theorem box27758_0_gram9_checked : box27758_0_gram9.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box27758_0_gram9_run (by decide +kernel)

private theorem box27758_0_gram10_run : box27758_0_gram8_right.bind (run row27758Orientation.signs 0 0x0) = box27758_0_gram8_right :=
  run_from_zero row27758Orientation.signs 0 box27758_0_gram8_right

private def box27758_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_0_gram8_right 0 0 1 9 (144263505886119) false).map Grid.toRows)
private def box27758_0_gram10_left : Option (Grid 12) := box27758_0_gram10_leftRows.map Grid.ofRows
private theorem box27758_0_gram10_left_eq : splitChild? row27758Orientation.signs box27758_0_gram8_right 0 0 1 9 (144263505886119) false = box27758_0_gram10_left := by decide +kernel

private def box27758_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_0_gram8_right 0 0 1 9 (144263505886119) true).map Grid.toRows)
private def box27758_0_gram10_right : Option (Grid 12) := box27758_0_gram10_rightRows.map Grid.ofRows
private theorem box27758_0_gram10_right_eq : splitChild? row27758Orientation.signs box27758_0_gram8_right 0 0 1 9 (144263505886119) true = box27758_0_gram10_right := by decide +kernel

private def box27758_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram10_left.bind (run row27758Orientation.signs 11 0x60727081874176418031619460948193804343919031))).map Grid.toRows)
private def box27758_0_gram11_run0 : Option (Grid 12) := box27758_0_gram11_run0Rows.map Grid.ofRows
private theorem box27758_0_gram11_run0_eq : (box27758_0_gram10_left.bind (run row27758Orientation.signs 11 0x60727081874176418031619460948193804343919031)) = box27758_0_gram11_run0 := by decide +kernel

private theorem box27758_0_gram11_run : box27758_0_gram10_left.bind (run row27758Orientation.signs 11 0x60727081874176418031619460948193804343919031) = box27758_0_gram11_run0 :=
  box27758_0_gram11_run0_eq

def box27758_0_gram11 : Tree 12 := .close 11 0x60727081874176418031619460948193804343919031
private theorem box27758_0_gram11_checked : box27758_0_gram11.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram10_left = true :=
  Tree.checkToFrom_close_eq box27758_0_gram11_run (by decide +kernel)

private def box27758_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram10_right.bind (run row27758Orientation.signs 32 0xb085b074507470647054b593b0737062b35252813281508182717621b980b4805280218085bab398b287a8956094b984b58450845274b0737062428140818271876175617361826185418490b48021608230762060947354b08386435043b072706243817081408152613261874176415341803184902160762065946194609481938043439195419031))).map Grid.toRows)
private def box27758_0_gram12_run0 : Option (Grid 12) := box27758_0_gram12_run0Rows.map Grid.ofRows
private theorem box27758_0_gram12_run0_eq : (box27758_0_gram10_right.bind (run row27758Orientation.signs 32 0xb085b074507470647054b593b0737062b35252813281508182717621b980b4805280218085bab398b287a8956094b984b58450845274b0737062428140818271876175617361826185418490b48021608230762060947354b08386435043b072706243817081408152613261874176415341803184902160762065946194609481938043439195419031)) = box27758_0_gram12_run0 := by decide +kernel

private def box27758_0_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram12_run0.bind (run row27758Orientation.signs 32 0xb085b074507470647054b593b0737062b35252813281508182717621b980b4805280218085bab398b287a8956094b984b58450845274b073706242814081827187617561736182618541))).map Grid.toRows)
private def box27758_0_gram12_run32 : Option (Grid 12) := box27758_0_gram12_run32Rows.map Grid.ofRows
private theorem box27758_0_gram12_run32_eq : (box27758_0_gram12_run0.bind (run row27758Orientation.signs 32 0xb085b074507470647054b593b0737062b35252813281508182717621b980b4805280218085bab398b287a8956094b984b58450845274b073706242814081827187617561736182618541)) = box27758_0_gram12_run32 := by decide +kernel

private def box27758_0_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram12_run32.bind (run row27758Orientation.signs 5 0xb085b074507470647054))).map Grid.toRows)
private def box27758_0_gram12_run64 : Option (Grid 12) := box27758_0_gram12_run64Rows.map Grid.ofRows
private theorem box27758_0_gram12_run64_eq : (box27758_0_gram12_run32.bind (run row27758Orientation.signs 5 0xb085b074507470647054)) = box27758_0_gram12_run64 := by decide +kernel

private theorem box27758_0_gram12_run : box27758_0_gram10_right.bind (run row27758Orientation.signs 69 0xb085b074507470647054b593b0737062b35252813281508182717621b980b4805280218085bab398b287a8956094b984b58450845274b0737062428140818271876175617361826185418490b48021608230762060947354b08386435043b072706243817081408152613261874176415341803184902160762065946194609481938043439195419031) = box27758_0_gram12_run64 :=
  run_from_eq row27758Orientation.signs 32 37 0xb085b074507470647054b593b0737062b35252813281508182717621b980b4805280218085bab398b287a8956094b984b58450845274b0737062428140818271876175617361826185418490b48021608230762060947354b08386435043b072706243817081408152613261874176415341803184902160762065946194609481938043439195419031 box27758_0_gram12_run0_eq (run_from_eq row27758Orientation.signs 32 5 0xb085b074507470647054b593b0737062b35252813281508182717621b980b4805280218085bab398b287a8956094b984b58450845274b073706242814081827187617561736182618541 box27758_0_gram12_run32_eq (box27758_0_gram12_run64_eq))

def box27758_0_gram12 : Tree 12 := .close 69 0xb085b074507470647054b593b0737062b35252813281508182717621b980b4805280218085bab398b287a8956094b984b58450845274b0737062428140818271876175617361826185418490b48021608230762060947354b08386435043b072706243817081408152613261874176415341803184902160762065946194609481938043439195419031
private theorem box27758_0_gram12_checked : box27758_0_gram12.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram10_right = true :=
  Tree.checkToFrom_close_eq box27758_0_gram12_run (by decide +kernel)

def box27758_0_gram10 : Tree 12 := .split 0 0x0 1 9 (144263505886119) box27758_0_gram11 box27758_0_gram12
private theorem box27758_0_gram10_checked : box27758_0_gram10.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram8_right = true :=
  Tree.checkToFrom_split_eq box27758_0_gram10_run box27758_0_gram10_left_eq box27758_0_gram10_right_eq box27758_0_gram11_checked box27758_0_gram12_checked

def box27758_0_gram8 : Tree 12 := .split 10 0x7081403180437381438187416194819343919031 4 6 (-134529856135711) box27758_0_gram9 box27758_0_gram10
private theorem box27758_0_gram8_checked : box27758_0_gram8.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram7_left = true :=
  Tree.checkToFrom_split_eq box27758_0_gram8_run box27758_0_gram8_left_eq box27758_0_gram8_right_eq box27758_0_gram9_checked box27758_0_gram10_checked

private def box27758_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram7_right.bind (run row27758Orientation.signs 16 0xb083b398b984b480b083b0727041504184904081849080318193809195419031))).map Grid.toRows)
private def box27758_0_gram13_run0 : Option (Grid 12) := box27758_0_gram13_run0Rows.map Grid.ofRows
private theorem box27758_0_gram13_run0_eq : (box27758_0_gram7_right.bind (run row27758Orientation.signs 16 0xb083b398b984b480b083b0727041504184904081849080318193809195419031)) = box27758_0_gram13_run0 := by decide +kernel

private theorem box27758_0_gram13_run : box27758_0_gram7_right.bind (run row27758Orientation.signs 16 0xb083b398b984b480b083b0727041504184904081849080318193809195419031) = box27758_0_gram13_run0 :=
  box27758_0_gram13_run0_eq

private def box27758_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_0_gram13_run0 0 0 4 6 (-134529856135711) false).map Grid.toRows)
private def box27758_0_gram13_left : Option (Grid 12) := box27758_0_gram13_leftRows.map Grid.ofRows
private theorem box27758_0_gram13_left_eq : splitChild? row27758Orientation.signs box27758_0_gram13_run0 0 0 4 6 (-134529856135711) false = box27758_0_gram13_left := by decide +kernel

private def box27758_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_0_gram13_run0 0 0 4 6 (-134529856135711) true).map Grid.toRows)
private def box27758_0_gram13_right : Option (Grid 12) := box27758_0_gram13_rightRows.map Grid.ofRows
private theorem box27758_0_gram13_right_eq : splitChild? row27758Orientation.signs box27758_0_gram13_run0 0 0 4 6 (-134529856135711) true = box27758_0_gram13_right := by decide +kernel

private def box27758_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram13_left.bind (run row27758Orientation.signs 18 0x8154845185bab5747590a8409740a084a0647062a4616120a1657694659461946094b480))).map Grid.toRows)
private def box27758_0_gram14_run0 : Option (Grid 12) := box27758_0_gram14_run0Rows.map Grid.ofRows
private theorem box27758_0_gram14_run0_eq : (box27758_0_gram13_left.bind (run row27758Orientation.signs 18 0x8154845185bab5747590a8409740a084a0647062a4616120a1657694659461946094b480)) = box27758_0_gram14_run0 := by decide +kernel

private theorem box27758_0_gram14_run : box27758_0_gram13_left.bind (run row27758Orientation.signs 18 0x8154845185bab5747590a8409740a084a0647062a4616120a1657694659461946094b480) = box27758_0_gram14_run0 :=
  box27758_0_gram14_run0_eq

def box27758_0_gram14 : Tree 12 := .close 18 0x8154845185bab5747590a8409740a084a0647062a4616120a1657694659461946094b480
private theorem box27758_0_gram14_checked : box27758_0_gram14.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram13_left = true :=
  Tree.checkToFrom_close_eq box27758_0_gram14_run (by decide +kernel)

private theorem box27758_0_gram15_run : box27758_0_gram13_right.bind (run row27758Orientation.signs 0 0x0) = box27758_0_gram13_right :=
  run_from_zero row27758Orientation.signs 0 box27758_0_gram13_right

private def box27758_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_0_gram13_right 0 0 1 9 (184192714659003) false).map Grid.toRows)
private def box27758_0_gram15_left : Option (Grid 12) := box27758_0_gram15_leftRows.map Grid.ofRows
private theorem box27758_0_gram15_left_eq : splitChild? row27758Orientation.signs box27758_0_gram13_right 0 0 1 9 (184192714659003) false = box27758_0_gram15_left := by decide +kernel

private def box27758_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_0_gram13_right 0 0 1 9 (184192714659003) true).map Grid.toRows)
private def box27758_0_gram15_right : Option (Grid 12) := box27758_0_gram15_rightRows.map Grid.ofRows
private theorem box27758_0_gram15_right_eq : splitChild? row27758Orientation.signs box27758_0_gram13_right 0 0 1 9 (184192714659003) true = box27758_0_gram15_right := by decide +kernel

private def box27758_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram15_left.bind (run row27758Orientation.signs 32 0xb852b53282b15381b2815281b2718261526132612180b130321085bab398b395b095b574b2745274b154b593b083428182717561826185415341504176218490b980b480a840864021303210b3986094b984a084b083b072a062438170814081a4613261874180318490b48021608230a16565946194609481938093439195419031))).map Grid.toRows)
private def box27758_0_gram16_run0 : Option (Grid 12) := box27758_0_gram16_run0Rows.map Grid.ofRows
private theorem box27758_0_gram16_run0_eq : (box27758_0_gram15_left.bind (run row27758Orientation.signs 32 0xb852b53282b15381b2815281b2718261526132612180b130321085bab398b395b095b574b2745274b154b593b083428182717561826185415341504176218490b980b480a840864021303210b3986094b984a084b083b072a062438170814081a4613261874180318490b48021608230a16565946194609481938093439195419031)) = box27758_0_gram16_run0 := by decide +kernel

private def box27758_0_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram16_run0.bind (run row27758Orientation.signs 32 0xb852b53282b15381b2815281b2718261526132612180b130321085bab398b395b095b574b2745274b154b593b083428182717561826185415341504176218490b980))).map Grid.toRows)
private def box27758_0_gram16_run32 : Option (Grid 12) := box27758_0_gram16_run32Rows.map Grid.ofRows
private theorem box27758_0_gram16_run32_eq : (box27758_0_gram16_run0.bind (run row27758Orientation.signs 32 0xb852b53282b15381b2815281b2718261526132612180b130321085bab398b395b095b574b2745274b154b593b083428182717561826185415341504176218490b980)) = box27758_0_gram16_run32 := by decide +kernel

private def box27758_0_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram16_run32.bind (run row27758Orientation.signs 1 0xb852))).map Grid.toRows)
private def box27758_0_gram16_run64 : Option (Grid 12) := box27758_0_gram16_run64Rows.map Grid.ofRows
private theorem box27758_0_gram16_run64_eq : (box27758_0_gram16_run32.bind (run row27758Orientation.signs 1 0xb852)) = box27758_0_gram16_run64 := by decide +kernel

private theorem box27758_0_gram16_run : box27758_0_gram15_left.bind (run row27758Orientation.signs 65 0xb852b53282b15381b2815281b2718261526132612180b130321085bab398b395b095b574b2745274b154b593b083428182717561826185415341504176218490b980b480a840864021303210b3986094b984a084b083b072a062438170814081a4613261874180318490b48021608230a16565946194609481938093439195419031) = box27758_0_gram16_run64 :=
  run_from_eq row27758Orientation.signs 32 33 0xb852b53282b15381b2815281b2718261526132612180b130321085bab398b395b095b574b2745274b154b593b083428182717561826185415341504176218490b980b480a840864021303210b3986094b984a084b083b072a062438170814081a4613261874180318490b48021608230a16565946194609481938093439195419031 box27758_0_gram16_run0_eq (run_from_eq row27758Orientation.signs 32 1 0xb852b53282b15381b2815281b2718261526132612180b130321085bab398b395b095b574b2745274b154b593b083428182717561826185415341504176218490b980 box27758_0_gram16_run32_eq (box27758_0_gram16_run64_eq))

def box27758_0_gram16 : Tree 12 := .close 65 0xb852b53282b15381b2815281b2718261526132612180b130321085bab398b395b095b574b2745274b154b593b083428182717561826185415341504176218490b980b480a840864021303210b3986094b984a084b083b072a062438170814081a4613261874180318490b48021608230a16565946194609481938093439195419031
private theorem box27758_0_gram16_checked : box27758_0_gram16.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram15_left = true :=
  Tree.checkToFrom_close_eq box27758_0_gram16_run (by decide +kernel)

private def box27758_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram15_right.bind (run row27758Orientation.signs 13 0x85bab584a84185418490b480a465a16565946194809395419031))).map Grid.toRows)
private def box27758_0_gram17_run0 : Option (Grid 12) := box27758_0_gram17_run0Rows.map Grid.ofRows
private theorem box27758_0_gram17_run0_eq : (box27758_0_gram15_right.bind (run row27758Orientation.signs 13 0x85bab584a84185418490b480a465a16565946194809395419031)) = box27758_0_gram17_run0 := by decide +kernel

private theorem box27758_0_gram17_run : box27758_0_gram15_right.bind (run row27758Orientation.signs 13 0x85bab584a84185418490b480a465a16565946194809395419031) = box27758_0_gram17_run0 :=
  box27758_0_gram17_run0_eq

def box27758_0_gram17 : Tree 12 := .close 13 0x85bab584a84185418490b480a465a16565946194809395419031
private theorem box27758_0_gram17_checked : box27758_0_gram17.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram15_right = true :=
  Tree.checkToFrom_close_eq box27758_0_gram17_run (by decide +kernel)

def box27758_0_gram15 : Tree 12 := .split 0 0x0 1 9 (184192714659003) box27758_0_gram16 box27758_0_gram17
private theorem box27758_0_gram15_checked : box27758_0_gram15.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram13_right = true :=
  Tree.checkToFrom_split_eq box27758_0_gram15_run box27758_0_gram15_left_eq box27758_0_gram15_right_eq box27758_0_gram16_checked box27758_0_gram17_checked

def box27758_0_gram13 : Tree 12 := .split 16 0xb083b398b984b480b083b0727041504184904081849080318193809195419031 4 6 (-134529856135711) box27758_0_gram14 box27758_0_gram15
private theorem box27758_0_gram13_checked : box27758_0_gram13.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram7_right = true :=
  Tree.checkToFrom_split_eq box27758_0_gram13_run box27758_0_gram13_left_eq box27758_0_gram13_right_eq box27758_0_gram14_checked box27758_0_gram15_checked

def box27758_0_gram7 : Tree 12 := .split 0 0x0 1 9 (164228110272561) box27758_0_gram8 box27758_0_gram13
private theorem box27758_0_gram7_checked : box27758_0_gram7.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box27758_0_gram7_run box27758_0_gram7_left_eq box27758_0_gram7_right_eq box27758_0_gram8_checked box27758_0_gram13_checked

def box27758_0_gram3 : Tree 12 := .split 0 0x0 4 6 (-157739010438956) box27758_0_gram4 box27758_0_gram7
private theorem box27758_0_gram3_checked : box27758_0_gram3.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box27758_0_gram3_run box27758_0_gram3_left_eq box27758_0_gram3_right_eq box27758_0_gram4_checked box27758_0_gram7_checked

def box27758_0_gram1 : Tree 12 := .split 0 0x0 1 9 (124298901499677) box27758_0_gram2 box27758_0_gram3
theorem box27758_0_gram1_checked : box27758_0_gram1.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box27758_0_gram1_run box27758_0_gram1_left_eq box27758_0_gram1_right_eq box27758_0_gram2_checked box27758_0_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
