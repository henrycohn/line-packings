module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box04.Bounds

/-! # Gram checks for row 27758 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27758_4_gram1_run : box27758_4_gram0_left.bind (run row27758Orientation.signs 0 0x0) = box27758_4_gram0_left :=
  run_from_zero row27758Orientation.signs 0 box27758_4_gram0_left

private def box27758_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram0_left 0 0 1 9 (126825762067798) false).map Grid.toRows)
private def box27758_4_gram1_left : Option (Grid 12) := box27758_4_gram1_leftRows.map Grid.ofRows
private theorem box27758_4_gram1_left_eq : splitChild? row27758Orientation.signs box27758_4_gram0_left 0 0 1 9 (126825762067798) false = box27758_4_gram1_left := by decide +kernel

private def box27758_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram0_left 0 0 1 9 (126825762067798) true).map Grid.toRows)
private def box27758_4_gram1_right : Option (Grid 12) := box27758_4_gram1_rightRows.map Grid.ofRows
private theorem box27758_4_gram1_right_eq : splitChild? row27758Orientation.signs box27758_4_gram0_left 0 0 1 9 (126825762067798) true = box27758_4_gram1_right := by decide +kernel

private def box27758_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram1_left.bind (run row27758Orientation.signs 15 0x705495407584859390537062954060949053954076946194905350919741))).map Grid.toRows)
private def box27758_4_gram2_run0 : Option (Grid 12) := box27758_4_gram2_run0Rows.map Grid.ofRows
private theorem box27758_4_gram2_run0_eq : (box27758_4_gram1_left.bind (run row27758Orientation.signs 15 0x705495407584859390537062954060949053954076946194905350919741)) = box27758_4_gram2_run0 := by decide +kernel

private theorem box27758_4_gram2_run : box27758_4_gram1_left.bind (run row27758Orientation.signs 15 0x705495407584859390537062954060949053954076946194905350919741) = box27758_4_gram2_run0 :=
  box27758_4_gram2_run0_eq

private def box27758_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram2_run0 0 0 4 6 (-159850790940002) false).map Grid.toRows)
private def box27758_4_gram2_left : Option (Grid 12) := box27758_4_gram2_leftRows.map Grid.ofRows
private theorem box27758_4_gram2_left_eq : splitChild? row27758Orientation.signs box27758_4_gram2_run0 0 0 4 6 (-159850790940002) false = box27758_4_gram2_left := by decide +kernel

private def box27758_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram2_run0 0 0 4 6 (-159850790940002) true).map Grid.toRows)
private def box27758_4_gram2_right : Option (Grid 12) := box27758_4_gram2_rightRows.map Grid.ofRows
private theorem box27758_4_gram2_right_eq : splitChild? row27758Orientation.signs box27758_4_gram2_run0 0 0 4 6 (-159850790940002) true = box27758_4_gram2_right := by decide +kernel

private def box27758_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram2_left.bind (run row27758Orientation.signs 11 0x70627091762060959165769465946094976461546540))).map Grid.toRows)
private def box27758_4_gram3_run0 : Option (Grid 12) := box27758_4_gram3_run0Rows.map Grid.ofRows
private theorem box27758_4_gram3_run0_eq : (box27758_4_gram2_left.bind (run row27758Orientation.signs 11 0x70627091762060959165769465946094976461546540)) = box27758_4_gram3_run0 := by decide +kernel

private theorem box27758_4_gram3_run : box27758_4_gram2_left.bind (run row27758Orientation.signs 11 0x70627091762060959165769465946094976461546540) = box27758_4_gram3_run0 :=
  box27758_4_gram3_run0_eq

def box27758_4_gram3 : Tree 12 := .close 11 0x70627091762060959165769465946094976461546540
private theorem box27758_4_gram3_checked : box27758_4_gram3.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box27758_4_gram3_run (by decide +kernel)

private def box27758_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram2_right.bind (run row27758Orientation.signs 8 0x90719170974097107062769460949764))).map Grid.toRows)
private def box27758_4_gram4_run0 : Option (Grid 12) := box27758_4_gram4_run0Rows.map Grid.ofRows
private theorem box27758_4_gram4_run0_eq : (box27758_4_gram2_right.bind (run row27758Orientation.signs 8 0x90719170974097107062769460949764)) = box27758_4_gram4_run0 := by decide +kernel

private theorem box27758_4_gram4_run : box27758_4_gram2_right.bind (run row27758Orientation.signs 8 0x90719170974097107062769460949764) = box27758_4_gram4_run0 :=
  box27758_4_gram4_run0_eq

def box27758_4_gram4 : Tree 12 := .close 8 0x90719170974097107062769460949764
private theorem box27758_4_gram4_checked : box27758_4_gram4.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box27758_4_gram4_run (by decide +kernel)

def box27758_4_gram2 : Tree 12 := .split 15 0x705495407584859390537062954060949053954076946194905350919741 4 6 (-159850790940002) box27758_4_gram3 box27758_4_gram4
private theorem box27758_4_gram2_checked : box27758_4_gram2.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box27758_4_gram2_run box27758_4_gram2_left_eq box27758_4_gram2_right_eq box27758_4_gram3_checked box27758_4_gram4_checked

private theorem box27758_4_gram5_run : box27758_4_gram1_right.bind (run row27758Orientation.signs 0 0x0) = box27758_4_gram1_right :=
  run_from_zero row27758Orientation.signs 0 box27758_4_gram1_right

private def box27758_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram1_right 0 0 4 6 (-159850790940002) false).map Grid.toRows)
private def box27758_4_gram5_left : Option (Grid 12) := box27758_4_gram5_leftRows.map Grid.ofRows
private theorem box27758_4_gram5_left_eq : splitChild? row27758Orientation.signs box27758_4_gram1_right 0 0 4 6 (-159850790940002) false = box27758_4_gram5_left := by decide +kernel

private def box27758_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram1_right 0 0 4 6 (-159850790940002) true).map Grid.toRows)
private def box27758_4_gram5_right : Option (Grid 12) := box27758_4_gram5_rightRows.map Grid.ofRows
private theorem box27758_4_gram5_right_eq : splitChild? row27758Orientation.signs box27758_4_gram1_right 0 0 4 6 (-159850790940002) true = box27758_4_gram5_right := by decide +kernel

private def box27758_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram5_left.bind (run row27758Orientation.signs 6 0xb1a5a465a165769465946194))).map Grid.toRows)
private def box27758_4_gram6_run0 : Option (Grid 12) := box27758_4_gram6_run0Rows.map Grid.ofRows
private theorem box27758_4_gram6_run0_eq : (box27758_4_gram5_left.bind (run row27758Orientation.signs 6 0xb1a5a465a165769465946194)) = box27758_4_gram6_run0 := by decide +kernel

private theorem box27758_4_gram6_run : box27758_4_gram5_left.bind (run row27758Orientation.signs 6 0xb1a5a465a165769465946194) = box27758_4_gram6_run0 :=
  box27758_4_gram6_run0_eq

private def box27758_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram6_run0 0 0 1 9 (166230412370487) false).map Grid.toRows)
private def box27758_4_gram6_left : Option (Grid 12) := box27758_4_gram6_leftRows.map Grid.ofRows
private theorem box27758_4_gram6_left_eq : splitChild? row27758Orientation.signs box27758_4_gram6_run0 0 0 1 9 (166230412370487) false = box27758_4_gram6_left := by decide +kernel

private def box27758_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram6_run0 0 0 1 9 (166230412370487) true).map Grid.toRows)
private def box27758_4_gram6_right : Option (Grid 12) := box27758_4_gram6_rightRows.map Grid.ofRows
private theorem box27758_4_gram6_right_eq : splitChild? row27758Orientation.signs box27758_4_gram6_run0 0 0 1 9 (166230412370487) true = box27758_4_gram6_right := by decide +kernel

private def box27758_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram6_left.bind (run row27758Orientation.signs 13 0x85bab563b6715361a84185416395b1a465946194a18481939541))).map Grid.toRows)
private def box27758_4_gram7_run0 : Option (Grid 12) := box27758_4_gram7_run0Rows.map Grid.ofRows
private theorem box27758_4_gram7_run0_eq : (box27758_4_gram6_left.bind (run row27758Orientation.signs 13 0x85bab563b6715361a84185416395b1a465946194a18481939541)) = box27758_4_gram7_run0 := by decide +kernel

private theorem box27758_4_gram7_run : box27758_4_gram6_left.bind (run row27758Orientation.signs 13 0x85bab563b6715361a84185416395b1a465946194a18481939541) = box27758_4_gram7_run0 :=
  box27758_4_gram7_run0_eq

def box27758_4_gram7 : Tree 12 := .close 13 0x85bab563b6715361a84185416395b1a465946194a18481939541
private theorem box27758_4_gram7_checked : box27758_4_gram7.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box27758_4_gram7_run (by decide +kernel)

private def box27758_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram6_right.bind (run row27758Orientation.signs 32 0x85bab563b6718541534171406120b398b1a5b1a46094b984a184b563706243814081b67184906120b1a4609470814081a841874180318490a465a16565946194819380938043439195419031))).map Grid.toRows)
private def box27758_4_gram8_run0 : Option (Grid 12) := box27758_4_gram8_run0Rows.map Grid.ofRows
private theorem box27758_4_gram8_run0_eq : (box27758_4_gram6_right.bind (run row27758Orientation.signs 32 0x85bab563b6718541534171406120b398b1a5b1a46094b984a184b563706243814081b67184906120b1a4609470814081a841874180318490a465a16565946194819380938043439195419031)) = box27758_4_gram8_run0 := by decide +kernel

private def box27758_4_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram8_run0.bind (run row27758Orientation.signs 6 0x85bab563b671854153417140))).map Grid.toRows)
private def box27758_4_gram8_run32 : Option (Grid 12) := box27758_4_gram8_run32Rows.map Grid.ofRows
private theorem box27758_4_gram8_run32_eq : (box27758_4_gram8_run0.bind (run row27758Orientation.signs 6 0x85bab563b671854153417140)) = box27758_4_gram8_run32 := by decide +kernel

private theorem box27758_4_gram8_run : box27758_4_gram6_right.bind (run row27758Orientation.signs 38 0x85bab563b6718541534171406120b398b1a5b1a46094b984a184b563706243814081b67184906120b1a4609470814081a841874180318490a465a16565946194819380938043439195419031) = box27758_4_gram8_run32 :=
  run_from_eq row27758Orientation.signs 32 6 0x85bab563b6718541534171406120b398b1a5b1a46094b984a184b563706243814081b67184906120b1a4609470814081a841874180318490a465a16565946194819380938043439195419031 box27758_4_gram8_run0_eq (box27758_4_gram8_run32_eq)

def box27758_4_gram8 : Tree 12 := .close 38 0x85bab563b6718541534171406120b398b1a5b1a46094b984a184b563706243814081b67184906120b1a4609470814081a841874180318490a465a16565946194819380938043439195419031
private theorem box27758_4_gram8_checked : box27758_4_gram8.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box27758_4_gram8_run (by decide +kernel)

def box27758_4_gram6 : Tree 12 := .split 6 0xb1a5a465a165769465946194 1 9 (166230412370487) box27758_4_gram7 box27758_4_gram8
private theorem box27758_4_gram6_checked : box27758_4_gram6.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram5_left = true :=
  Tree.checkToFrom_split_eq box27758_4_gram6_run box27758_4_gram6_left_eq box27758_4_gram6_right_eq box27758_4_gram7_checked box27758_4_gram8_checked

private theorem box27758_4_gram9_run : box27758_4_gram5_right.bind (run row27758Orientation.signs 0 0x0) = box27758_4_gram5_right :=
  run_from_zero row27758Orientation.signs 0 box27758_4_gram5_right

private def box27758_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram5_right 0 0 1 9 (166230412370487) false).map Grid.toRows)
private def box27758_4_gram9_left : Option (Grid 12) := box27758_4_gram9_leftRows.map Grid.ofRows
private theorem box27758_4_gram9_left_eq : splitChild? row27758Orientation.signs box27758_4_gram5_right 0 0 1 9 (166230412370487) false = box27758_4_gram9_left := by decide +kernel

private def box27758_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram5_right 0 0 1 9 (166230412370487) true).map Grid.toRows)
private def box27758_4_gram9_right : Option (Grid 12) := box27758_4_gram9_rightRows.map Grid.ofRows
private theorem box27758_4_gram9_right_eq : splitChild? row27758Orientation.signs box27758_4_gram5_right 0 0 1 9 (166230412370487) true = box27758_4_gram9_right := by decide +kernel

private def box27758_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram9_left.bind (run row27758Orientation.signs 10 0x7081403143818741619481938043439180919031))).map Grid.toRows)
private def box27758_4_gram10_run0 : Option (Grid 12) := box27758_4_gram10_run0Rows.map Grid.ofRows
private theorem box27758_4_gram10_run0_eq : (box27758_4_gram9_left.bind (run row27758Orientation.signs 10 0x7081403143818741619481938043439180919031)) = box27758_4_gram10_run0 := by decide +kernel

private theorem box27758_4_gram10_run : box27758_4_gram9_left.bind (run row27758Orientation.signs 10 0x7081403143818741619481938043439180919031) = box27758_4_gram10_run0 :=
  box27758_4_gram10_run0_eq

private def box27758_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram10_run0 0 0 4 6 (-136958655073414) false).map Grid.toRows)
private def box27758_4_gram10_left : Option (Grid 12) := box27758_4_gram10_leftRows.map Grid.ofRows
private theorem box27758_4_gram10_left_eq : splitChild? row27758Orientation.signs box27758_4_gram10_run0 0 0 4 6 (-136958655073414) false = box27758_4_gram10_left := by decide +kernel

private def box27758_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram10_run0 0 0 4 6 (-136958655073414) true).map Grid.toRows)
private def box27758_4_gram10_right : Option (Grid 12) := box27758_4_gram10_rightRows.map Grid.ofRows
private theorem box27758_4_gram10_right_eq : splitChild? row27758Orientation.signs box27758_4_gram10_run0 0 0 4 6 (-136958655073414) true = box27758_4_gram10_right := by decide +kernel

private def box27758_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram10_left.bind (run row27758Orientation.signs 15 0x609460727081408180717190871097647062764176206194609460727641))).map Grid.toRows)
private def box27758_4_gram11_run0 : Option (Grid 12) := box27758_4_gram11_run0Rows.map Grid.ofRows
private theorem box27758_4_gram11_run0_eq : (box27758_4_gram10_left.bind (run row27758Orientation.signs 15 0x609460727081408180717190871097647062764176206194609460727641)) = box27758_4_gram11_run0 := by decide +kernel

private theorem box27758_4_gram11_run : box27758_4_gram10_left.bind (run row27758Orientation.signs 15 0x609460727081408180717190871097647062764176206194609460727641) = box27758_4_gram11_run0 :=
  box27758_4_gram11_run0_eq

def box27758_4_gram11 : Tree 12 := .close 15 0x609460727081408180717190871097647062764176206194609460727641
private theorem box27758_4_gram11_checked : box27758_4_gram11.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram10_left = true :=
  Tree.checkToFrom_close_eq box27758_4_gram11_run (by decide +kernel)

private def box27758_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram10_right.bind (run row27758Orientation.signs 2 0x70626094))).map Grid.toRows)
private def box27758_4_gram12_run0 : Option (Grid 12) := box27758_4_gram12_run0Rows.map Grid.ofRows
private theorem box27758_4_gram12_run0_eq : (box27758_4_gram10_right.bind (run row27758Orientation.signs 2 0x70626094)) = box27758_4_gram12_run0 := by decide +kernel

private theorem box27758_4_gram12_run : box27758_4_gram10_right.bind (run row27758Orientation.signs 2 0x70626094) = box27758_4_gram12_run0 :=
  box27758_4_gram12_run0_eq

private def box27758_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram12_run0 0 0 1 9 (146528087219142) false).map Grid.toRows)
private def box27758_4_gram12_left : Option (Grid 12) := box27758_4_gram12_leftRows.map Grid.ofRows
private theorem box27758_4_gram12_left_eq : splitChild? row27758Orientation.signs box27758_4_gram12_run0 0 0 1 9 (146528087219142) false = box27758_4_gram12_left := by decide +kernel

private def box27758_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram12_run0 0 0 1 9 (146528087219142) true).map Grid.toRows)
private def box27758_4_gram12_right : Option (Grid 12) := box27758_4_gram12_rightRows.map Grid.ofRows
private theorem box27758_4_gram12_right_eq : splitChild? row27758Orientation.signs box27758_4_gram12_run0 0 0 1 9 (146528087219142) true = box27758_4_gram12_right := by decide +kernel

private def box27758_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram12_left.bind (run row27758Orientation.signs 19 0x7641769061707620971097646072706270818741764180317620619460948193804343919031))).map Grid.toRows)
private def box27758_4_gram13_run0 : Option (Grid 12) := box27758_4_gram13_run0Rows.map Grid.ofRows
private theorem box27758_4_gram13_run0_eq : (box27758_4_gram12_left.bind (run row27758Orientation.signs 19 0x7641769061707620971097646072706270818741764180317620619460948193804343919031)) = box27758_4_gram13_run0 := by decide +kernel

private theorem box27758_4_gram13_run : box27758_4_gram12_left.bind (run row27758Orientation.signs 19 0x7641769061707620971097646072706270818741764180317620619460948193804343919031) = box27758_4_gram13_run0 :=
  box27758_4_gram13_run0_eq

def box27758_4_gram13 : Tree 12 := .close 19 0x7641769061707620971097646072706270818741764180317620619460948193804343919031
private theorem box27758_4_gram13_checked : box27758_4_gram13.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram12_left = true :=
  Tree.checkToFrom_close_eq box27758_4_gram13_run (by decide +kernel)

private def box27758_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram12_right.bind (run row27758Orientation.signs 32 0x80b7b0857064b054b5935081876150417621b980b480218085bab398b984b574b0838261b480b398a8957594b98497648253408152618541534176218490b480216076206094b0838643b07270814081803184906594619481938043439195419031))).map Grid.toRows)
private def box27758_4_gram14_run0 : Option (Grid 12) := box27758_4_gram14_run0Rows.map Grid.ofRows
private theorem box27758_4_gram14_run0_eq : (box27758_4_gram12_right.bind (run row27758Orientation.signs 32 0x80b7b0857064b054b5935081876150417621b980b480218085bab398b984b574b0838261b480b398a8957594b98497648253408152618541534176218490b480216076206094b0838643b07270814081803184906594619481938043439195419031)) = box27758_4_gram14_run0 := by decide +kernel

private def box27758_4_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram14_run0.bind (run row27758Orientation.signs 17 0x80b7b0857064b054b5935081876150417621b980b480218085bab398b984b574b083))).map Grid.toRows)
private def box27758_4_gram14_run32 : Option (Grid 12) := box27758_4_gram14_run32Rows.map Grid.ofRows
private theorem box27758_4_gram14_run32_eq : (box27758_4_gram14_run0.bind (run row27758Orientation.signs 17 0x80b7b0857064b054b5935081876150417621b980b480218085bab398b984b574b083)) = box27758_4_gram14_run32 := by decide +kernel

private theorem box27758_4_gram14_run : box27758_4_gram12_right.bind (run row27758Orientation.signs 49 0x80b7b0857064b054b5935081876150417621b980b480218085bab398b984b574b0838261b480b398a8957594b98497648253408152618541534176218490b480216076206094b0838643b07270814081803184906594619481938043439195419031) = box27758_4_gram14_run32 :=
  run_from_eq row27758Orientation.signs 32 17 0x80b7b0857064b054b5935081876150417621b980b480218085bab398b984b574b0838261b480b398a8957594b98497648253408152618541534176218490b480216076206094b0838643b07270814081803184906594619481938043439195419031 box27758_4_gram14_run0_eq (box27758_4_gram14_run32_eq)

def box27758_4_gram14 : Tree 12 := .close 49 0x80b7b0857064b054b5935081876150417621b980b480218085bab398b984b574b0838261b480b398a8957594b98497648253408152618541534176218490b480216076206094b0838643b07270814081803184906594619481938043439195419031
private theorem box27758_4_gram14_checked : box27758_4_gram14.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram12_right = true :=
  Tree.checkToFrom_close_eq box27758_4_gram14_run (by decide +kernel)

def box27758_4_gram12 : Tree 12 := .split 2 0x70626094 1 9 (146528087219142) box27758_4_gram13 box27758_4_gram14
private theorem box27758_4_gram12_checked : box27758_4_gram12.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram10_right = true :=
  Tree.checkToFrom_split_eq box27758_4_gram12_run box27758_4_gram12_left_eq box27758_4_gram12_right_eq box27758_4_gram13_checked box27758_4_gram14_checked

def box27758_4_gram10 : Tree 12 := .split 10 0x7081403143818741619481938043439180919031 4 6 (-136958655073414) box27758_4_gram11 box27758_4_gram12
private theorem box27758_4_gram10_checked : box27758_4_gram10.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram9_left = true :=
  Tree.checkToFrom_split_eq box27758_4_gram10_run box27758_4_gram10_left_eq box27758_4_gram10_right_eq box27758_4_gram11_checked box27758_4_gram12_checked

private def box27758_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram9_right.bind (run row27758Orientation.signs 13 0xb398b984b0725041849040818490708187418031819380919031))).map Grid.toRows)
private def box27758_4_gram15_run0 : Option (Grid 12) := box27758_4_gram15_run0Rows.map Grid.ofRows
private theorem box27758_4_gram15_run0_eq : (box27758_4_gram9_right.bind (run row27758Orientation.signs 13 0xb398b984b0725041849040818490708187418031819380919031)) = box27758_4_gram15_run0 := by decide +kernel

private theorem box27758_4_gram15_run : box27758_4_gram9_right.bind (run row27758Orientation.signs 13 0xb398b984b0725041849040818490708187418031819380919031) = box27758_4_gram15_run0 :=
  box27758_4_gram15_run0_eq

private def box27758_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram15_run0 0 0 4 6 (-136958655073414) false).map Grid.toRows)
private def box27758_4_gram15_left : Option (Grid 12) := box27758_4_gram15_leftRows.map Grid.ofRows
private theorem box27758_4_gram15_left_eq : splitChild? row27758Orientation.signs box27758_4_gram15_run0 0 0 4 6 (-136958655073414) false = box27758_4_gram15_left := by decide +kernel

private def box27758_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram15_run0 0 0 4 6 (-136958655073414) true).map Grid.toRows)
private def box27758_4_gram15_right : Option (Grid 12) := box27758_4_gram15_rightRows.map Grid.ofRows
private theorem box27758_4_gram15_right_eq : splitChild? row27758Orientation.signs box27758_4_gram15_run0 0 0 4 6 (-136958655073414) true = box27758_4_gram15_right := by decide +kernel

private def box27758_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram15_left.bind (run row27758Orientation.signs 32 0x8154845185bab5325361526132616541a821632121303210b287a1655274617442818761a26182613261823176212130321082713261213032103261218082b7759097408740823032109764706221606120a1657694659461946094))).map Grid.toRows)
private def box27758_4_gram16_run0 : Option (Grid 12) := box27758_4_gram16_run0Rows.map Grid.ofRows
private theorem box27758_4_gram16_run0_eq : (box27758_4_gram15_left.bind (run row27758Orientation.signs 32 0x8154845185bab5325361526132616541a821632121303210b287a1655274617442818761a26182613261823176212130321082713261213032103261218082b7759097408740823032109764706221606120a1657694659461946094)) = box27758_4_gram16_run0 := by decide +kernel

private def box27758_4_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram16_run0.bind (run row27758Orientation.signs 14 0x8154845185bab5325361526132616541a821632121303210b287a165))).map Grid.toRows)
private def box27758_4_gram16_run32 : Option (Grid 12) := box27758_4_gram16_run32Rows.map Grid.ofRows
private theorem box27758_4_gram16_run32_eq : (box27758_4_gram16_run0.bind (run row27758Orientation.signs 14 0x8154845185bab5325361526132616541a821632121303210b287a165)) = box27758_4_gram16_run32 := by decide +kernel

private theorem box27758_4_gram16_run : box27758_4_gram15_left.bind (run row27758Orientation.signs 46 0x8154845185bab5325361526132616541a821632121303210b287a1655274617442818761a26182613261823176212130321082713261213032103261218082b7759097408740823032109764706221606120a1657694659461946094) = box27758_4_gram16_run32 :=
  run_from_eq row27758Orientation.signs 32 14 0x8154845185bab5325361526132616541a821632121303210b287a1655274617442818761a26182613261823176212130321082713261213032103261218082b7759097408740823032109764706221606120a1657694659461946094 box27758_4_gram16_run0_eq (box27758_4_gram16_run32_eq)

def box27758_4_gram16 : Tree 12 := .close 46 0x8154845185bab5325361526132616541a821632121303210b287a1655274617442818761a26182613261823176212130321082713261213032103261218082b7759097408740823032109764706221606120a1657694659461946094
private theorem box27758_4_gram16_checked : box27758_4_gram16.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram15_left = true :=
  Tree.checkToFrom_close_eq box27758_4_gram16_run (by decide +kernel)

private theorem box27758_4_gram17_run : box27758_4_gram15_right.bind (run row27758Orientation.signs 0 0x0) = box27758_4_gram15_right :=
  run_from_zero row27758Orientation.signs 0 box27758_4_gram15_right

private def box27758_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram15_right 0 0 1 9 (185932737521832) false).map Grid.toRows)
private def box27758_4_gram17_left : Option (Grid 12) := box27758_4_gram17_leftRows.map Grid.ofRows
private theorem box27758_4_gram17_left_eq : splitChild? row27758Orientation.signs box27758_4_gram15_right 0 0 1 9 (185932737521832) false = box27758_4_gram17_left := by decide +kernel

private def box27758_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram15_right 0 0 1 9 (185932737521832) true).map Grid.toRows)
private def box27758_4_gram17_right : Option (Grid 12) := box27758_4_gram17_rightRows.map Grid.ofRows
private theorem box27758_4_gram17_right_eq : splitChild? row27758Orientation.signs box27758_4_gram15_right 0 0 1 9 (185932737521832) true = box27758_4_gram17_right := by decide +kernel

private def box27758_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram17_left.bind (run row27758Orientation.signs 32 0x42b7b28552845274b593428182717561826153417621b980b480218085bab398a895b984b584b08365434381827187618261854176218490b48086408230213076203210b398b984b083b07270814081326187418031849021606194609481938093439195419031))).map Grid.toRows)
private def box27758_4_gram18_run0 : Option (Grid 12) := box27758_4_gram18_run0Rows.map Grid.ofRows
private theorem box27758_4_gram18_run0_eq : (box27758_4_gram17_left.bind (run row27758Orientation.signs 32 0x42b7b28552845274b593428182717561826153417621b980b480218085bab398a895b984b584b08365434381827187618261854176218490b48086408230213076203210b398b984b083b07270814081326187418031849021606194609481938093439195419031)) = box27758_4_gram18_run0 := by decide +kernel

private def box27758_4_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram18_run0.bind (run row27758Orientation.signs 20 0x42b7b28552845274b593428182717561826153417621b980b480218085bab398a895b984b584b083))).map Grid.toRows)
private def box27758_4_gram18_run32 : Option (Grid 12) := box27758_4_gram18_run32Rows.map Grid.ofRows
private theorem box27758_4_gram18_run32_eq : (box27758_4_gram18_run0.bind (run row27758Orientation.signs 20 0x42b7b28552845274b593428182717561826153417621b980b480218085bab398a895b984b584b083)) = box27758_4_gram18_run32 := by decide +kernel

private theorem box27758_4_gram18_run : box27758_4_gram17_left.bind (run row27758Orientation.signs 52 0x42b7b28552845274b593428182717561826153417621b980b480218085bab398a895b984b584b08365434381827187618261854176218490b48086408230213076203210b398b984b083b07270814081326187418031849021606194609481938093439195419031) = box27758_4_gram18_run32 :=
  run_from_eq row27758Orientation.signs 32 20 0x42b7b28552845274b593428182717561826153417621b980b480218085bab398a895b984b584b08365434381827187618261854176218490b48086408230213076203210b398b984b083b07270814081326187418031849021606194609481938093439195419031 box27758_4_gram18_run0_eq (box27758_4_gram18_run32_eq)

def box27758_4_gram18 : Tree 12 := .close 52 0x42b7b28552845274b593428182717561826153417621b980b480218085bab398a895b984b584b08365434381827187618261854176218490b48086408230213076203210b398b984b083b07270814081326187418031849021606194609481938093439195419031
private theorem box27758_4_gram18_checked : box27758_4_gram18.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram17_left = true :=
  Tree.checkToFrom_close_eq box27758_4_gram18_run (by decide +kernel)

private def box27758_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram17_right.bind (run row27758Orientation.signs 31 0x845185bab5935341b980b398b984b083b072438170418490b480b398b984b0834081a84180318490b480a465a1656594619481938093b083439195419031))).map Grid.toRows)
private def box27758_4_gram19_run0 : Option (Grid 12) := box27758_4_gram19_run0Rows.map Grid.ofRows
private theorem box27758_4_gram19_run0_eq : (box27758_4_gram17_right.bind (run row27758Orientation.signs 31 0x845185bab5935341b980b398b984b083b072438170418490b480b398b984b0834081a84180318490b480a465a1656594619481938093b083439195419031)) = box27758_4_gram19_run0 := by decide +kernel

private theorem box27758_4_gram19_run : box27758_4_gram17_right.bind (run row27758Orientation.signs 31 0x845185bab5935341b980b398b984b083b072438170418490b480b398b984b0834081a84180318490b480a465a1656594619481938093b083439195419031) = box27758_4_gram19_run0 :=
  box27758_4_gram19_run0_eq

def box27758_4_gram19 : Tree 12 := .close 31 0x845185bab5935341b980b398b984b083b072438170418490b480b398b984b0834081a84180318490b480a465a1656594619481938093b083439195419031
private theorem box27758_4_gram19_checked : box27758_4_gram19.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram17_right = true :=
  Tree.checkToFrom_close_eq box27758_4_gram19_run (by decide +kernel)

def box27758_4_gram17 : Tree 12 := .split 0 0x0 1 9 (185932737521832) box27758_4_gram18 box27758_4_gram19
private theorem box27758_4_gram17_checked : box27758_4_gram17.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram15_right = true :=
  Tree.checkToFrom_split_eq box27758_4_gram17_run box27758_4_gram17_left_eq box27758_4_gram17_right_eq box27758_4_gram18_checked box27758_4_gram19_checked

def box27758_4_gram15 : Tree 12 := .split 13 0xb398b984b0725041849040818490708187418031819380919031 4 6 (-136958655073414) box27758_4_gram16 box27758_4_gram17
private theorem box27758_4_gram15_checked : box27758_4_gram15.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram9_right = true :=
  Tree.checkToFrom_split_eq box27758_4_gram15_run box27758_4_gram15_left_eq box27758_4_gram15_right_eq box27758_4_gram16_checked box27758_4_gram17_checked

def box27758_4_gram9 : Tree 12 := .split 0 0x0 1 9 (166230412370487) box27758_4_gram10 box27758_4_gram15
private theorem box27758_4_gram9_checked : box27758_4_gram9.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram5_right = true :=
  Tree.checkToFrom_split_eq box27758_4_gram9_run box27758_4_gram9_left_eq box27758_4_gram9_right_eq box27758_4_gram10_checked box27758_4_gram15_checked

def box27758_4_gram5 : Tree 12 := .split 0 0x0 4 6 (-159850790940002) box27758_4_gram6 box27758_4_gram9
private theorem box27758_4_gram5_checked : box27758_4_gram5.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box27758_4_gram5_run box27758_4_gram5_left_eq box27758_4_gram5_right_eq box27758_4_gram6_checked box27758_4_gram9_checked

def box27758_4_gram1 : Tree 12 := .split 0 0x0 1 9 (126825762067798) box27758_4_gram2 box27758_4_gram5
theorem box27758_4_gram1_checked : box27758_4_gram1.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box27758_4_gram1_run box27758_4_gram1_left_eq box27758_4_gram1_right_eq box27758_4_gram2_checked box27758_4_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
