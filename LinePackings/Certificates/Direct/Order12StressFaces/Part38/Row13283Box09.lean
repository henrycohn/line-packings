module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part38.Row13283Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part38.Row13283Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13283 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13283_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13283Pattern row13283Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box13283_9_start : Option (Grid 12) := box13283_9_startRows.map Grid.ofRows
private theorem box13283_9_start_eq : (some (angleStart row13283Pattern row13283Cuts (207112806300908, 207482242207841))) = box13283_9_start := by decide +kernel

private def box13283_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_9_start.bind (run row13283Orientation.signs 18 0x6120605221303210506260522130321050622130321021303210213064b943a542859582))).map Grid.toRows)
private def box13283_9_gram0_run0 : Option (Grid 12) := box13283_9_gram0_run0Rows.map Grid.ofRows
private theorem box13283_9_gram0_run0_eq : (box13283_9_start.bind (run row13283Orientation.signs 18 0x6120605221303210506260522130321050622130321021303210213064b943a542859582)) = box13283_9_gram0_run0 := by decide +kernel

private theorem box13283_9_gram0_run : box13283_9_start.bind (run row13283Orientation.signs 18 0x6120605221303210506260522130321050622130321021303210213064b943a542859582) = box13283_9_gram0_run0 :=
  box13283_9_gram0_run0_eq

private def box13283_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_9_gram0_run0 0 0 4 5 (115399824534877) false).map Grid.toRows)
private def box13283_9_gram0_left : Option (Grid 12) := box13283_9_gram0_leftRows.map Grid.ofRows
private theorem box13283_9_gram0_left_eq : splitChild? row13283Orientation.signs box13283_9_gram0_run0 0 0 4 5 (115399824534877) false = box13283_9_gram0_left := by decide +kernel

private def box13283_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_9_gram0_run0 0 0 4 5 (115399824534877) true).map Grid.toRows)
private def box13283_9_gram0_right : Option (Grid 12) := box13283_9_gram0_rightRows.map Grid.ofRows
private theorem box13283_9_gram0_right_eq : splitChild? row13283Orientation.signs box13283_9_gram0_run0 0 0 4 5 (115399824534877) true = box13283_9_gram0_right := by decide +kernel

private theorem box13283_9_gram1_run : box13283_9_gram0_left.bind (run row13283Orientation.signs 0 0x0) = box13283_9_gram0_left :=
  run_from_zero row13283Orientation.signs 0 box13283_9_gram0_left

private def box13283_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_9_gram0_left 0 0 4 6 (-114872357371954) false).map Grid.toRows)
private def box13283_9_gram1_left : Option (Grid 12) := box13283_9_gram1_leftRows.map Grid.ofRows
private theorem box13283_9_gram1_left_eq : splitChild? row13283Orientation.signs box13283_9_gram0_left 0 0 4 6 (-114872357371954) false = box13283_9_gram1_left := by decide +kernel

private def box13283_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_9_gram0_left 0 0 4 6 (-114872357371954) true).map Grid.toRows)
private def box13283_9_gram1_right : Option (Grid 12) := box13283_9_gram1_rightRows.map Grid.ofRows
private theorem box13283_9_gram1_right_eq : splitChild? row13283Orientation.signs box13283_9_gram0_left 0 0 4 6 (-114872357371954) true = box13283_9_gram1_right := by decide +kernel

private def box13283_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_9_gram1_left.bind (run row13283Orientation.signs 4 0x4031437174b68654))).map Grid.toRows)
private def box13283_9_gram2_run0 : Option (Grid 12) := box13283_9_gram2_run0Rows.map Grid.ofRows
private theorem box13283_9_gram2_run0_eq : (box13283_9_gram1_left.bind (run row13283Orientation.signs 4 0x4031437174b68654)) = box13283_9_gram2_run0 := by decide +kernel

private theorem box13283_9_gram2_run : box13283_9_gram1_left.bind (run row13283Orientation.signs 4 0x4031437174b68654) = box13283_9_gram2_run0 :=
  box13283_9_gram2_run0_eq

private def box13283_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_9_gram2_run0 0 0 4 5 (69358615698395) false).map Grid.toRows)
private def box13283_9_gram2_left : Option (Grid 12) := box13283_9_gram2_leftRows.map Grid.ofRows
private theorem box13283_9_gram2_left_eq : splitChild? row13283Orientation.signs box13283_9_gram2_run0 0 0 4 5 (69358615698395) false = box13283_9_gram2_left := by decide +kernel

private def box13283_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_9_gram2_run0 0 0 4 5 (69358615698395) true).map Grid.toRows)
private def box13283_9_gram2_right : Option (Grid 12) := box13283_9_gram2_rightRows.map Grid.ofRows
private theorem box13283_9_gram2_right_eq : splitChild? row13283Orientation.signs box13283_9_gram2_run0 0 0 4 5 (69358615698395) true = box13283_9_gram2_right := by decide +kernel

private theorem box13283_9_gram3_run : box13283_9_gram2_left.bind (run row13283Orientation.signs 0 0x0) = box13283_9_gram2_left :=
  run_from_zero row13283Orientation.signs 0 box13283_9_gram2_left

private def box13283_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_9_gram2_left 0 0 4 6 (-160649832626974) false).map Grid.toRows)
private def box13283_9_gram3_left : Option (Grid 12) := box13283_9_gram3_leftRows.map Grid.ofRows
private theorem box13283_9_gram3_left_eq : splitChild? row13283Orientation.signs box13283_9_gram2_left 0 0 4 6 (-160649832626974) false = box13283_9_gram3_left := by decide +kernel

private def box13283_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_9_gram2_left 0 0 4 6 (-160649832626974) true).map Grid.toRows)
private def box13283_9_gram3_right : Option (Grid 12) := box13283_9_gram3_rightRows.map Grid.ofRows
private theorem box13283_9_gram3_right_eq : splitChild? row13283Orientation.signs box13283_9_gram2_left 0 0 4 6 (-160649832626974) true = box13283_9_gram3_right := by decide +kernel

private def box13283_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_9_gram3_left.bind (run row13283Orientation.signs 26 0x312021a66194a28432849184849242804285826561b4a8948694a854849243714031428043a7b1a774b6849682654265ba648654))).map Grid.toRows)
private def box13283_9_gram4_run0 : Option (Grid 12) := box13283_9_gram4_run0Rows.map Grid.ofRows
private theorem box13283_9_gram4_run0_eq : (box13283_9_gram3_left.bind (run row13283Orientation.signs 26 0x312021a66194a28432849184849242804285826561b4a8948694a854849243714031428043a7b1a774b6849682654265ba648654)) = box13283_9_gram4_run0 := by decide +kernel

private theorem box13283_9_gram4_run : box13283_9_gram3_left.bind (run row13283Orientation.signs 26 0x312021a66194a28432849184849242804285826561b4a8948694a854849243714031428043a7b1a774b6849682654265ba648654) = box13283_9_gram4_run0 :=
  box13283_9_gram4_run0_eq

def box13283_9_gram4 : Tree 12 := .close 26 0x312021a66194a28432849184849242804285826561b4a8948694a854849243714031428043a7b1a774b6849682654265ba648654
private theorem box13283_9_gram4_checked : box13283_9_gram4.checkToFrom row13283Orientation.signs (fun _ => false) box13283_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box13283_9_gram4_run (by decide +kernel)

private theorem box13283_9_gram5_run : box13283_9_gram3_right.bind (run row13283Orientation.signs 0 0x0) = box13283_9_gram3_right :=
  run_from_zero row13283Orientation.signs 0 box13283_9_gram3_right

private def box13283_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_9_gram3_right 0 0 4 5 (46338011280154) false).map Grid.toRows)
private def box13283_9_gram5_left : Option (Grid 12) := box13283_9_gram5_leftRows.map Grid.ofRows
private theorem box13283_9_gram5_left_eq : splitChild? row13283Orientation.signs box13283_9_gram3_right 0 0 4 5 (46338011280154) false = box13283_9_gram5_left := by decide +kernel

private def box13283_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_9_gram3_right 0 0 4 5 (46338011280154) true).map Grid.toRows)
private def box13283_9_gram5_right : Option (Grid 12) := box13283_9_gram5_rightRows.map Grid.ofRows
private theorem box13283_9_gram5_right_eq : splitChild? row13283Orientation.signs box13283_9_gram3_right 0 0 4 5 (46338011280154) true = box13283_9_gram5_right := by decide +kernel

private theorem box13283_9_gram6_run : box13283_9_gram5_left.bind (run row13283Orientation.signs 0 0x0) = box13283_9_gram5_left :=
  run_from_zero row13283Orientation.signs 0 box13283_9_gram5_left

private def box13283_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_9_gram5_left 0 0 4 6 (-137761094999464) false).map Grid.toRows)
private def box13283_9_gram6_left : Option (Grid 12) := box13283_9_gram6_leftRows.map Grid.ofRows
private theorem box13283_9_gram6_left_eq : splitChild? row13283Orientation.signs box13283_9_gram5_left 0 0 4 6 (-137761094999464) false = box13283_9_gram6_left := by decide +kernel

private def box13283_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_9_gram5_left 0 0 4 6 (-137761094999464) true).map Grid.toRows)
private def box13283_9_gram6_right : Option (Grid 12) := box13283_9_gram6_rightRows.map Grid.ofRows
private theorem box13283_9_gram6_right_eq : splitChild? row13283Orientation.signs box13283_9_gram5_left 0 0 4 6 (-137761094999464) true = box13283_9_gram6_right := by decide +kernel

private def box13283_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_9_gram6_left.bind (run row13283Orientation.signs 21 0x312021a63284a25484924280431042a661b46194a254408291bab1a742a6ba968496a2964265a9648654))).map Grid.toRows)
private def box13283_9_gram7_run0 : Option (Grid 12) := box13283_9_gram7_run0Rows.map Grid.ofRows
private theorem box13283_9_gram7_run0_eq : (box13283_9_gram6_left.bind (run row13283Orientation.signs 21 0x312021a63284a25484924280431042a661b46194a254408291bab1a742a6ba968496a2964265a9648654)) = box13283_9_gram7_run0 := by decide +kernel

private theorem box13283_9_gram7_run : box13283_9_gram6_left.bind (run row13283Orientation.signs 21 0x312021a63284a25484924280431042a661b46194a254408291bab1a742a6ba968496a2964265a9648654) = box13283_9_gram7_run0 :=
  box13283_9_gram7_run0_eq

def box13283_9_gram7 : Tree 12 := .close 21 0x312021a63284a25484924280431042a661b46194a254408291bab1a742a6ba968496a2964265a9648654
private theorem box13283_9_gram7_checked : box13283_9_gram7.checkToFrom row13283Orientation.signs (fun _ => false) box13283_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box13283_9_gram7_run (by decide +kernel)

private theorem box13283_9_gram8_run : box13283_9_gram6_right.bind (run row13283Orientation.signs 0 0x0) = box13283_9_gram6_right :=
  run_from_zero row13283Orientation.signs 0 box13283_9_gram6_right

private def box13283_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_9_gram6_right 0 0 4 5 (34827709071034) false).map Grid.toRows)
private def box13283_9_gram8_left : Option (Grid 12) := box13283_9_gram8_leftRows.map Grid.ofRows
private theorem box13283_9_gram8_left_eq : splitChild? row13283Orientation.signs box13283_9_gram6_right 0 0 4 5 (34827709071034) false = box13283_9_gram8_left := by decide +kernel

private def box13283_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_9_gram6_right 0 0 4 5 (34827709071034) true).map Grid.toRows)
private def box13283_9_gram8_right : Option (Grid 12) := box13283_9_gram8_rightRows.map Grid.ofRows
private theorem box13283_9_gram8_right_eq : splitChild? row13283Orientation.signs box13283_9_gram6_right 0 0 4 5 (34827709071034) true = box13283_9_gram8_right := by decide +kernel

private def box13283_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_9_gram8_left.bind (run row13283Orientation.signs 6 0x869486548492842084964265))).map Grid.toRows)
private def box13283_9_gram9_run0 : Option (Grid 12) := box13283_9_gram9_run0Rows.map Grid.ofRows
private theorem box13283_9_gram9_run0_eq : (box13283_9_gram8_left.bind (run row13283Orientation.signs 6 0x869486548492842084964265)) = box13283_9_gram9_run0 := by decide +kernel

private theorem box13283_9_gram9_run : box13283_9_gram8_left.bind (run row13283Orientation.signs 6 0x869486548492842084964265) = box13283_9_gram9_run0 :=
  box13283_9_gram9_run0_eq

def box13283_9_gram9 : Tree 12 := .close 6 0x869486548492842084964265
private theorem box13283_9_gram9_checked : box13283_9_gram9.checkToFrom row13283Orientation.signs (fun _ => false) box13283_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box13283_9_gram9_run (by decide +kernel)

private def box13283_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_9_gram8_right.bind (run row13283Orientation.signs 10 0x4082405280424280842042658492849642854265))).map Grid.toRows)
private def box13283_9_gram10_run0 : Option (Grid 12) := box13283_9_gram10_run0Rows.map Grid.ofRows
private theorem box13283_9_gram10_run0_eq : (box13283_9_gram8_right.bind (run row13283Orientation.signs 10 0x4082405280424280842042658492849642854265)) = box13283_9_gram10_run0 := by decide +kernel

private theorem box13283_9_gram10_run : box13283_9_gram8_right.bind (run row13283Orientation.signs 10 0x4082405280424280842042658492849642854265) = box13283_9_gram10_run0 :=
  box13283_9_gram10_run0_eq

def box13283_9_gram10 : Tree 12 := .close 10 0x4082405280424280842042658492849642854265
private theorem box13283_9_gram10_checked : box13283_9_gram10.checkToFrom row13283Orientation.signs (fun _ => false) box13283_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box13283_9_gram10_run (by decide +kernel)

def box13283_9_gram8 : Tree 12 := .split 0 0x0 4 5 (34827709071034) box13283_9_gram9 box13283_9_gram10
private theorem box13283_9_gram8_checked : box13283_9_gram8.checkToFrom row13283Orientation.signs (fun _ => false) box13283_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box13283_9_gram8_run box13283_9_gram8_left_eq box13283_9_gram8_right_eq box13283_9_gram9_checked box13283_9_gram10_checked

def box13283_9_gram6 : Tree 12 := .split 0 0x0 4 6 (-137761094999464) box13283_9_gram7 box13283_9_gram8
private theorem box13283_9_gram6_checked : box13283_9_gram6.checkToFrom row13283Orientation.signs (fun _ => false) box13283_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box13283_9_gram6_run box13283_9_gram6_left_eq box13283_9_gram6_right_eq box13283_9_gram7_checked box13283_9_gram8_checked

private def box13283_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_9_gram5_right.bind (run row13283Orientation.signs 3 0x428542658654))).map Grid.toRows)
private def box13283_9_gram11_run0 : Option (Grid 12) := box13283_9_gram11_run0Rows.map Grid.ofRows
private theorem box13283_9_gram11_run0_eq : (box13283_9_gram5_right.bind (run row13283Orientation.signs 3 0x428542658654)) = box13283_9_gram11_run0 := by decide +kernel

private theorem box13283_9_gram11_run : box13283_9_gram5_right.bind (run row13283Orientation.signs 3 0x428542658654) = box13283_9_gram11_run0 :=
  box13283_9_gram11_run0_eq

private def box13283_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_9_gram11_run0 0 0 4 6 (-137761094999464) false).map Grid.toRows)
private def box13283_9_gram11_left : Option (Grid 12) := box13283_9_gram11_leftRows.map Grid.ofRows
private theorem box13283_9_gram11_left_eq : splitChild? row13283Orientation.signs box13283_9_gram11_run0 0 0 4 6 (-137761094999464) false = box13283_9_gram11_left := by decide +kernel

private def box13283_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_9_gram11_run0 0 0 4 6 (-137761094999464) true).map Grid.toRows)
private def box13283_9_gram11_right : Option (Grid 12) := box13283_9_gram11_rightRows.map Grid.ofRows
private theorem box13283_9_gram11_right_eq : splitChild? row13283Orientation.signs box13283_9_gram11_run0 0 0 4 6 (-137761094999464) true = box13283_9_gram11_right := by decide +kernel

private def box13283_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_9_gram11_left.bind (run row13283Orientation.signs 19 0x8420421082658694219484924082428091bab1a742a6ba968496a295426595a4ba94a9648654))).map Grid.toRows)
private def box13283_9_gram12_run0 : Option (Grid 12) := box13283_9_gram12_run0Rows.map Grid.ofRows
private theorem box13283_9_gram12_run0_eq : (box13283_9_gram11_left.bind (run row13283Orientation.signs 19 0x8420421082658694219484924082428091bab1a742a6ba968496a295426595a4ba94a9648654)) = box13283_9_gram12_run0 := by decide +kernel

private theorem box13283_9_gram12_run : box13283_9_gram11_left.bind (run row13283Orientation.signs 19 0x8420421082658694219484924082428091bab1a742a6ba968496a295426595a4ba94a9648654) = box13283_9_gram12_run0 :=
  box13283_9_gram12_run0_eq

def box13283_9_gram12 : Tree 12 := .close 19 0x8420421082658694219484924082428091bab1a742a6ba968496a295426595a4ba94a9648654
private theorem box13283_9_gram12_checked : box13283_9_gram12.checkToFrom row13283Orientation.signs (fun _ => false) box13283_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box13283_9_gram12_run (by decide +kernel)

private def box13283_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_9_gram11_right.bind (run row13283Orientation.signs 11 0x32102194328491848492428043104031431040828496))).map Grid.toRows)
private def box13283_9_gram13_run0 : Option (Grid 12) := box13283_9_gram13_run0Rows.map Grid.ofRows
private theorem box13283_9_gram13_run0_eq : (box13283_9_gram11_right.bind (run row13283Orientation.signs 11 0x32102194328491848492428043104031431040828496)) = box13283_9_gram13_run0 := by decide +kernel

private theorem box13283_9_gram13_run : box13283_9_gram11_right.bind (run row13283Orientation.signs 11 0x32102194328491848492428043104031431040828496) = box13283_9_gram13_run0 :=
  box13283_9_gram13_run0_eq

def box13283_9_gram13 : Tree 12 := .close 11 0x32102194328491848492428043104031431040828496
private theorem box13283_9_gram13_checked : box13283_9_gram13.checkToFrom row13283Orientation.signs (fun _ => false) box13283_9_gram11_right = true :=
  Tree.checkToFrom_close_eq box13283_9_gram13_run (by decide +kernel)

def box13283_9_gram11 : Tree 12 := .split 3 0x428542658654 4 6 (-137761094999464) box13283_9_gram12 box13283_9_gram13
private theorem box13283_9_gram11_checked : box13283_9_gram11.checkToFrom row13283Orientation.signs (fun _ => false) box13283_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box13283_9_gram11_run box13283_9_gram11_left_eq box13283_9_gram11_right_eq box13283_9_gram12_checked box13283_9_gram13_checked

def box13283_9_gram5 : Tree 12 := .split 0 0x0 4 5 (46338011280154) box13283_9_gram6 box13283_9_gram11
private theorem box13283_9_gram5_checked : box13283_9_gram5.checkToFrom row13283Orientation.signs (fun _ => false) box13283_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box13283_9_gram5_run box13283_9_gram5_left_eq box13283_9_gram5_right_eq box13283_9_gram6_checked box13283_9_gram11_checked

def box13283_9_gram3 : Tree 12 := .split 0 0x0 4 6 (-160649832626974) box13283_9_gram4 box13283_9_gram5
private theorem box13283_9_gram3_checked : box13283_9_gram3.checkToFrom row13283Orientation.signs (fun _ => false) box13283_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box13283_9_gram3_run box13283_9_gram3_left_eq box13283_9_gram3_right_eq box13283_9_gram4_checked box13283_9_gram5_checked

private def box13283_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_9_gram2_right.bind (run row13283Orientation.signs 12 0x321021943284918484924280431040828492428584654265))).map Grid.toRows)
private def box13283_9_gram14_run0 : Option (Grid 12) := box13283_9_gram14_run0Rows.map Grid.ofRows
private theorem box13283_9_gram14_run0_eq : (box13283_9_gram2_right.bind (run row13283Orientation.signs 12 0x321021943284918484924280431040828492428584654265)) = box13283_9_gram14_run0 := by decide +kernel

private theorem box13283_9_gram14_run : box13283_9_gram2_right.bind (run row13283Orientation.signs 12 0x321021943284918484924280431040828492428584654265) = box13283_9_gram14_run0 :=
  box13283_9_gram14_run0_eq

def box13283_9_gram14 : Tree 12 := .close 12 0x321021943284918484924280431040828492428584654265
private theorem box13283_9_gram14_checked : box13283_9_gram14.checkToFrom row13283Orientation.signs (fun _ => false) box13283_9_gram2_right = true :=
  Tree.checkToFrom_close_eq box13283_9_gram14_run (by decide +kernel)

def box13283_9_gram2 : Tree 12 := .split 4 0x4031437174b68654 4 5 (69358615698395) box13283_9_gram3 box13283_9_gram14
private theorem box13283_9_gram2_checked : box13283_9_gram2.checkToFrom row13283Orientation.signs (fun _ => false) box13283_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box13283_9_gram2_run box13283_9_gram2_left_eq box13283_9_gram2_right_eq box13283_9_gram3_checked box13283_9_gram14_checked

private theorem box13283_9_gram15_run : box13283_9_gram1_right.bind (run row13283Orientation.signs 0 0x0) = box13283_9_gram1_right :=
  run_from_zero row13283Orientation.signs 0 box13283_9_gram1_right

private def box13283_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_9_gram1_right 0 0 4 5 (69358615698395) false).map Grid.toRows)
private def box13283_9_gram15_left : Option (Grid 12) := box13283_9_gram15_leftRows.map Grid.ofRows
private theorem box13283_9_gram15_left_eq : splitChild? row13283Orientation.signs box13283_9_gram1_right 0 0 4 5 (69358615698395) false = box13283_9_gram15_left := by decide +kernel

private def box13283_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_9_gram1_right 0 0 4 5 (69358615698395) true).map Grid.toRows)
private def box13283_9_gram15_right : Option (Grid 12) := box13283_9_gram15_rightRows.map Grid.ofRows
private theorem box13283_9_gram15_right_eq : splitChild? row13283Orientation.signs box13283_9_gram1_right 0 0 4 5 (69358615698395) true = box13283_9_gram15_right := by decide +kernel

private theorem box13283_9_gram16_run : box13283_9_gram15_left.bind (run row13283Orientation.signs 0 0x0) = box13283_9_gram15_left :=
  run_from_zero row13283Orientation.signs 0 box13283_9_gram15_left

private def box13283_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_9_gram15_left 0 0 4 6 (-69094882116934) false).map Grid.toRows)
private def box13283_9_gram16_left : Option (Grid 12) := box13283_9_gram16_leftRows.map Grid.ofRows
private theorem box13283_9_gram16_left_eq : splitChild? row13283Orientation.signs box13283_9_gram15_left 0 0 4 6 (-69094882116934) false = box13283_9_gram16_left := by decide +kernel

private def box13283_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_9_gram15_left 0 0 4 6 (-69094882116934) true).map Grid.toRows)
private def box13283_9_gram16_right : Option (Grid 12) := box13283_9_gram16_rightRows.map Grid.ofRows
private theorem box13283_9_gram16_right_eq : splitChild? row13283Orientation.signs box13283_9_gram15_left 0 0 4 6 (-69094882116934) true = box13283_9_gram16_right := by decide +kernel

private def box13283_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_9_gram16_left.bind (run row13283Orientation.signs 1 0xa964))).map Grid.toRows)
private def box13283_9_gram17_run0 : Option (Grid 12) := box13283_9_gram17_run0Rows.map Grid.ofRows
private theorem box13283_9_gram17_run0_eq : (box13283_9_gram16_left.bind (run row13283Orientation.signs 1 0xa964)) = box13283_9_gram17_run0 := by decide +kernel

private theorem box13283_9_gram17_run : box13283_9_gram16_left.bind (run row13283Orientation.signs 1 0xa964) = box13283_9_gram17_run0 :=
  box13283_9_gram17_run0_eq

private def box13283_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_9_gram17_run0 0 0 4 5 (46338011280154) false).map Grid.toRows)
private def box13283_9_gram17_left : Option (Grid 12) := box13283_9_gram17_leftRows.map Grid.ofRows
private theorem box13283_9_gram17_left_eq : splitChild? row13283Orientation.signs box13283_9_gram17_run0 0 0 4 5 (46338011280154) false = box13283_9_gram17_left := by decide +kernel

private def box13283_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_9_gram17_run0 0 0 4 5 (46338011280154) true).map Grid.toRows)
private def box13283_9_gram17_right : Option (Grid 12) := box13283_9_gram17_rightRows.map Grid.ofRows
private theorem box13283_9_gram17_right_eq : splitChild? row13283Orientation.signs box13283_9_gram17_run0 0 0 4 5 (46338011280154) true = box13283_9_gram17_right := by decide +kernel

private def box13283_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_9_gram17_left.bind (run row13283Orientation.signs 6 0x4031431040314052426595a4))).map Grid.toRows)
private def box13283_9_gram18_run0 : Option (Grid 12) := box13283_9_gram18_run0Rows.map Grid.ofRows
private theorem box13283_9_gram18_run0_eq : (box13283_9_gram17_left.bind (run row13283Orientation.signs 6 0x4031431040314052426595a4)) = box13283_9_gram18_run0 := by decide +kernel

private theorem box13283_9_gram18_run : box13283_9_gram17_left.bind (run row13283Orientation.signs 6 0x4031431040314052426595a4) = box13283_9_gram18_run0 :=
  box13283_9_gram18_run0_eq

private def box13283_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_9_gram18_run0 0 0 4 6 (-91983619744444) false).map Grid.toRows)
private def box13283_9_gram18_left : Option (Grid 12) := box13283_9_gram18_leftRows.map Grid.ofRows
private theorem box13283_9_gram18_left_eq : splitChild? row13283Orientation.signs box13283_9_gram18_run0 0 0 4 6 (-91983619744444) false = box13283_9_gram18_left := by decide +kernel

private def box13283_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_9_gram18_run0 0 0 4 6 (-91983619744444) true).map Grid.toRows)
private def box13283_9_gram18_right : Option (Grid 12) := box13283_9_gram18_rightRows.map Grid.ofRows
private theorem box13283_9_gram18_right_eq : splitChild? row13283Orientation.signs box13283_9_gram18_run0 0 0 4 6 (-91983619744444) true = box13283_9_gram18_right := by decide +kernel

private def box13283_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_9_gram18_left.bind (run row13283Orientation.signs 18 0x806460824082605240524280849682658694865484508496865450428420426540314310))).map Grid.toRows)
private def box13283_9_gram19_run0 : Option (Grid 12) := box13283_9_gram19_run0Rows.map Grid.ofRows
private theorem box13283_9_gram19_run0_eq : (box13283_9_gram18_left.bind (run row13283Orientation.signs 18 0x806460824082605240524280849682658694865484508496865450428420426540314310)) = box13283_9_gram19_run0 := by decide +kernel

private theorem box13283_9_gram19_run : box13283_9_gram18_left.bind (run row13283Orientation.signs 18 0x806460824082605240524280849682658694865484508496865450428420426540314310) = box13283_9_gram19_run0 :=
  box13283_9_gram19_run0_eq

def box13283_9_gram19 : Tree 12 := .close 18 0x806460824082605240524280849682658694865484508496865450428420426540314310
private theorem box13283_9_gram19_checked : box13283_9_gram19.checkToFrom row13283Orientation.signs (fun _ => false) box13283_9_gram18_left = true :=
  Tree.checkToFrom_close_eq box13283_9_gram19_run (by decide +kernel)

private def box13283_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_9_gram18_right.bind (run row13283Orientation.signs 18 0x904140314310908590659154906250626052405251425042426595646054504240314310))).map Grid.toRows)
private def box13283_9_gram20_run0 : Option (Grid 12) := box13283_9_gram20_run0Rows.map Grid.ofRows
private theorem box13283_9_gram20_run0_eq : (box13283_9_gram18_right.bind (run row13283Orientation.signs 18 0x904140314310908590659154906250626052405251425042426595646054504240314310)) = box13283_9_gram20_run0 := by decide +kernel

private theorem box13283_9_gram20_run : box13283_9_gram18_right.bind (run row13283Orientation.signs 18 0x904140314310908590659154906250626052405251425042426595646054504240314310) = box13283_9_gram20_run0 :=
  box13283_9_gram20_run0_eq

def box13283_9_gram20 : Tree 12 := .close 18 0x904140314310908590659154906250626052405251425042426595646054504240314310
private theorem box13283_9_gram20_checked : box13283_9_gram20.checkToFrom row13283Orientation.signs (fun _ => false) box13283_9_gram18_right = true :=
  Tree.checkToFrom_close_eq box13283_9_gram20_run (by decide +kernel)

def box13283_9_gram18 : Tree 12 := .split 6 0x4031431040314052426595a4 4 6 (-91983619744444) box13283_9_gram19 box13283_9_gram20
private theorem box13283_9_gram18_checked : box13283_9_gram18.checkToFrom row13283Orientation.signs (fun _ => false) box13283_9_gram17_left = true :=
  Tree.checkToFrom_split_eq box13283_9_gram18_run box13283_9_gram18_left_eq box13283_9_gram18_right_eq box13283_9_gram19_checked box13283_9_gram20_checked

private def box13283_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_9_gram17_right.bind (run row13283Orientation.signs 2 0x428551a4))).map Grid.toRows)
private def box13283_9_gram21_run0 : Option (Grid 12) := box13283_9_gram21_run0Rows.map Grid.ofRows
private theorem box13283_9_gram21_run0_eq : (box13283_9_gram17_right.bind (run row13283Orientation.signs 2 0x428551a4)) = box13283_9_gram21_run0 := by decide +kernel

private theorem box13283_9_gram21_run : box13283_9_gram17_right.bind (run row13283Orientation.signs 2 0x428551a4) = box13283_9_gram21_run0 :=
  box13283_9_gram21_run0_eq

private def box13283_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_9_gram21_run0 0 0 4 6 (-91983619744444) false).map Grid.toRows)
private def box13283_9_gram21_left : Option (Grid 12) := box13283_9_gram21_leftRows.map Grid.ofRows
private theorem box13283_9_gram21_left_eq : splitChild? row13283Orientation.signs box13283_9_gram21_run0 0 0 4 6 (-91983619744444) false = box13283_9_gram21_left := by decide +kernel

private def box13283_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_9_gram21_run0 0 0 4 6 (-91983619744444) true).map Grid.toRows)
private def box13283_9_gram21_right : Option (Grid 12) := box13283_9_gram21_rightRows.map Grid.ofRows
private theorem box13283_9_gram21_right_eq : splitChild? row13283Orientation.signs box13283_9_gram21_run0 0 0 4 6 (-91983619744444) true = box13283_9_gram21_right := by decide +kernel

private def box13283_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_9_gram21_left.bind (run row13283Orientation.signs 32 0x806586948654605250428432403143214280213032102165615451424031432142802130321021655164403143a5619491a6a5966194956491b495a4b15461545142a5968496426595a4a9648654))).map Grid.toRows)
private def box13283_9_gram22_run0 : Option (Grid 12) := box13283_9_gram22_run0Rows.map Grid.ofRows
private theorem box13283_9_gram22_run0_eq : (box13283_9_gram21_left.bind (run row13283Orientation.signs 32 0x806586948654605250428432403143214280213032102165615451424031432142802130321021655164403143a5619491a6a5966194956491b495a4b15461545142a5968496426595a4a9648654)) = box13283_9_gram22_run0 := by decide +kernel

private def box13283_9_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_9_gram22_run0.bind (run row13283Orientation.signs 7 0x8065869486546052504284324031))).map Grid.toRows)
private def box13283_9_gram22_run32 : Option (Grid 12) := box13283_9_gram22_run32Rows.map Grid.ofRows
private theorem box13283_9_gram22_run32_eq : (box13283_9_gram22_run0.bind (run row13283Orientation.signs 7 0x8065869486546052504284324031)) = box13283_9_gram22_run32 := by decide +kernel

private theorem box13283_9_gram22_run : box13283_9_gram21_left.bind (run row13283Orientation.signs 39 0x806586948654605250428432403143214280213032102165615451424031432142802130321021655164403143a5619491a6a5966194956491b495a4b15461545142a5968496426595a4a9648654) = box13283_9_gram22_run32 :=
  run_from_eq row13283Orientation.signs 32 7 0x806586948654605250428432403143214280213032102165615451424031432142802130321021655164403143a5619491a6a5966194956491b495a4b15461545142a5968496426595a4a9648654 box13283_9_gram22_run0_eq (box13283_9_gram22_run32_eq)

def box13283_9_gram22 : Tree 12 := .close 39 0x806586948654605250428432403143214280213032102165615451424031432142802130321021655164403143a5619491a6a5966194956491b495a4b15461545142a5968496426595a4a9648654
private theorem box13283_9_gram22_checked : box13283_9_gram22.checkToFrom row13283Orientation.signs (fun _ => false) box13283_9_gram21_left = true :=
  Tree.checkToFrom_close_eq box13283_9_gram22_run (by decide +kernel)

private def box13283_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_9_gram21_right.bind (run row13283Orientation.signs 20 0x54205098906560549062605250429041403143212130321095649154215440525142426595a4a964))).map Grid.toRows)
private def box13283_9_gram23_run0 : Option (Grid 12) := box13283_9_gram23_run0Rows.map Grid.ofRows
private theorem box13283_9_gram23_run0_eq : (box13283_9_gram21_right.bind (run row13283Orientation.signs 20 0x54205098906560549062605250429041403143212130321095649154215440525142426595a4a964)) = box13283_9_gram23_run0 := by decide +kernel

private theorem box13283_9_gram23_run : box13283_9_gram21_right.bind (run row13283Orientation.signs 20 0x54205098906560549062605250429041403143212130321095649154215440525142426595a4a964) = box13283_9_gram23_run0 :=
  box13283_9_gram23_run0_eq

def box13283_9_gram23 : Tree 12 := .close 20 0x54205098906560549062605250429041403143212130321095649154215440525142426595a4a964
private theorem box13283_9_gram23_checked : box13283_9_gram23.checkToFrom row13283Orientation.signs (fun _ => false) box13283_9_gram21_right = true :=
  Tree.checkToFrom_close_eq box13283_9_gram23_run (by decide +kernel)

def box13283_9_gram21 : Tree 12 := .split 2 0x428551a4 4 6 (-91983619744444) box13283_9_gram22 box13283_9_gram23
private theorem box13283_9_gram21_checked : box13283_9_gram21.checkToFrom row13283Orientation.signs (fun _ => false) box13283_9_gram17_right = true :=
  Tree.checkToFrom_split_eq box13283_9_gram21_run box13283_9_gram21_left_eq box13283_9_gram21_right_eq box13283_9_gram22_checked box13283_9_gram23_checked

def box13283_9_gram17 : Tree 12 := .split 1 0xa964 4 5 (46338011280154) box13283_9_gram18 box13283_9_gram21
private theorem box13283_9_gram17_checked : box13283_9_gram17.checkToFrom row13283Orientation.signs (fun _ => false) box13283_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box13283_9_gram17_run box13283_9_gram17_left_eq box13283_9_gram17_right_eq box13283_9_gram18_checked box13283_9_gram21_checked

private def box13283_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_9_gram16_right.bind (run row13283Orientation.signs 32 0x509880a590659564a064506460549043a89260525042a04190414031431064a942a9a59691b4b9a4ba64a9649564a264b164b154405251425042403164a942a94265a96464a9ba9695a461a4a964))).map Grid.toRows)
private def box13283_9_gram24_run0 : Option (Grid 12) := box13283_9_gram24_run0Rows.map Grid.ofRows
private theorem box13283_9_gram24_run0_eq : (box13283_9_gram16_right.bind (run row13283Orientation.signs 32 0x509880a590659564a064506460549043a89260525042a04190414031431064a942a9a59691b4b9a4ba64a9649564a264b164b154405251425042403164a942a94265a96464a9ba9695a461a4a964)) = box13283_9_gram24_run0 := by decide +kernel

private def box13283_9_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_9_gram24_run0.bind (run row13283Orientation.signs 7 0x509880a590659564a06450646054))).map Grid.toRows)
private def box13283_9_gram24_run32 : Option (Grid 12) := box13283_9_gram24_run32Rows.map Grid.ofRows
private theorem box13283_9_gram24_run32_eq : (box13283_9_gram24_run0.bind (run row13283Orientation.signs 7 0x509880a590659564a06450646054)) = box13283_9_gram24_run32 := by decide +kernel

private theorem box13283_9_gram24_run : box13283_9_gram16_right.bind (run row13283Orientation.signs 39 0x509880a590659564a064506460549043a89260525042a04190414031431064a942a9a59691b4b9a4ba64a9649564a264b164b154405251425042403164a942a94265a96464a9ba9695a461a4a964) = box13283_9_gram24_run32 :=
  run_from_eq row13283Orientation.signs 32 7 0x509880a590659564a064506460549043a89260525042a04190414031431064a942a9a59691b4b9a4ba64a9649564a264b164b154405251425042403164a942a94265a96464a9ba9695a461a4a964 box13283_9_gram24_run0_eq (box13283_9_gram24_run32_eq)

def box13283_9_gram24 : Tree 12 := .close 39 0x509880a590659564a064506460549043a89260525042a04190414031431064a942a9a59691b4b9a4ba64a9649564a264b164b154405251425042403164a942a94265a96464a9ba9695a461a4a964
private theorem box13283_9_gram24_checked : box13283_9_gram24.checkToFrom row13283Orientation.signs (fun _ => false) box13283_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box13283_9_gram24_run (by decide +kernel)

def box13283_9_gram16 : Tree 12 := .split 0 0x0 4 6 (-69094882116934) box13283_9_gram17 box13283_9_gram24
private theorem box13283_9_gram16_checked : box13283_9_gram16.checkToFrom row13283Orientation.signs (fun _ => false) box13283_9_gram15_left = true :=
  Tree.checkToFrom_split_eq box13283_9_gram16_run box13283_9_gram16_left_eq box13283_9_gram16_right_eq box13283_9_gram17_checked box13283_9_gram24_checked

private def box13283_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_9_gram15_right.bind (run row13283Orientation.signs 4 0x403143a5428551a4))).map Grid.toRows)
private def box13283_9_gram25_run0 : Option (Grid 12) := box13283_9_gram25_run0Rows.map Grid.ofRows
private theorem box13283_9_gram25_run0_eq : (box13283_9_gram15_right.bind (run row13283Orientation.signs 4 0x403143a5428551a4)) = box13283_9_gram25_run0 := by decide +kernel

private theorem box13283_9_gram25_run : box13283_9_gram15_right.bind (run row13283Orientation.signs 4 0x403143a5428551a4) = box13283_9_gram25_run0 :=
  box13283_9_gram25_run0_eq

private def box13283_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_9_gram25_run0 0 0 4 6 (-69094882116934) false).map Grid.toRows)
private def box13283_9_gram25_left : Option (Grid 12) := box13283_9_gram25_leftRows.map Grid.ofRows
private theorem box13283_9_gram25_left_eq : splitChild? row13283Orientation.signs box13283_9_gram25_run0 0 0 4 6 (-69094882116934) false = box13283_9_gram25_left := by decide +kernel

private def box13283_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_9_gram25_run0 0 0 4 6 (-69094882116934) true).map Grid.toRows)
private def box13283_9_gram25_right : Option (Grid 12) := box13283_9_gram25_rightRows.map Grid.ofRows
private theorem box13283_9_gram25_right_eq : splitChild? row13283Orientation.signs box13283_9_gram25_run0 0 0 4 6 (-69094882116934) true = box13283_9_gram25_right := by decide +kernel

private def box13283_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_9_gram25_left.bind (run row13283Orientation.signs 2 0xa9648654))).map Grid.toRows)
private def box13283_9_gram26_run0 : Option (Grid 12) := box13283_9_gram26_run0Rows.map Grid.ofRows
private theorem box13283_9_gram26_run0_eq : (box13283_9_gram25_left.bind (run row13283Orientation.signs 2 0xa9648654)) = box13283_9_gram26_run0 := by decide +kernel

private theorem box13283_9_gram26_run : box13283_9_gram25_left.bind (run row13283Orientation.signs 2 0xa9648654) = box13283_9_gram26_run0 :=
  box13283_9_gram26_run0_eq

private def box13283_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_9_gram26_run0 0 0 4 5 (92379220116636) false).map Grid.toRows)
private def box13283_9_gram26_left : Option (Grid 12) := box13283_9_gram26_leftRows.map Grid.ofRows
private theorem box13283_9_gram26_left_eq : splitChild? row13283Orientation.signs box13283_9_gram26_run0 0 0 4 5 (92379220116636) false = box13283_9_gram26_left := by decide +kernel

private def box13283_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_9_gram26_run0 0 0 4 5 (92379220116636) true).map Grid.toRows)
private def box13283_9_gram26_right : Option (Grid 12) := box13283_9_gram26_rightRows.map Grid.ofRows
private theorem box13283_9_gram26_right_eq : splitChild? row13283Orientation.signs box13283_9_gram26_run0 0 0 4 5 (92379220116636) true = box13283_9_gram26_right := by decide +kernel

private theorem box13283_9_gram27_run : box13283_9_gram26_left.bind (run row13283Orientation.signs 0 0x0) = box13283_9_gram26_left :=
  run_from_zero row13283Orientation.signs 0 box13283_9_gram26_left

private def box13283_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_9_gram26_left 0 0 4 6 (-91983619744444) false).map Grid.toRows)
private def box13283_9_gram27_left : Option (Grid 12) := box13283_9_gram27_leftRows.map Grid.ofRows
private theorem box13283_9_gram27_left_eq : splitChild? row13283Orientation.signs box13283_9_gram26_left 0 0 4 6 (-91983619744444) false = box13283_9_gram27_left := by decide +kernel

private def box13283_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_9_gram26_left 0 0 4 6 (-91983619744444) true).map Grid.toRows)
private def box13283_9_gram27_right : Option (Grid 12) := box13283_9_gram27_rightRows.map Grid.ofRows
private theorem box13283_9_gram27_right_eq : splitChild? row13283Orientation.signs box13283_9_gram26_left 0 0 4 6 (-91983619744444) true = box13283_9_gram27_right := by decide +kernel

private def box13283_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_9_gram27_left.bind (run row13283Orientation.signs 3 0xba968496a964))).map Grid.toRows)
private def box13283_9_gram28_run0 : Option (Grid 12) := box13283_9_gram28_run0Rows.map Grid.ofRows
private theorem box13283_9_gram28_run0_eq : (box13283_9_gram27_left.bind (run row13283Orientation.signs 3 0xba968496a964)) = box13283_9_gram28_run0 := by decide +kernel

private theorem box13283_9_gram28_run : box13283_9_gram27_left.bind (run row13283Orientation.signs 3 0xba968496a964) = box13283_9_gram28_run0 :=
  box13283_9_gram28_run0_eq

private def box13283_9_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_9_gram28_run0 0 0 4 5 (80868917907515) false).map Grid.toRows)
private def box13283_9_gram28_left : Option (Grid 12) := box13283_9_gram28_leftRows.map Grid.ofRows
private theorem box13283_9_gram28_left_eq : splitChild? row13283Orientation.signs box13283_9_gram28_run0 0 0 4 5 (80868917907515) false = box13283_9_gram28_left := by decide +kernel

private def box13283_9_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_9_gram28_run0 0 0 4 5 (80868917907515) true).map Grid.toRows)
private def box13283_9_gram28_right : Option (Grid 12) := box13283_9_gram28_rightRows.map Grid.ofRows
private theorem box13283_9_gram28_right_eq : splitChild? row13283Orientation.signs box13283_9_gram28_run0 0 0 4 5 (80868917907515) true = box13283_9_gram28_right := by decide +kernel

private def box13283_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_9_gram28_left.bind (run row13283Orientation.signs 8 0x80658694865460525042428084204265))).map Grid.toRows)
private def box13283_9_gram29_run0 : Option (Grid 12) := box13283_9_gram29_run0Rows.map Grid.ofRows
private theorem box13283_9_gram29_run0_eq : (box13283_9_gram28_left.bind (run row13283Orientation.signs 8 0x80658694865460525042428084204265)) = box13283_9_gram29_run0 := by decide +kernel

private theorem box13283_9_gram29_run : box13283_9_gram28_left.bind (run row13283Orientation.signs 8 0x80658694865460525042428084204265) = box13283_9_gram29_run0 :=
  box13283_9_gram29_run0_eq

def box13283_9_gram29 : Tree 12 := .close 8 0x80658694865460525042428084204265
private theorem box13283_9_gram29_checked : box13283_9_gram29.checkToFrom row13283Orientation.signs (fun _ => false) box13283_9_gram28_left = true :=
  Tree.checkToFrom_close_eq box13283_9_gram29_run (by decide +kernel)

private def box13283_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_9_gram28_right.bind (run row13283Orientation.signs 13 0x8420421021b9b254b15440825142849642854265b9a4ba548654))).map Grid.toRows)
private def box13283_9_gram30_run0 : Option (Grid 12) := box13283_9_gram30_run0Rows.map Grid.ofRows
private theorem box13283_9_gram30_run0_eq : (box13283_9_gram28_right.bind (run row13283Orientation.signs 13 0x8420421021b9b254b15440825142849642854265b9a4ba548654)) = box13283_9_gram30_run0 := by decide +kernel

private theorem box13283_9_gram30_run : box13283_9_gram28_right.bind (run row13283Orientation.signs 13 0x8420421021b9b254b15440825142849642854265b9a4ba548654) = box13283_9_gram30_run0 :=
  box13283_9_gram30_run0_eq

def box13283_9_gram30 : Tree 12 := .close 13 0x8420421021b9b254b15440825142849642854265b9a4ba548654
private theorem box13283_9_gram30_checked : box13283_9_gram30.checkToFrom row13283Orientation.signs (fun _ => false) box13283_9_gram28_right = true :=
  Tree.checkToFrom_close_eq box13283_9_gram30_run (by decide +kernel)

def box13283_9_gram28 : Tree 12 := .split 3 0xba968496a964 4 5 (80868917907515) box13283_9_gram29 box13283_9_gram30
private theorem box13283_9_gram28_checked : box13283_9_gram28.checkToFrom row13283Orientation.signs (fun _ => false) box13283_9_gram27_left = true :=
  Tree.checkToFrom_split_eq box13283_9_gram28_run box13283_9_gram28_left_eq box13283_9_gram28_right_eq box13283_9_gram29_checked box13283_9_gram30_checked

private def box13283_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_9_gram27_right.bind (run row13283Orientation.signs 29 0x21602130321060852165869461948654615260525142504284324251403143212130321091b4b9a4ba54b15421545142ba9684964265a964a564))).map Grid.toRows)
private def box13283_9_gram31_run0 : Option (Grid 12) := box13283_9_gram31_run0Rows.map Grid.ofRows
private theorem box13283_9_gram31_run0_eq : (box13283_9_gram27_right.bind (run row13283Orientation.signs 29 0x21602130321060852165869461948654615260525142504284324251403143212130321091b4b9a4ba54b15421545142ba9684964265a964a564)) = box13283_9_gram31_run0 := by decide +kernel

private theorem box13283_9_gram31_run : box13283_9_gram27_right.bind (run row13283Orientation.signs 29 0x21602130321060852165869461948654615260525142504284324251403143212130321091b4b9a4ba54b15421545142ba9684964265a964a564) = box13283_9_gram31_run0 :=
  box13283_9_gram31_run0_eq

def box13283_9_gram31 : Tree 12 := .close 29 0x21602130321060852165869461948654615260525142504284324251403143212130321091b4b9a4ba54b15421545142ba9684964265a964a564
private theorem box13283_9_gram31_checked : box13283_9_gram31.checkToFrom row13283Orientation.signs (fun _ => false) box13283_9_gram27_right = true :=
  Tree.checkToFrom_close_eq box13283_9_gram31_run (by decide +kernel)

def box13283_9_gram27 : Tree 12 := .split 0 0x0 4 6 (-91983619744444) box13283_9_gram28 box13283_9_gram31
private theorem box13283_9_gram27_checked : box13283_9_gram27.checkToFrom row13283Orientation.signs (fun _ => false) box13283_9_gram26_left = true :=
  Tree.checkToFrom_split_eq box13283_9_gram27_run box13283_9_gram27_left_eq box13283_9_gram27_right_eq box13283_9_gram28_checked box13283_9_gram31_checked

private def box13283_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_9_gram26_right.bind (run row13283Orientation.signs 6 0x5142a8964285426551a48654))).map Grid.toRows)
private def box13283_9_gram32_run0 : Option (Grid 12) := box13283_9_gram32_run0Rows.map Grid.ofRows
private theorem box13283_9_gram32_run0_eq : (box13283_9_gram26_right.bind (run row13283Orientation.signs 6 0x5142a8964285426551a48654)) = box13283_9_gram32_run0 := by decide +kernel

private theorem box13283_9_gram32_run : box13283_9_gram26_right.bind (run row13283Orientation.signs 6 0x5142a8964285426551a48654) = box13283_9_gram32_run0 :=
  box13283_9_gram32_run0_eq

private def box13283_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_9_gram32_run0 0 0 4 6 (-91983619744444) false).map Grid.toRows)
private def box13283_9_gram32_left : Option (Grid 12) := box13283_9_gram32_leftRows.map Grid.ofRows
private theorem box13283_9_gram32_left_eq : splitChild? row13283Orientation.signs box13283_9_gram32_run0 0 0 4 6 (-91983619744444) false = box13283_9_gram32_left := by decide +kernel

private def box13283_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_9_gram32_run0 0 0 4 6 (-91983619744444) true).map Grid.toRows)
private def box13283_9_gram32_right : Option (Grid 12) := box13283_9_gram32_rightRows.map Grid.ofRows
private theorem box13283_9_gram32_right_eq : splitChild? row13283Orientation.signs box13283_9_gram32_run0 0 0 4 6 (-91983619744444) true = box13283_9_gram32_right := by decide +kernel

private def box13283_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_9_gram32_left.bind (run row13283Orientation.signs 6 0x804242808420849642658654))).map Grid.toRows)
private def box13283_9_gram33_run0 : Option (Grid 12) := box13283_9_gram33_run0Rows.map Grid.ofRows
private theorem box13283_9_gram33_run0_eq : (box13283_9_gram32_left.bind (run row13283Orientation.signs 6 0x804242808420849642658654)) = box13283_9_gram33_run0 := by decide +kernel

private theorem box13283_9_gram33_run : box13283_9_gram32_left.bind (run row13283Orientation.signs 6 0x804242808420849642658654) = box13283_9_gram33_run0 :=
  box13283_9_gram33_run0_eq

def box13283_9_gram33 : Tree 12 := .close 6 0x804242808420849642658654
private theorem box13283_9_gram33_checked : box13283_9_gram33.checkToFrom row13283Orientation.signs (fun _ => false) box13283_9_gram32_left = true :=
  Tree.checkToFrom_close_eq box13283_9_gram33_run (by decide +kernel)

private def box13283_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_9_gram32_right.bind (run row13283Orientation.signs 3 0xba64ba96a964))).map Grid.toRows)
private def box13283_9_gram34_run0 : Option (Grid 12) := box13283_9_gram34_run0Rows.map Grid.ofRows
private theorem box13283_9_gram34_run0_eq : (box13283_9_gram32_right.bind (run row13283Orientation.signs 3 0xba64ba96a964)) = box13283_9_gram34_run0 := by decide +kernel

private theorem box13283_9_gram34_run : box13283_9_gram32_right.bind (run row13283Orientation.signs 3 0xba64ba96a964) = box13283_9_gram34_run0 :=
  box13283_9_gram34_run0_eq

private def box13283_9_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_9_gram34_run0 0 0 4 5 (103889522325756) false).map Grid.toRows)
private def box13283_9_gram34_left : Option (Grid 12) := box13283_9_gram34_leftRows.map Grid.ofRows
private theorem box13283_9_gram34_left_eq : splitChild? row13283Orientation.signs box13283_9_gram34_run0 0 0 4 5 (103889522325756) false = box13283_9_gram34_left := by decide +kernel

private def box13283_9_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_9_gram34_run0 0 0 4 5 (103889522325756) true).map Grid.toRows)
private def box13283_9_gram34_right : Option (Grid 12) := box13283_9_gram34_rightRows.map Grid.ofRows
private theorem box13283_9_gram34_right_eq : splitChild? row13283Orientation.signs box13283_9_gram34_run0 0 0 4 5 (103889522325756) true = box13283_9_gram34_right := by decide +kernel

private def box13283_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_9_gram34_left.bind (run row13283Orientation.signs 25 0x806586948043438240826052504284324031432142802130321021b9b1a784a5426591b4b9a4ba64ba54b654b254b1545142))).map Grid.toRows)
private def box13283_9_gram35_run0 : Option (Grid 12) := box13283_9_gram35_run0Rows.map Grid.ofRows
private theorem box13283_9_gram35_run0_eq : (box13283_9_gram34_left.bind (run row13283Orientation.signs 25 0x806586948043438240826052504284324031432142802130321021b9b1a784a5426591b4b9a4ba64ba54b654b254b1545142)) = box13283_9_gram35_run0 := by decide +kernel

private theorem box13283_9_gram35_run : box13283_9_gram34_left.bind (run row13283Orientation.signs 25 0x806586948043438240826052504284324031432142802130321021b9b1a784a5426591b4b9a4ba64ba54b654b254b1545142) = box13283_9_gram35_run0 :=
  box13283_9_gram35_run0_eq

def box13283_9_gram35 : Tree 12 := .close 25 0x806586948043438240826052504284324031432142802130321021b9b1a784a5426591b4b9a4ba64ba54b654b254b1545142
private theorem box13283_9_gram35_checked : box13283_9_gram35.checkToFrom row13283Orientation.signs (fun _ => false) box13283_9_gram34_left = true :=
  Tree.checkToFrom_close_eq box13283_9_gram35_run (by decide +kernel)

private def box13283_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_9_gram34_right.bind (run row13283Orientation.signs 20 0x80434382408280424031432142802130321021b9849642858265426591b4b9a4ba548654b254b154))).map Grid.toRows)
private def box13283_9_gram36_run0 : Option (Grid 12) := box13283_9_gram36_run0Rows.map Grid.ofRows
private theorem box13283_9_gram36_run0_eq : (box13283_9_gram34_right.bind (run row13283Orientation.signs 20 0x80434382408280424031432142802130321021b9849642858265426591b4b9a4ba548654b254b154)) = box13283_9_gram36_run0 := by decide +kernel

private theorem box13283_9_gram36_run : box13283_9_gram34_right.bind (run row13283Orientation.signs 20 0x80434382408280424031432142802130321021b9849642858265426591b4b9a4ba548654b254b154) = box13283_9_gram36_run0 :=
  box13283_9_gram36_run0_eq

def box13283_9_gram36 : Tree 12 := .close 20 0x80434382408280424031432142802130321021b9849642858265426591b4b9a4ba548654b254b154
private theorem box13283_9_gram36_checked : box13283_9_gram36.checkToFrom row13283Orientation.signs (fun _ => false) box13283_9_gram34_right = true :=
  Tree.checkToFrom_close_eq box13283_9_gram36_run (by decide +kernel)

def box13283_9_gram34 : Tree 12 := .split 3 0xba64ba96a964 4 5 (103889522325756) box13283_9_gram35 box13283_9_gram36
private theorem box13283_9_gram34_checked : box13283_9_gram34.checkToFrom row13283Orientation.signs (fun _ => false) box13283_9_gram32_right = true :=
  Tree.checkToFrom_split_eq box13283_9_gram34_run box13283_9_gram34_left_eq box13283_9_gram34_right_eq box13283_9_gram35_checked box13283_9_gram36_checked

def box13283_9_gram32 : Tree 12 := .split 6 0x5142a8964285426551a48654 4 6 (-91983619744444) box13283_9_gram33 box13283_9_gram34
private theorem box13283_9_gram32_checked : box13283_9_gram32.checkToFrom row13283Orientation.signs (fun _ => false) box13283_9_gram26_right = true :=
  Tree.checkToFrom_split_eq box13283_9_gram32_run box13283_9_gram32_left_eq box13283_9_gram32_right_eq box13283_9_gram33_checked box13283_9_gram34_checked

def box13283_9_gram26 : Tree 12 := .split 2 0xa9648654 4 5 (92379220116636) box13283_9_gram27 box13283_9_gram32
private theorem box13283_9_gram26_checked : box13283_9_gram26.checkToFrom row13283Orientation.signs (fun _ => false) box13283_9_gram25_left = true :=
  Tree.checkToFrom_split_eq box13283_9_gram26_run box13283_9_gram26_left_eq box13283_9_gram26_right_eq box13283_9_gram27_checked box13283_9_gram32_checked

private def box13283_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_9_gram25_right.bind (run row13283Orientation.signs 17 0x6152514221303210216551b461525142b1a74265ba6464a9a96464a9ba9661a4a964))).map Grid.toRows)
private def box13283_9_gram37_run0 : Option (Grid 12) := box13283_9_gram37_run0Rows.map Grid.ofRows
private theorem box13283_9_gram37_run0_eq : (box13283_9_gram25_right.bind (run row13283Orientation.signs 17 0x6152514221303210216551b461525142b1a74265ba6464a9a96464a9ba9661a4a964)) = box13283_9_gram37_run0 := by decide +kernel

private theorem box13283_9_gram37_run : box13283_9_gram25_right.bind (run row13283Orientation.signs 17 0x6152514221303210216551b461525142b1a74265ba6464a9a96464a9ba9661a4a964) = box13283_9_gram37_run0 :=
  box13283_9_gram37_run0_eq

def box13283_9_gram37 : Tree 12 := .close 17 0x6152514221303210216551b461525142b1a74265ba6464a9a96464a9ba9661a4a964
private theorem box13283_9_gram37_checked : box13283_9_gram37.checkToFrom row13283Orientation.signs (fun _ => false) box13283_9_gram25_right = true :=
  Tree.checkToFrom_close_eq box13283_9_gram37_run (by decide +kernel)

def box13283_9_gram25 : Tree 12 := .split 4 0x403143a5428551a4 4 6 (-69094882116934) box13283_9_gram26 box13283_9_gram37
private theorem box13283_9_gram25_checked : box13283_9_gram25.checkToFrom row13283Orientation.signs (fun _ => false) box13283_9_gram15_right = true :=
  Tree.checkToFrom_split_eq box13283_9_gram25_run box13283_9_gram25_left_eq box13283_9_gram25_right_eq box13283_9_gram26_checked box13283_9_gram37_checked

def box13283_9_gram15 : Tree 12 := .split 0 0x0 4 5 (69358615698395) box13283_9_gram16 box13283_9_gram25
private theorem box13283_9_gram15_checked : box13283_9_gram15.checkToFrom row13283Orientation.signs (fun _ => false) box13283_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box13283_9_gram15_run box13283_9_gram15_left_eq box13283_9_gram15_right_eq box13283_9_gram16_checked box13283_9_gram25_checked

def box13283_9_gram1 : Tree 12 := .split 0 0x0 4 6 (-114872357371954) box13283_9_gram2 box13283_9_gram15
private theorem box13283_9_gram1_checked : box13283_9_gram1.checkToFrom row13283Orientation.signs (fun _ => false) box13283_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box13283_9_gram1_run box13283_9_gram1_left_eq box13283_9_gram1_right_eq box13283_9_gram2_checked box13283_9_gram15_checked

private def box13283_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_9_gram0_right.bind (run row13283Orientation.signs 23 0xa5212130321021a5514242a1a241213032102154428042a884a5403154a8a298a89643a5428551a4a954a8548654))).map Grid.toRows)
private def box13283_9_gram38_run0 : Option (Grid 12) := box13283_9_gram38_run0Rows.map Grid.ofRows
private theorem box13283_9_gram38_run0_eq : (box13283_9_gram0_right.bind (run row13283Orientation.signs 23 0xa5212130321021a5514242a1a241213032102154428042a884a5403154a8a298a89643a5428551a4a954a8548654)) = box13283_9_gram38_run0 := by decide +kernel

private theorem box13283_9_gram38_run : box13283_9_gram0_right.bind (run row13283Orientation.signs 23 0xa5212130321021a5514242a1a241213032102154428042a884a5403154a8a298a89643a5428551a4a954a8548654) = box13283_9_gram38_run0 :=
  box13283_9_gram38_run0_eq

def box13283_9_gram38 : Tree 12 := .close 23 0xa5212130321021a5514242a1a241213032102154428042a884a5403154a8a298a89643a5428551a4a954a8548654
private theorem box13283_9_gram38_checked : box13283_9_gram38.checkToFrom row13283Orientation.signs (fun _ => false) box13283_9_gram0_right = true :=
  Tree.checkToFrom_close_eq box13283_9_gram38_run (by decide +kernel)

def box13283_9_gram0 : Tree 12 := .split 18 0x6120605221303210506260522130321050622130321021303210213064b943a542859582 4 5 (115399824534877) box13283_9_gram1 box13283_9_gram38
private theorem box13283_9_gram0_checked : box13283_9_gram0.checkToFrom row13283Orientation.signs (fun _ => false) box13283_9_start = true :=
  Tree.checkToFrom_split_eq box13283_9_gram0_run box13283_9_gram0_left_eq box13283_9_gram0_right_eq box13283_9_gram1_checked box13283_9_gram38_checked

def box13283_9 : CoherenceTree 12 := .box box13283_9_gram0

theorem box13283_9_checked : box13283_9.withAngles row13283Pattern row13283Orientation.signs row13283Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13283Pattern) (s := row13283Orientation.signs) (cuts := row13283Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box13283_9_gram0)
    box13283_9_start_eq box13283_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
