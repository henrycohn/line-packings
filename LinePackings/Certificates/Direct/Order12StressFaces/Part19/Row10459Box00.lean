module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10459Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10459Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10459 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10459_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10459Pattern row10459Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box10459_0_start : Option (Grid 12) := box10459_0_startRows.map Grid.ofRows
private theorem box10459_0_start_eq : (some (angleStart row10459Pattern row10459Cuts (203787883138514, 204157319045446))) = box10459_0_start := by decide +kernel

private def box10459_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_0_start.bind (run row10459Orientation.signs 7 0xb0832130b3a842969276a0833270))).map Grid.toRows)
private def box10459_0_gram0_run0 : Option (Grid 12) := box10459_0_gram0_run0Rows.map Grid.ofRows
private theorem box10459_0_gram0_run0_eq : (box10459_0_start.bind (run row10459Orientation.signs 7 0xb0832130b3a842969276a0833270)) = box10459_0_gram0_run0 := by decide +kernel

private theorem box10459_0_gram0_run : box10459_0_start.bind (run row10459Orientation.signs 7 0xb0832130b3a842969276a0833270) = box10459_0_gram0_run0 :=
  box10459_0_gram0_run0_eq

private def box10459_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_0_gram0_run0 0 0 4 7 (-115302162273000) false).map Grid.toRows)
private def box10459_0_gram0_left : Option (Grid 12) := box10459_0_gram0_leftRows.map Grid.ofRows
private theorem box10459_0_gram0_left_eq : splitChild? row10459Orientation.signs box10459_0_gram0_run0 0 0 4 7 (-115302162273000) false = box10459_0_gram0_left := by decide +kernel

private def box10459_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_0_gram0_run0 0 0 4 7 (-115302162273000) true).map Grid.toRows)
private def box10459_0_gram0_right : Option (Grid 12) := box10459_0_gram0_rightRows.map Grid.ofRows
private theorem box10459_0_gram0_right_eq : splitChild? row10459Orientation.signs box10459_0_gram0_run0 0 0 4 7 (-115302162273000) true = box10459_0_gram0_right := by decide +kernel

private def box10459_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_0_gram0_left.bind (run row10459Orientation.signs 4 0x75a454a774a554a7))).map Grid.toRows)
private def box10459_0_gram1_run0 : Option (Grid 12) := box10459_0_gram1_run0Rows.map Grid.ofRows
private theorem box10459_0_gram1_run0_eq : (box10459_0_gram0_left.bind (run row10459Orientation.signs 4 0x75a454a774a554a7)) = box10459_0_gram1_run0 := by decide +kernel

private theorem box10459_0_gram1_run : box10459_0_gram0_left.bind (run row10459Orientation.signs 4 0x75a454a774a554a7) = box10459_0_gram1_run0 :=
  box10459_0_gram1_run0_eq

def box10459_0_gram1 : Tree 12 := .close 4 0x75a454a774a554a7
private theorem box10459_0_gram1_checked : box10459_0_gram1.checkToFrom row10459Orientation.signs (fun _ => false) box10459_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box10459_0_gram1_run (by decide +kernel)

private def box10459_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_0_gram0_right.bind (run row10459Orientation.signs 32 0xa041431054a7a1977495a97440314380431040314380431054a7749540314380431054a7749540314380431054a7749540314380431054a7749540314380431054a7749540314380))).map Grid.toRows)
private def box10459_0_gram2_run0 : Option (Grid 12) := box10459_0_gram2_run0Rows.map Grid.ofRows
private theorem box10459_0_gram2_run0_eq : (box10459_0_gram0_right.bind (run row10459Orientation.signs 32 0xa041431054a7a1977495a97440314380431040314380431054a7749540314380431054a7749540314380431054a7749540314380431054a7749540314380431054a7749540314380)) = box10459_0_gram2_run0 := by decide +kernel

private def box10459_0_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_0_gram2_run0.bind (run row10459Orientation.signs 4 0xa041431054a7a197))).map Grid.toRows)
private def box10459_0_gram2_run32 : Option (Grid 12) := box10459_0_gram2_run32Rows.map Grid.ofRows
private theorem box10459_0_gram2_run32_eq : (box10459_0_gram2_run0.bind (run row10459Orientation.signs 4 0xa041431054a7a197)) = box10459_0_gram2_run32 := by decide +kernel

private theorem box10459_0_gram2_run : box10459_0_gram0_right.bind (run row10459Orientation.signs 36 0xa041431054a7a1977495a97440314380431040314380431054a7749540314380431054a7749540314380431054a7749540314380431054a7749540314380431054a7749540314380) = box10459_0_gram2_run32 :=
  run_from_eq row10459Orientation.signs 32 4 0xa041431054a7a1977495a97440314380431040314380431054a7749540314380431054a7749540314380431054a7749540314380431054a7749540314380431054a7749540314380 box10459_0_gram2_run0_eq (box10459_0_gram2_run32_eq)

private def box10459_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_0_gram2_run32 0 0 3 4 (87560090829175) false).map Grid.toRows)
private def box10459_0_gram2_left : Option (Grid 12) := box10459_0_gram2_leftRows.map Grid.ofRows
private theorem box10459_0_gram2_left_eq : splitChild? row10459Orientation.signs box10459_0_gram2_run32 0 0 3 4 (87560090829175) false = box10459_0_gram2_left := by decide +kernel

private def box10459_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_0_gram2_run32 0 0 3 4 (87560090829175) true).map Grid.toRows)
private def box10459_0_gram2_right : Option (Grid 12) := box10459_0_gram2_rightRows.map Grid.ofRows
private theorem box10459_0_gram2_right_eq : splitChild? row10459Orientation.signs box10459_0_gram2_run32 0 0 3 4 (87560090829175) true = box10459_0_gram2_right := by decide +kernel

private def box10459_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_0_gram2_left.bind (run row10459Orientation.signs 8 0xb184b084a043a041b4a3a18381434031))).map Grid.toRows)
private def box10459_0_gram3_run0 : Option (Grid 12) := box10459_0_gram3_run0Rows.map Grid.ofRows
private theorem box10459_0_gram3_run0_eq : (box10459_0_gram2_left.bind (run row10459Orientation.signs 8 0xb184b084a043a041b4a3a18381434031)) = box10459_0_gram3_run0 := by decide +kernel

private theorem box10459_0_gram3_run : box10459_0_gram2_left.bind (run row10459Orientation.signs 8 0xb184b084a043a041b4a3a18381434031) = box10459_0_gram3_run0 :=
  box10459_0_gram3_run0_eq

private def box10459_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_0_gram3_run0 0 0 4 7 (-76158743274069) false).map Grid.toRows)
private def box10459_0_gram3_left : Option (Grid 12) := box10459_0_gram3_leftRows.map Grid.ofRows
private theorem box10459_0_gram3_left_eq : splitChild? row10459Orientation.signs box10459_0_gram3_run0 0 0 4 7 (-76158743274069) false = box10459_0_gram3_left := by decide +kernel

private def box10459_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_0_gram3_run0 0 0 4 7 (-76158743274069) true).map Grid.toRows)
private def box10459_0_gram3_right : Option (Grid 12) := box10459_0_gram3_rightRows.map Grid.ofRows
private theorem box10459_0_gram3_right_eq : splitChild? row10459Orientation.signs box10459_0_gram3_run0 0 0 4 7 (-76158743274069) true = box10459_0_gram3_right := by decide +kernel

private def box10459_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_0_gram3_left.bind (run row10459Orientation.signs 2 0x705454a7))).map Grid.toRows)
private def box10459_0_gram4_run0 : Option (Grid 12) := box10459_0_gram4_run0Rows.map Grid.ofRows
private theorem box10459_0_gram4_run0_eq : (box10459_0_gram3_left.bind (run row10459Orientation.signs 2 0x705454a7)) = box10459_0_gram4_run0 := by decide +kernel

private theorem box10459_0_gram4_run : box10459_0_gram3_left.bind (run row10459Orientation.signs 2 0x705454a7) = box10459_0_gram4_run0 :=
  box10459_0_gram4_run0_eq

private def box10459_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_0_gram4_run0 0 0 3 4 (64946820875052) false).map Grid.toRows)
private def box10459_0_gram4_left : Option (Grid 12) := box10459_0_gram4_leftRows.map Grid.ofRows
private theorem box10459_0_gram4_left_eq : splitChild? row10459Orientation.signs box10459_0_gram4_run0 0 0 3 4 (64946820875052) false = box10459_0_gram4_left := by decide +kernel

private def box10459_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_0_gram4_run0 0 0 3 4 (64946820875052) true).map Grid.toRows)
private def box10459_0_gram4_right : Option (Grid 12) := box10459_0_gram4_rightRows.map Grid.ofRows
private theorem box10459_0_gram4_right_eq : splitChild? row10459Orientation.signs box10459_0_gram4_run0 0 0 3 4 (64946820875052) true = box10459_0_gram4_right := by decide +kernel

private def box10459_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_0_gram4_left.bind (run row10459Orientation.signs 10 0x40b8b052b27121705074b4a37083408387437043))).map Grid.toRows)
private def box10459_0_gram5_run0 : Option (Grid 12) := box10459_0_gram5_run0Rows.map Grid.ofRows
private theorem box10459_0_gram5_run0_eq : (box10459_0_gram4_left.bind (run row10459Orientation.signs 10 0x40b8b052b27121705074b4a37083408387437043)) = box10459_0_gram5_run0 := by decide +kernel

private theorem box10459_0_gram5_run : box10459_0_gram4_left.bind (run row10459Orientation.signs 10 0x40b8b052b27121705074b4a37083408387437043) = box10459_0_gram5_run0 :=
  box10459_0_gram5_run0_eq

def box10459_0_gram5 : Tree 12 := .close 10 0x40b8b052b27121705074b4a37083408387437043
private theorem box10459_0_gram5_checked : box10459_0_gram5.checkToFrom row10459Orientation.signs (fun _ => false) box10459_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box10459_0_gram5_run (by decide +kernel)

private def box10459_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_0_gram4_right.bind (run row10459Orientation.signs 32 0xb084b0525042b4323241423142808240213042a582314231a2803240213082b542a5a2b3b2a3324042a5a2544231a2803240421082b5b271854082302130504332404210b1845374b4a3b7438143a04380434031))).map Grid.toRows)
private def box10459_0_gram6_run0 : Option (Grid 12) := box10459_0_gram6_run0Rows.map Grid.ofRows
private theorem box10459_0_gram6_run0_eq : (box10459_0_gram4_right.bind (run row10459Orientation.signs 32 0xb084b0525042b4323241423142808240213042a582314231a2803240213082b542a5a2b3b2a3324042a5a2544231a2803240421082b5b271854082302130504332404210b1845374b4a3b7438143a04380434031)) = box10459_0_gram6_run0 := by decide +kernel

private def box10459_0_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_0_gram6_run0.bind (run row10459Orientation.signs 10 0xb084b0525042b4323241423142808240213042a5))).map Grid.toRows)
private def box10459_0_gram6_run32 : Option (Grid 12) := box10459_0_gram6_run32Rows.map Grid.ofRows
private theorem box10459_0_gram6_run32_eq : (box10459_0_gram6_run0.bind (run row10459Orientation.signs 10 0xb084b0525042b4323241423142808240213042a5)) = box10459_0_gram6_run32 := by decide +kernel

private theorem box10459_0_gram6_run : box10459_0_gram4_right.bind (run row10459Orientation.signs 42 0xb084b0525042b4323241423142808240213042a582314231a2803240213082b542a5a2b3b2a3324042a5a2544231a2803240421082b5b271854082302130504332404210b1845374b4a3b7438143a04380434031) = box10459_0_gram6_run32 :=
  run_from_eq row10459Orientation.signs 32 10 0xb084b0525042b4323241423142808240213042a582314231a2803240213082b542a5a2b3b2a3324042a5a2544231a2803240421082b5b271854082302130504332404210b1845374b4a3b7438143a04380434031 box10459_0_gram6_run0_eq (box10459_0_gram6_run32_eq)

def box10459_0_gram6 : Tree 12 := .close 42 0xb084b0525042b4323241423142808240213042a582314231a2803240213082b542a5a2b3b2a3324042a5a2544231a2803240421082b5b271854082302130504332404210b1845374b4a3b7438143a04380434031
private theorem box10459_0_gram6_checked : box10459_0_gram6.checkToFrom row10459Orientation.signs (fun _ => false) box10459_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box10459_0_gram6_run (by decide +kernel)

def box10459_0_gram4 : Tree 12 := .split 2 0x705454a7 3 4 (64946820875052) box10459_0_gram5 box10459_0_gram6
private theorem box10459_0_gram4_checked : box10459_0_gram4.checkToFrom row10459Orientation.signs (fun _ => false) box10459_0_gram3_left = true :=
  Tree.checkToFrom_split_eq box10459_0_gram4_run box10459_0_gram4_left_eq box10459_0_gram4_right_eq box10459_0_gram5_checked box10459_0_gram6_checked

private def box10459_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_0_gram3_right.bind (run row10459Orientation.signs 12 0xa320a2103210a0b832b55374b052b2712170549750747043))).map Grid.toRows)
private def box10459_0_gram7_run0 : Option (Grid 12) := box10459_0_gram7_run0Rows.map Grid.ofRows
private theorem box10459_0_gram7_run0_eq : (box10459_0_gram3_right.bind (run row10459Orientation.signs 12 0xa320a2103210a0b832b55374b052b2712170549750747043)) = box10459_0_gram7_run0 := by decide +kernel

private theorem box10459_0_gram7_run : box10459_0_gram3_right.bind (run row10459Orientation.signs 12 0xa320a2103210a0b832b55374b052b2712170549750747043) = box10459_0_gram7_run0 :=
  box10459_0_gram7_run0_eq

def box10459_0_gram7 : Tree 12 := .close 12 0xa320a2103210a0b832b55374b052b2712170549750747043
private theorem box10459_0_gram7_checked : box10459_0_gram7.checkToFrom row10459Orientation.signs (fun _ => false) box10459_0_gram3_right = true :=
  Tree.checkToFrom_close_eq box10459_0_gram7_run (by decide +kernel)

def box10459_0_gram3 : Tree 12 := .split 8 0xb184b084a043a041b4a3a18381434031 4 7 (-76158743274069) box10459_0_gram4 box10459_0_gram7
private theorem box10459_0_gram3_checked : box10459_0_gram3.checkToFrom row10459Orientation.signs (fun _ => false) box10459_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box10459_0_gram3_run box10459_0_gram3_left_eq box10459_0_gram3_right_eq box10459_0_gram4_checked box10459_0_gram7_checked

private def box10459_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_0_gram2_right.bind (run row10459Orientation.signs 32 0x72b3b743b732b43274324231b72142808240324021304310b3a8b1a882b572a542a5b184a2b3b4a3b2a3a183a24381438043823142314031a84085403240823021304310b3a8a0438043504342314031a8403240213043104210539793a48143a043804340313270431070434031))).map Grid.toRows)
private def box10459_0_gram8_run0 : Option (Grid 12) := box10459_0_gram8_run0Rows.map Grid.ofRows
private theorem box10459_0_gram8_run0_eq : (box10459_0_gram2_right.bind (run row10459Orientation.signs 32 0x72b3b743b732b43274324231b72142808240324021304310b3a8b1a882b572a542a5b184a2b3b4a3b2a3a183a24381438043823142314031a84085403240823021304310b3a8a0438043504342314031a8403240213043104210539793a48143a043804340313270431070434031)) = box10459_0_gram8_run0 := by decide +kernel

private def box10459_0_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_0_gram8_run0.bind (run row10459Orientation.signs 23 0x72b3b743b732b43274324231b72142808240324021304310b3a8b1a882b572a542a5b184a2b3b4a3b2a3a183a243))).map Grid.toRows)
private def box10459_0_gram8_run32 : Option (Grid 12) := box10459_0_gram8_run32Rows.map Grid.ofRows
private theorem box10459_0_gram8_run32_eq : (box10459_0_gram8_run0.bind (run row10459Orientation.signs 23 0x72b3b743b732b43274324231b72142808240324021304310b3a8b1a882b572a542a5b184a2b3b4a3b2a3a183a243)) = box10459_0_gram8_run32 := by decide +kernel

private theorem box10459_0_gram8_run : box10459_0_gram2_right.bind (run row10459Orientation.signs 55 0x72b3b743b732b43274324231b72142808240324021304310b3a8b1a882b572a542a5b184a2b3b4a3b2a3a183a24381438043823142314031a84085403240823021304310b3a8a0438043504342314031a8403240213043104210539793a48143a043804340313270431070434031) = box10459_0_gram8_run32 :=
  run_from_eq row10459Orientation.signs 32 23 0x72b3b743b732b43274324231b72142808240324021304310b3a8b1a882b572a542a5b184a2b3b4a3b2a3a183a24381438043823142314031a84085403240823021304310b3a8a0438043504342314031a8403240213043104210539793a48143a043804340313270431070434031 box10459_0_gram8_run0_eq (box10459_0_gram8_run32_eq)

def box10459_0_gram8 : Tree 12 := .close 55 0x72b3b743b732b43274324231b72142808240324021304310b3a8b1a882b572a542a5b184a2b3b4a3b2a3a183a24381438043823142314031a84085403240823021304310b3a8a0438043504342314031a8403240213043104210539793a48143a043804340313270431070434031
private theorem box10459_0_gram8_checked : box10459_0_gram8.checkToFrom row10459Orientation.signs (fun _ => false) box10459_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box10459_0_gram8_run (by decide +kernel)

def box10459_0_gram2 : Tree 12 := .split 36 0xa041431054a7a1977495a97440314380431040314380431054a7749540314380431054a7749540314380431054a7749540314380431054a7749540314380431054a7749540314380 3 4 (87560090829175) box10459_0_gram3 box10459_0_gram8
private theorem box10459_0_gram2_checked : box10459_0_gram2.checkToFrom row10459Orientation.signs (fun _ => false) box10459_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box10459_0_gram2_run box10459_0_gram2_left_eq box10459_0_gram2_right_eq box10459_0_gram3_checked box10459_0_gram8_checked

def box10459_0_gram0 : Tree 12 := .split 7 0xb0832130b3a842969276a0833270 4 7 (-115302162273000) box10459_0_gram1 box10459_0_gram2
private theorem box10459_0_gram0_checked : box10459_0_gram0.checkToFrom row10459Orientation.signs (fun _ => false) box10459_0_start = true :=
  Tree.checkToFrom_split_eq box10459_0_gram0_run box10459_0_gram0_left_eq box10459_0_gram0_right_eq box10459_0_gram1_checked box10459_0_gram2_checked

def box10459_0 : CoherenceTree 12 := .box box10459_0_gram0

theorem box10459_0_checked : box10459_0.withAngles row10459Pattern row10459Orientation.signs row10459Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10459Pattern) (s := row10459Orientation.signs) (cuts := row10459Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box10459_0_gram0)
    box10459_0_start_eq box10459_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
