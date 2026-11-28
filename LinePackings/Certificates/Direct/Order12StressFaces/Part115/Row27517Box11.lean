module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27517Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27517Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27517 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27517_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27517Pattern row27517Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box27517_11_start : Option (Grid 12) := box27517_11_startRows.map Grid.ofRows
private theorem box27517_11_start_eq : (some (angleStart row27517Pattern row27517Cuts (208590549928640, 208959985835573))) = box27517_11_start := by decide +kernel

private def box27517_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_11_start.bind (run row27517Orientation.signs 6 0xb39798539153b26152618641))).map Grid.toRows)
private def box27517_11_gram0_run0 : Option (Grid 12) := box27517_11_gram0_run0Rows.map Grid.ofRows
private theorem box27517_11_gram0_run0_eq : (box27517_11_start.bind (run row27517Orientation.signs 6 0xb39798539153b26152618641)) = box27517_11_gram0_run0 := by decide +kernel

private theorem box27517_11_gram0_run : box27517_11_start.bind (run row27517Orientation.signs 6 0xb39798539153b26152618641) = box27517_11_gram0_run0 :=
  box27517_11_gram0_run0_eq

private def box27517_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_11_gram0_run0 0 0 4 10 (115808682528918) false).map Grid.toRows)
private def box27517_11_gram0_left : Option (Grid 12) := box27517_11_gram0_leftRows.map Grid.ofRows
private theorem box27517_11_gram0_left_eq : splitChild? row27517Orientation.signs box27517_11_gram0_run0 0 0 4 10 (115808682528918) false = box27517_11_gram0_left := by decide +kernel

private def box27517_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_11_gram0_run0 0 0 4 10 (115808682528918) true).map Grid.toRows)
private def box27517_11_gram0_right : Option (Grid 12) := box27517_11_gram0_rightRows.map Grid.ofRows
private theorem box27517_11_gram0_right_eq : splitChild? row27517Orientation.signs box27517_11_gram0_run0 0 0 4 10 (115808682528918) true = box27517_11_gram0_right := by decide +kernel

private theorem box27517_11_gram1_run : box27517_11_gram0_left.bind (run row27517Orientation.signs 0 0x0) = box27517_11_gram0_left :=
  run_from_zero row27517Orientation.signs 0 box27517_11_gram0_left

private def box27517_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_11_gram0_left 0 0 4 11 (-96504825170417) false).map Grid.toRows)
private def box27517_11_gram1_left : Option (Grid 12) := box27517_11_gram1_leftRows.map Grid.ofRows
private theorem box27517_11_gram1_left_eq : splitChild? row27517Orientation.signs box27517_11_gram0_left 0 0 4 11 (-96504825170417) false = box27517_11_gram1_left := by decide +kernel

private def box27517_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_11_gram0_left 0 0 4 11 (-96504825170417) true).map Grid.toRows)
private def box27517_11_gram1_right : Option (Grid 12) := box27517_11_gram1_rightRows.map Grid.ofRows
private theorem box27517_11_gram1_right_eq : splitChild? row27517Orientation.signs box27517_11_gram0_left 0 0 4 11 (-96504825170417) true = box27517_11_gram1_right := by decide +kernel

private def box27517_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_11_gram1_left.bind (run row27517Orientation.signs 10 0x403196b471b443b1b431543143b942b6a1b5b184))).map Grid.toRows)
private def box27517_11_gram2_run0 : Option (Grid 12) := box27517_11_gram2_run0Rows.map Grid.ofRows
private theorem box27517_11_gram2_run0_eq : (box27517_11_gram1_left.bind (run row27517Orientation.signs 10 0x403196b471b443b1b431543143b942b6a1b5b184)) = box27517_11_gram2_run0 := by decide +kernel

private theorem box27517_11_gram2_run : box27517_11_gram1_left.bind (run row27517Orientation.signs 10 0x403196b471b443b1b431543143b942b6a1b5b184) = box27517_11_gram2_run0 :=
  box27517_11_gram2_run0_eq

private def box27517_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_11_gram2_run0 0 0 4 10 (73746222335493) false).map Grid.toRows)
private def box27517_11_gram2_left : Option (Grid 12) := box27517_11_gram2_leftRows.map Grid.ofRows
private theorem box27517_11_gram2_left_eq : splitChild? row27517Orientation.signs box27517_11_gram2_run0 0 0 4 10 (73746222335493) false = box27517_11_gram2_left := by decide +kernel

private def box27517_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_11_gram2_run0 0 0 4 10 (73746222335493) true).map Grid.toRows)
private def box27517_11_gram2_right : Option (Grid 12) := box27517_11_gram2_rightRows.map Grid.ofRows
private theorem box27517_11_gram2_right_eq : splitChild? row27517Orientation.signs box27517_11_gram2_run0 0 0 4 10 (73746222335493) true = box27517_11_gram2_right := by decide +kernel

private def box27517_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_11_gram2_left.bind (run row27517Orientation.signs 28 0x42b6b2a12130a1b5b1a5329552a492649253a1b2b1a2321052baa287a1b582a452a4a274b1742174b2647162764253419240214054ba42a7))).map Grid.toRows)
private def box27517_11_gram3_run0 : Option (Grid 12) := box27517_11_gram3_run0Rows.map Grid.ofRows
private theorem box27517_11_gram3_run0_eq : (box27517_11_gram2_left.bind (run row27517Orientation.signs 28 0x42b6b2a12130a1b5b1a5329552a492649253a1b2b1a2321052baa287a1b582a452a4a274b1742174b2647162764253419240214054ba42a7)) = box27517_11_gram3_run0 := by decide +kernel

private theorem box27517_11_gram3_run : box27517_11_gram2_left.bind (run row27517Orientation.signs 28 0x42b6b2a12130a1b5b1a5329552a492649253a1b2b1a2321052baa287a1b582a452a4a274b1742174b2647162764253419240214054ba42a7) = box27517_11_gram3_run0 :=
  box27517_11_gram3_run0_eq

def box27517_11_gram3 : Tree 12 := .close 28 0x42b6b2a12130a1b5b1a5329552a492649253a1b2b1a2321052baa287a1b582a452a4a274b1742174b2647162764253419240214054ba42a7
private theorem box27517_11_gram3_checked : box27517_11_gram3.checkToFrom row27517Orientation.signs (fun _ => false) box27517_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box27517_11_gram3_run (by decide +kernel)

private def box27517_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_11_gram2_right.bind (run row27517Orientation.signs 29 0x40b6b0946094b064906460a2a6b1b4a1a05150314031a1b5b1a5438596b461b485a4b0a46094a4b1b4a1a0515341504154ba84a7a1b5b1a5a1b4))).map Grid.toRows)
private def box27517_11_gram4_run0 : Option (Grid 12) := box27517_11_gram4_run0Rows.map Grid.ofRows
private theorem box27517_11_gram4_run0_eq : (box27517_11_gram2_right.bind (run row27517Orientation.signs 29 0x40b6b0946094b064906460a2a6b1b4a1a05150314031a1b5b1a5438596b461b485a4b0a46094a4b1b4a1a0515341504154ba84a7a1b5b1a5a1b4)) = box27517_11_gram4_run0 := by decide +kernel

private theorem box27517_11_gram4_run : box27517_11_gram2_right.bind (run row27517Orientation.signs 29 0x40b6b0946094b064906460a2a6b1b4a1a05150314031a1b5b1a5438596b461b485a4b0a46094a4b1b4a1a0515341504154ba84a7a1b5b1a5a1b4) = box27517_11_gram4_run0 :=
  box27517_11_gram4_run0_eq

def box27517_11_gram4 : Tree 12 := .close 29 0x40b6b0946094b064906460a2a6b1b4a1a05150314031a1b5b1a5438596b461b485a4b0a46094a4b1b4a1a0515341504154ba84a7a1b5b1a5a1b4
private theorem box27517_11_gram4_checked : box27517_11_gram4.checkToFrom row27517Orientation.signs (fun _ => false) box27517_11_gram2_right = true :=
  Tree.checkToFrom_close_eq box27517_11_gram4_run (by decide +kernel)

def box27517_11_gram2 : Tree 12 := .split 10 0x403196b471b443b1b431543143b942b6a1b5b184 4 10 (73746222335493) box27517_11_gram3 box27517_11_gram4
private theorem box27517_11_gram2_checked : box27517_11_gram2.checkToFrom row27517Orientation.signs (fun _ => false) box27517_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box27517_11_gram2_run box27517_11_gram2_left_eq box27517_11_gram2_right_eq box27517_11_gram3_checked box27517_11_gram4_checked

private def box27517_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_11_gram1_right.bind (run row27517Orientation.signs 2 0xb06196b4))).map Grid.toRows)
private def box27517_11_gram5_run0 : Option (Grid 12) := box27517_11_gram5_run0Rows.map Grid.ofRows
private theorem box27517_11_gram5_run0_eq : (box27517_11_gram1_right.bind (run row27517Orientation.signs 2 0xb06196b4)) = box27517_11_gram5_run0 := by decide +kernel

private theorem box27517_11_gram5_run : box27517_11_gram1_right.bind (run row27517Orientation.signs 2 0xb06196b4) = box27517_11_gram5_run0 :=
  box27517_11_gram5_run0_eq

private def box27517_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_11_gram5_run0 0 0 4 10 (73746222335493) false).map Grid.toRows)
private def box27517_11_gram5_left : Option (Grid 12) := box27517_11_gram5_leftRows.map Grid.ofRows
private theorem box27517_11_gram5_left_eq : splitChild? row27517Orientation.signs box27517_11_gram5_run0 0 0 4 10 (73746222335493) false = box27517_11_gram5_left := by decide +kernel

private def box27517_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_11_gram5_run0 0 0 4 10 (73746222335493) true).map Grid.toRows)
private def box27517_11_gram5_right : Option (Grid 12) := box27517_11_gram5_rightRows.map Grid.ofRows
private theorem box27517_11_gram5_right_eq : splitChild? row27517Orientation.signs box27517_11_gram5_run0 0 0 4 10 (73746222335493) true = box27517_11_gram5_right := by decide +kernel

private def box27517_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_11_gram5_left.bind (run row27517Orientation.signs 32 0x21737392719297329132732032103297927370922130732032103297927392535281213073203210329752a4925370922130732032103297a28792537092528121307320321082a452a49253528121303210a28782a452a421a4327052a9a28782a47092a97297649264764254ba42a742a6))).map Grid.toRows)
private def box27517_11_gram6_run0 : Option (Grid 12) := box27517_11_gram6_run0Rows.map Grid.ofRows
private theorem box27517_11_gram6_run0_eq : (box27517_11_gram5_left.bind (run row27517Orientation.signs 32 0x21737392719297329132732032103297927370922130732032103297927392535281213073203210329752a4925370922130732032103297a28792537092528121307320321082a452a49253528121303210a28782a452a421a4327052a9a28782a47092a97297649264764254ba42a742a6)) = box27517_11_gram6_run0 := by decide +kernel

private def box27517_11_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_11_gram6_run0.bind (run row27517Orientation.signs 25 0x21737392719297329132732032103297927370922130732032103297927392535281213073203210329752a4925370922130))).map Grid.toRows)
private def box27517_11_gram6_run32 : Option (Grid 12) := box27517_11_gram6_run32Rows.map Grid.ofRows
private theorem box27517_11_gram6_run32_eq : (box27517_11_gram6_run0.bind (run row27517Orientation.signs 25 0x21737392719297329132732032103297927370922130732032103297927392535281213073203210329752a4925370922130)) = box27517_11_gram6_run32 := by decide +kernel

private theorem box27517_11_gram6_run : box27517_11_gram5_left.bind (run row27517Orientation.signs 57 0x21737392719297329132732032103297927370922130732032103297927392535281213073203210329752a4925370922130732032103297a28792537092528121307320321082a452a49253528121303210a28782a452a421a4327052a9a28782a47092a97297649264764254ba42a742a6) = box27517_11_gram6_run32 :=
  run_from_eq row27517Orientation.signs 32 25 0x21737392719297329132732032103297927370922130732032103297927392535281213073203210329752a4925370922130732032103297a28792537092528121307320321082a452a49253528121303210a28782a452a421a4327052a9a28782a47092a97297649264764254ba42a742a6 box27517_11_gram6_run0_eq (box27517_11_gram6_run32_eq)

def box27517_11_gram6 : Tree 12 := .close 57 0x21737392719297329132732032103297927370922130732032103297927392535281213073203210329752a4925370922130732032103297a28792537092528121307320321082a452a49253528121303210a28782a452a421a4327052a9a28782a47092a97297649264764254ba42a742a6
private theorem box27517_11_gram6_checked : box27517_11_gram6.checkToFrom row27517Orientation.signs (fun _ => false) box27517_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box27517_11_gram6_run (by decide +kernel)

private def box27517_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_11_gram5_right.bind (run row27517Orientation.signs 10 0xa1b5b1a565b1a1b5b1a5a1b5b1a5a184548184a7))).map Grid.toRows)
private def box27517_11_gram7_run0 : Option (Grid 12) := box27517_11_gram7_run0Rows.map Grid.ofRows
private theorem box27517_11_gram7_run0_eq : (box27517_11_gram5_right.bind (run row27517Orientation.signs 10 0xa1b5b1a565b1a1b5b1a5a1b5b1a5a184548184a7)) = box27517_11_gram7_run0 := by decide +kernel

private theorem box27517_11_gram7_run : box27517_11_gram5_right.bind (run row27517Orientation.signs 10 0xa1b5b1a565b1a1b5b1a5a1b5b1a5a184548184a7) = box27517_11_gram7_run0 :=
  box27517_11_gram7_run0_eq

private def box27517_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_11_gram7_run0 0 0 4 11 (-62093558636373) false).map Grid.toRows)
private def box27517_11_gram7_left : Option (Grid 12) := box27517_11_gram7_leftRows.map Grid.ofRows
private theorem box27517_11_gram7_left_eq : splitChild? row27517Orientation.signs box27517_11_gram7_run0 0 0 4 11 (-62093558636373) false = box27517_11_gram7_left := by decide +kernel

private def box27517_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_11_gram7_run0 0 0 4 11 (-62093558636373) true).map Grid.toRows)
private def box27517_11_gram7_right : Option (Grid 12) := box27517_11_gram7_rightRows.map Grid.ofRows
private theorem box27517_11_gram7_right_eq : splitChild? row27517Orientation.signs box27517_11_gram7_run0 0 0 4 11 (-62093558636373) true = box27517_11_gram7_right := by decide +kernel

private def box27517_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_11_gram7_left.bind (run row27517Orientation.signs 3 0x86956094b094))).map Grid.toRows)
private def box27517_11_gram8_run0 : Option (Grid 12) := box27517_11_gram8_run0Rows.map Grid.ofRows
private theorem box27517_11_gram8_run0_eq : (box27517_11_gram7_left.bind (run row27517Orientation.signs 3 0x86956094b094)) = box27517_11_gram8_run0 := by decide +kernel

private theorem box27517_11_gram8_run : box27517_11_gram7_left.bind (run row27517Orientation.signs 3 0x86956094b094) = box27517_11_gram8_run0 :=
  box27517_11_gram8_run0_eq

private def box27517_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_11_gram8_run0 0 0 4 10 (94777452432205) false).map Grid.toRows)
private def box27517_11_gram8_left : Option (Grid 12) := box27517_11_gram8_leftRows.map Grid.ofRows
private theorem box27517_11_gram8_left_eq : splitChild? row27517Orientation.signs box27517_11_gram8_run0 0 0 4 10 (94777452432205) false = box27517_11_gram8_left := by decide +kernel

private def box27517_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_11_gram8_run0 0 0 4 10 (94777452432205) true).map Grid.toRows)
private def box27517_11_gram8_right : Option (Grid 12) := box27517_11_gram8_rightRows.map Grid.ofRows
private theorem box27517_11_gram8_right_eq : splitChild? row27517Orientation.signs box27517_11_gram8_run0 0 0 4 10 (94777452432205) true = box27517_11_gram8_right := by decide +kernel

private def box27517_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_11_gram8_left.bind (run row27517Orientation.signs 32 0x54a1b1a58031a1b5b1a585a482a481a471a480a4918476b1a05142a6a1b5b1a550a49864a062a6b154a15481a1b5b1a586a485a471a421a4a184a0848054a0b1548184a742a7a1b5b1a5a184))).map Grid.toRows)
private def box27517_11_gram9_run0 : Option (Grid 12) := box27517_11_gram9_run0Rows.map Grid.ofRows
private theorem box27517_11_gram9_run0_eq : (box27517_11_gram8_left.bind (run row27517Orientation.signs 32 0x54a1b1a58031a1b5b1a585a482a481a471a480a4918476b1a05142a6a1b5b1a550a49864a062a6b154a15481a1b5b1a586a485a471a421a4a184a0848054a0b1548184a742a7a1b5b1a5a184)) = box27517_11_gram9_run0 := by decide +kernel

private def box27517_11_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_11_gram9_run0.bind (run row27517Orientation.signs 6 0x54a1b1a58031a1b5b1a585a4))).map Grid.toRows)
private def box27517_11_gram9_run32 : Option (Grid 12) := box27517_11_gram9_run32Rows.map Grid.ofRows
private theorem box27517_11_gram9_run32_eq : (box27517_11_gram9_run0.bind (run row27517Orientation.signs 6 0x54a1b1a58031a1b5b1a585a4)) = box27517_11_gram9_run32 := by decide +kernel

private theorem box27517_11_gram9_run : box27517_11_gram8_left.bind (run row27517Orientation.signs 38 0x54a1b1a58031a1b5b1a585a482a481a471a480a4918476b1a05142a6a1b5b1a550a49864a062a6b154a15481a1b5b1a586a485a471a421a4a184a0848054a0b1548184a742a7a1b5b1a5a184) = box27517_11_gram9_run32 :=
  run_from_eq row27517Orientation.signs 32 6 0x54a1b1a58031a1b5b1a585a482a481a471a480a4918476b1a05142a6a1b5b1a550a49864a062a6b154a15481a1b5b1a586a485a471a421a4a184a0848054a0b1548184a742a7a1b5b1a5a184 box27517_11_gram9_run0_eq (box27517_11_gram9_run32_eq)

private def box27517_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_11_gram9_run32 0 0 4 11 (-79299191903395) false).map Grid.toRows)
private def box27517_11_gram9_left : Option (Grid 12) := box27517_11_gram9_leftRows.map Grid.ofRows
private theorem box27517_11_gram9_left_eq : splitChild? row27517Orientation.signs box27517_11_gram9_run32 0 0 4 11 (-79299191903395) false = box27517_11_gram9_left := by decide +kernel

private def box27517_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_11_gram9_run32 0 0 4 11 (-79299191903395) true).map Grid.toRows)
private def box27517_11_gram9_right : Option (Grid 12) := box27517_11_gram9_rightRows.map Grid.ofRows
private theorem box27517_11_gram9_right_eq : splitChild? row27517Orientation.signs box27517_11_gram9_run32 0 0 4 11 (-79299191903395) true = box27517_11_gram9_right := by decide +kernel

private def box27517_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_11_gram9_left.bind (run row27517Orientation.signs 32 0x10b6b1a5b0946094a1846184b064906481939083807360a286727062a6b186b176b182b1b8a1b7a1b0a140a1a481b261a05180312130321073a871a8a28732a6a1b5b1a550a4639461946094a1849864826481939183908398538672a062a6b1b2a1a341403121a043b9438596b486b476b491b461b4b8a485a45481b841))).map Grid.toRows)
private def box27517_11_gram10_run0 : Option (Grid 12) := box27517_11_gram10_run0Rows.map Grid.ofRows
private theorem box27517_11_gram10_run0_eq : (box27517_11_gram9_left.bind (run row27517Orientation.signs 32 0x10b6b1a5b0946094a1846184b064906481939083807360a286727062a6b186b176b182b1b8a1b7a1b0a140a1a481b261a05180312130321073a871a8a28732a6a1b5b1a550a4639461946094a1849864826481939183908398538672a062a6b1b2a1a341403121a043b9438596b486b476b491b461b4b8a485a45481b841)) = box27517_11_gram10_run0 := by decide +kernel

private def box27517_11_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_11_gram10_run0.bind (run row27517Orientation.signs 31 0x10b6b1a5b0946094a1846184b064906481939083807360a286727062a6b186b176b182b1b8a1b7a1b0a140a1a481b261a05180312130321073a871a8a287))).map Grid.toRows)
private def box27517_11_gram10_run32 : Option (Grid 12) := box27517_11_gram10_run32Rows.map Grid.ofRows
private theorem box27517_11_gram10_run32_eq : (box27517_11_gram10_run0.bind (run row27517Orientation.signs 31 0x10b6b1a5b0946094a1846184b064906481939083807360a286727062a6b186b176b182b1b8a1b7a1b0a140a1a481b261a05180312130321073a871a8a287)) = box27517_11_gram10_run32 := by decide +kernel

private theorem box27517_11_gram10_run : box27517_11_gram9_left.bind (run row27517Orientation.signs 63 0x10b6b1a5b0946094a1846184b064906481939083807360a286727062a6b186b176b182b1b8a1b7a1b0a140a1a481b261a05180312130321073a871a8a28732a6a1b5b1a550a4639461946094a1849864826481939183908398538672a062a6b1b2a1a341403121a043b9438596b486b476b491b461b4b8a485a45481b841) = box27517_11_gram10_run32 :=
  run_from_eq row27517Orientation.signs 32 31 0x10b6b1a5b0946094a1846184b064906481939083807360a286727062a6b186b176b182b1b8a1b7a1b0a140a1a481b261a05180312130321073a871a8a28732a6a1b5b1a550a4639461946094a1849864826481939183908398538672a062a6b1b2a1a341403121a043b9438596b486b476b491b461b4b8a485a45481b841 box27517_11_gram10_run0_eq (box27517_11_gram10_run32_eq)

def box27517_11_gram10 : Tree 12 := .close 63 0x10b6b1a5b0946094a1846184b064906481939083807360a286727062a6b186b176b182b1b8a1b7a1b0a140a1a481b261a05180312130321073a871a8a28732a6a1b5b1a550a4639461946094a1849864826481939183908398538672a062a6b1b2a1a341403121a043b9438596b486b476b491b461b4b8a485a45481b841
private theorem box27517_11_gram10_checked : box27517_11_gram10.checkToFrom row27517Orientation.signs (fun _ => false) box27517_11_gram9_left = true :=
  Tree.checkToFrom_close_eq box27517_11_gram10_run (by decide +kernel)

private def box27517_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_11_gram9_right.bind (run row27517Orientation.signs 6 0xa1b5b184a184819391b4b8a4))).map Grid.toRows)
private def box27517_11_gram11_run0 : Option (Grid 12) := box27517_11_gram11_run0Rows.map Grid.ofRows
private theorem box27517_11_gram11_run0_eq : (box27517_11_gram9_right.bind (run row27517Orientation.signs 6 0xa1b5b184a184819391b4b8a4)) = box27517_11_gram11_run0 := by decide +kernel

private theorem box27517_11_gram11_run : box27517_11_gram9_right.bind (run row27517Orientation.signs 6 0xa1b5b184a184819391b4b8a4) = box27517_11_gram11_run0 :=
  box27517_11_gram11_run0_eq

def box27517_11_gram11 : Tree 12 := .close 6 0xa1b5b184a184819391b4b8a4
private theorem box27517_11_gram11_checked : box27517_11_gram11.checkToFrom row27517Orientation.signs (fun _ => false) box27517_11_gram9_right = true :=
  Tree.checkToFrom_close_eq box27517_11_gram11_run (by decide +kernel)

def box27517_11_gram9 : Tree 12 := .split 38 0x54a1b1a58031a1b5b1a585a482a481a471a480a4918476b1a05142a6a1b5b1a550a49864a062a6b154a15481a1b5b1a586a485a471a421a4a184a0848054a0b1548184a742a7a1b5b1a5a184 4 11 (-79299191903395) box27517_11_gram10 box27517_11_gram11
private theorem box27517_11_gram9_checked : box27517_11_gram9.checkToFrom row27517Orientation.signs (fun _ => false) box27517_11_gram8_left = true :=
  Tree.checkToFrom_split_eq box27517_11_gram9_run box27517_11_gram9_left_eq box27517_11_gram9_right_eq box27517_11_gram10_checked box27517_11_gram11_checked

private def box27517_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_11_gram8_right.bind (run row27517Orientation.signs 32 0x612021a6a1b5b1a56194609491839083a6b140a1a0518031a1b5b1a591b481a480a450a4a18491749864a062a6b1a05184a7a1b5b1a5a0b486a471a4a1845084))).map Grid.toRows)
private def box27517_11_gram12_run0 : Option (Grid 12) := box27517_11_gram12_run0Rows.map Grid.ofRows
private theorem box27517_11_gram12_run0_eq : (box27517_11_gram8_right.bind (run row27517Orientation.signs 32 0x612021a6a1b5b1a56194609491839083a6b140a1a0518031a1b5b1a591b481a480a450a4a18491749864a062a6b1a05184a7a1b5b1a5a0b486a471a4a1845084)) = box27517_11_gram12_run0 := by decide +kernel

private theorem box27517_11_gram12_run : box27517_11_gram8_right.bind (run row27517Orientation.signs 32 0x612021a6a1b5b1a56194609491839083a6b140a1a0518031a1b5b1a591b481a480a450a4a18491749864a062a6b1a05184a7a1b5b1a5a0b486a471a4a1845084) = box27517_11_gram12_run0 :=
  box27517_11_gram12_run0_eq

def box27517_11_gram12 : Tree 12 := .close 32 0x612021a6a1b5b1a56194609491839083a6b140a1a0518031a1b5b1a591b481a480a450a4a18491749864a062a6b1a05184a7a1b5b1a5a0b486a471a4a1845084
private theorem box27517_11_gram12_checked : box27517_11_gram12.checkToFrom row27517Orientation.signs (fun _ => false) box27517_11_gram8_right = true :=
  Tree.checkToFrom_close_eq box27517_11_gram12_run (by decide +kernel)

def box27517_11_gram8 : Tree 12 := .split 3 0x86956094b094 4 10 (94777452432205) box27517_11_gram9 box27517_11_gram12
private theorem box27517_11_gram8_checked : box27517_11_gram8.checkToFrom row27517Orientation.signs (fun _ => false) box27517_11_gram7_left = true :=
  Tree.checkToFrom_split_eq box27517_11_gram8_run box27517_11_gram8_left_eq box27517_11_gram8_right_eq box27517_11_gram9_checked box27517_11_gram12_checked

private def box27517_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_11_gram7_right.bind (run row27517Orientation.signs 1 0x96b4))).map Grid.toRows)
private def box27517_11_gram13_run0 : Option (Grid 12) := box27517_11_gram13_run0Rows.map Grid.ofRows
private theorem box27517_11_gram13_run0_eq : (box27517_11_gram7_right.bind (run row27517Orientation.signs 1 0x96b4)) = box27517_11_gram13_run0 := by decide +kernel

private theorem box27517_11_gram13_run : box27517_11_gram7_right.bind (run row27517Orientation.signs 1 0x96b4) = box27517_11_gram13_run0 :=
  box27517_11_gram13_run0_eq

def box27517_11_gram13 : Tree 12 := .close 1 0x96b4
private theorem box27517_11_gram13_checked : box27517_11_gram13.checkToFrom row27517Orientation.signs (fun _ => false) box27517_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box27517_11_gram13_run (by decide +kernel)

def box27517_11_gram7 : Tree 12 := .split 10 0xa1b5b1a565b1a1b5b1a5a1b5b1a5a184548184a7 4 11 (-62093558636373) box27517_11_gram8 box27517_11_gram13
private theorem box27517_11_gram7_checked : box27517_11_gram7.checkToFrom row27517Orientation.signs (fun _ => false) box27517_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box27517_11_gram7_run box27517_11_gram7_left_eq box27517_11_gram7_right_eq box27517_11_gram8_checked box27517_11_gram13_checked

def box27517_11_gram5 : Tree 12 := .split 2 0xb06196b4 4 10 (73746222335493) box27517_11_gram6 box27517_11_gram7
private theorem box27517_11_gram5_checked : box27517_11_gram5.checkToFrom row27517Orientation.signs (fun _ => false) box27517_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box27517_11_gram5_run box27517_11_gram5_left_eq box27517_11_gram5_right_eq box27517_11_gram6_checked box27517_11_gram7_checked

def box27517_11_gram1 : Tree 12 := .split 0 0x0 4 11 (-96504825170417) box27517_11_gram2 box27517_11_gram5
private theorem box27517_11_gram1_checked : box27517_11_gram1.checkToFrom row27517Orientation.signs (fun _ => false) box27517_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box27517_11_gram1_run box27517_11_gram1_left_eq box27517_11_gram1_right_eq box27517_11_gram2_checked box27517_11_gram5_checked

private def box27517_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_11_gram0_right.bind (run row27517Orientation.signs 8 0xa1b5b1a5a1b5b1a5a1b5b4a5b1a5a164))).map Grid.toRows)
private def box27517_11_gram14_run0 : Option (Grid 12) := box27517_11_gram14_run0Rows.map Grid.ofRows
private theorem box27517_11_gram14_run0_eq : (box27517_11_gram0_right.bind (run row27517Orientation.signs 8 0xa1b5b1a5a1b5b1a5a1b5b4a5b1a5a164)) = box27517_11_gram14_run0 := by decide +kernel

private theorem box27517_11_gram14_run : box27517_11_gram0_right.bind (run row27517Orientation.signs 8 0xa1b5b1a5a1b5b1a5a1b5b4a5b1a5a164) = box27517_11_gram14_run0 :=
  box27517_11_gram14_run0_eq

private def box27517_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_11_gram14_run0 0 0 4 11 (-66329378586039) false).map Grid.toRows)
private def box27517_11_gram14_left : Option (Grid 12) := box27517_11_gram14_leftRows.map Grid.ofRows
private theorem box27517_11_gram14_left_eq : splitChild? row27517Orientation.signs box27517_11_gram14_run0 0 0 4 11 (-66329378586039) false = box27517_11_gram14_left := by decide +kernel

private def box27517_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_11_gram14_run0 0 0 4 11 (-66329378586039) true).map Grid.toRows)
private def box27517_11_gram14_right : Option (Grid 12) := box27517_11_gram14_rightRows.map Grid.ofRows
private theorem box27517_11_gram14_right_eq : splitChild? row27517Orientation.signs box27517_11_gram14_run0 0 0 4 11 (-66329378586039) true = box27517_11_gram14_right := by decide +kernel

private def box27517_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_11_gram14_left.bind (run row27517Orientation.signs 17 0x81748154715485a175a184a154a1a48171a884a781a7a1b5b1a5a1b471b471a4a4b1))).map Grid.toRows)
private def box27517_11_gram15_run0 : Option (Grid 12) := box27517_11_gram15_run0Rows.map Grid.ofRows
private theorem box27517_11_gram15_run0_eq : (box27517_11_gram14_left.bind (run row27517Orientation.signs 17 0x81748154715485a175a184a154a1a48171a884a781a7a1b5b1a5a1b471b471a4a4b1)) = box27517_11_gram15_run0 := by decide +kernel

private theorem box27517_11_gram15_run : box27517_11_gram14_left.bind (run row27517Orientation.signs 17 0x81748154715485a175a184a154a1a48171a884a781a7a1b5b1a5a1b471b471a4a4b1) = box27517_11_gram15_run0 :=
  box27517_11_gram15_run0_eq

def box27517_11_gram15 : Tree 12 := .close 17 0x81748154715485a175a184a154a1a48171a884a781a7a1b5b1a5a1b471b471a4a4b1
private theorem box27517_11_gram15_checked : box27517_11_gram15.checkToFrom row27517Orientation.signs (fun _ => false) box27517_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box27517_11_gram15_run (by decide +kernel)

private def box27517_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_11_gram14_right.bind (run row27517Orientation.signs 1 0x96b4))).map Grid.toRows)
private def box27517_11_gram16_run0 : Option (Grid 12) := box27517_11_gram16_run0Rows.map Grid.ofRows
private theorem box27517_11_gram16_run0_eq : (box27517_11_gram14_right.bind (run row27517Orientation.signs 1 0x96b4)) = box27517_11_gram16_run0 := by decide +kernel

private theorem box27517_11_gram16_run : box27517_11_gram14_right.bind (run row27517Orientation.signs 1 0x96b4) = box27517_11_gram16_run0 :=
  box27517_11_gram16_run0_eq

def box27517_11_gram16 : Tree 12 := .close 1 0x96b4
private theorem box27517_11_gram16_checked : box27517_11_gram16.checkToFrom row27517Orientation.signs (fun _ => false) box27517_11_gram14_right = true :=
  Tree.checkToFrom_close_eq box27517_11_gram16_run (by decide +kernel)

def box27517_11_gram14 : Tree 12 := .split 8 0xa1b5b1a5a1b5b1a5a1b5b4a5b1a5a164 4 11 (-66329378586039) box27517_11_gram15 box27517_11_gram16
private theorem box27517_11_gram14_checked : box27517_11_gram14.checkToFrom row27517Orientation.signs (fun _ => false) box27517_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box27517_11_gram14_run box27517_11_gram14_left_eq box27517_11_gram14_right_eq box27517_11_gram15_checked box27517_11_gram16_checked

def box27517_11_gram0 : Tree 12 := .split 6 0xb39798539153b26152618641 4 10 (115808682528918) box27517_11_gram1 box27517_11_gram14
private theorem box27517_11_gram0_checked : box27517_11_gram0.checkToFrom row27517Orientation.signs (fun _ => false) box27517_11_start = true :=
  Tree.checkToFrom_split_eq box27517_11_gram0_run box27517_11_gram0_left_eq box27517_11_gram0_right_eq box27517_11_gram1_checked box27517_11_gram14_checked

def box27517_11 : CoherenceTree 12 := .box box27517_11_gram0

theorem box27517_11_checked : box27517_11.withAngles row27517Pattern row27517Orientation.signs row27517Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27517Pattern) (s := row27517Orientation.signs) (cuts := row27517Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27517_11_gram0)
    box27517_11_start_eq box27517_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
