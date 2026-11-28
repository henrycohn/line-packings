module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11387Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11387Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11387 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11387_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11387Pattern row11387Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box11387_4_start : Option (Grid 12) := box11387_4_startRows.map Grid.ofRows
private theorem box11387_4_start_eq : (some (angleStart row11387Pattern row11387Cuts (205265626766245, 205635062673177))) = box11387_4_start := by decide +kernel

private def box11387_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_4_start.bind (run row11387Orientation.signs 16 0x96b8213032767632327676323276763264a832769384a184a762763243813270))).map Grid.toRows)
private def box11387_4_gram0_run0 : Option (Grid 12) := box11387_4_gram0_run0Rows.map Grid.ofRows
private theorem box11387_4_gram0_run0_eq : (box11387_4_start.bind (run row11387Orientation.signs 16 0x96b8213032767632327676323276763264a832769384a184a762763243813270)) = box11387_4_gram0_run0 := by decide +kernel

private theorem box11387_4_gram0_run : box11387_4_start.bind (run row11387Orientation.signs 16 0x96b8213032767632327676323276763264a832769384a184a762763243813270) = box11387_4_gram0_run0 :=
  box11387_4_gram0_run0_eq

private def box11387_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_4_gram0_run0 0 0 0 5 (111170131607832) false).map Grid.toRows)
private def box11387_4_gram0_left : Option (Grid 12) := box11387_4_gram0_leftRows.map Grid.ofRows
private theorem box11387_4_gram0_left_eq : splitChild? row11387Orientation.signs box11387_4_gram0_run0 0 0 0 5 (111170131607832) false = box11387_4_gram0_left := by decide +kernel

private def box11387_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_4_gram0_run0 0 0 0 5 (111170131607832) true).map Grid.toRows)
private def box11387_4_gram0_right : Option (Grid 12) := box11387_4_gram0_rightRows.map Grid.ofRows
private theorem box11387_4_gram0_right_eq : splitChild? row11387Orientation.signs box11387_4_gram0_run0 0 0 0 5 (111170131607832) true = box11387_4_gram0_right := by decide +kernel

private def box11387_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_4_gram0_left.bind (run row11387Orientation.signs 4 0x96b898a696b898a6))).map Grid.toRows)
private def box11387_4_gram1_run0 : Option (Grid 12) := box11387_4_gram1_run0Rows.map Grid.ofRows
private theorem box11387_4_gram1_run0_eq : (box11387_4_gram0_left.bind (run row11387Orientation.signs 4 0x96b898a696b898a6)) = box11387_4_gram1_run0 := by decide +kernel

private theorem box11387_4_gram1_run : box11387_4_gram0_left.bind (run row11387Orientation.signs 4 0x96b898a696b898a6) = box11387_4_gram1_run0 :=
  box11387_4_gram1_run0_eq

private def box11387_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_4_gram1_run0 0 0 3 5 (-111202168468906) false).map Grid.toRows)
private def box11387_4_gram1_left : Option (Grid 12) := box11387_4_gram1_leftRows.map Grid.ofRows
private theorem box11387_4_gram1_left_eq : splitChild? row11387Orientation.signs box11387_4_gram1_run0 0 0 3 5 (-111202168468906) false = box11387_4_gram1_left := by decide +kernel

private def box11387_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_4_gram1_run0 0 0 3 5 (-111202168468906) true).map Grid.toRows)
private def box11387_4_gram1_right : Option (Grid 12) := box11387_4_gram1_rightRows.map Grid.ofRows
private theorem box11387_4_gram1_right_eq : splitChild? row11387Orientation.signs box11387_4_gram1_run0 0 0 3 5 (-111202168468906) true = box11387_4_gram1_right := by decide +kernel

private def box11387_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_4_gram1_left.bind (run row11387Orientation.signs 24 0x403140212140213043203241403121304320324140312130432040314320403143206452653240314320324140314253))).map Grid.toRows)
private def box11387_4_gram2_run0 : Option (Grid 12) := box11387_4_gram2_run0Rows.map Grid.ofRows
private theorem box11387_4_gram2_run0_eq : (box11387_4_gram1_left.bind (run row11387Orientation.signs 24 0x403140212140213043203241403121304320324140312130432040314320403143206452653240314320324140314253)) = box11387_4_gram2_run0 := by decide +kernel

private theorem box11387_4_gram2_run : box11387_4_gram1_left.bind (run row11387Orientation.signs 24 0x403140212140213043203241403121304320324140312130432040314320403143206452653240314320324140314253) = box11387_4_gram2_run0 :=
  box11387_4_gram2_run0_eq

private def box11387_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_4_gram2_run0 0 0 0 5 (64537535767871) false).map Grid.toRows)
private def box11387_4_gram2_left : Option (Grid 12) := box11387_4_gram2_leftRows.map Grid.ofRows
private theorem box11387_4_gram2_left_eq : splitChild? row11387Orientation.signs box11387_4_gram2_run0 0 0 0 5 (64537535767871) false = box11387_4_gram2_left := by decide +kernel

private def box11387_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_4_gram2_run0 0 0 0 5 (64537535767871) true).map Grid.toRows)
private def box11387_4_gram2_right : Option (Grid 12) := box11387_4_gram2_rightRows.map Grid.ofRows
private theorem box11387_4_gram2_right_eq : splitChild? row11387Orientation.signs box11387_4_gram2_run0 0 0 0 5 (64537535767871) true = box11387_4_gram2_right := by decide +kernel

private def box11387_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_4_gram2_left.bind (run row11387Orientation.signs 32 0x6432703243615120421061a881638143a1526432613243614031213042103210643243614031213043204210321061a881638143643261324031213043204210321021303210a152615221505120))).map Grid.toRows)
private def box11387_4_gram3_run0 : Option (Grid 12) := box11387_4_gram3_run0Rows.map Grid.ofRows
private theorem box11387_4_gram3_run0_eq : (box11387_4_gram2_left.bind (run row11387Orientation.signs 32 0x6432703243615120421061a881638143a1526432613243614031213042103210643243614031213043204210321061a881638143643261324031213043204210321021303210a152615221505120)) = box11387_4_gram3_run0 := by decide +kernel

private def box11387_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_4_gram3_run0.bind (run row11387Orientation.signs 7 0x6432703243615120421061a88163))).map Grid.toRows)
private def box11387_4_gram3_run32 : Option (Grid 12) := box11387_4_gram3_run32Rows.map Grid.ofRows
private theorem box11387_4_gram3_run32_eq : (box11387_4_gram3_run0.bind (run row11387Orientation.signs 7 0x6432703243615120421061a88163)) = box11387_4_gram3_run32 := by decide +kernel

private theorem box11387_4_gram3_run : box11387_4_gram2_left.bind (run row11387Orientation.signs 39 0x6432703243615120421061a881638143a1526432613243614031213042103210643243614031213043204210321061a881638143643261324031213043204210321021303210a152615221505120) = box11387_4_gram3_run32 :=
  run_from_eq row11387Orientation.signs 32 7 0x6432703243615120421061a881638143a1526432613243614031213042103210643243614031213043204210321061a881638143643261324031213043204210321021303210a152615221505120 box11387_4_gram3_run0_eq (box11387_4_gram3_run32_eq)

private def box11387_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_4_gram3_run32 0 0 3 5 (-142986363010830) false).map Grid.toRows)
private def box11387_4_gram3_left : Option (Grid 12) := box11387_4_gram3_leftRows.map Grid.ofRows
private theorem box11387_4_gram3_left_eq : splitChild? row11387Orientation.signs box11387_4_gram3_run32 0 0 3 5 (-142986363010830) false = box11387_4_gram3_left := by decide +kernel

private def box11387_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_4_gram3_run32 0 0 3 5 (-142986363010830) true).map Grid.toRows)
private def box11387_4_gram3_right : Option (Grid 12) := box11387_4_gram3_rightRows.map Grid.ofRows
private theorem box11387_4_gram3_right_eq : splitChild? row11387Orientation.signs box11387_4_gram3_run32 0 0 3 5 (-142986363010830) true = box11387_4_gram3_right := by decide +kernel

private def box11387_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_4_gram3_left.bind (run row11387Orientation.signs 5 0x43203210425321534031))).map Grid.toRows)
private def box11387_4_gram4_run0 : Option (Grid 12) := box11387_4_gram4_run0Rows.map Grid.ofRows
private theorem box11387_4_gram4_run0_eq : (box11387_4_gram3_left.bind (run row11387Orientation.signs 5 0x43203210425321534031)) = box11387_4_gram4_run0 := by decide +kernel

private theorem box11387_4_gram4_run : box11387_4_gram3_left.bind (run row11387Orientation.signs 5 0x43203210425321534031) = box11387_4_gram4_run0 :=
  box11387_4_gram4_run0_eq

def box11387_4_gram4 : Tree 12 := .close 5 0x43203210425321534031
private theorem box11387_4_gram4_checked : box11387_4_gram4.checkToFrom row11387Orientation.signs (fun _ => false) box11387_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box11387_4_gram4_run (by decide +kernel)

private def box11387_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_4_gram3_right.bind (run row11387Orientation.signs 32 0x218661a4826484a364a3a483a1838143a43264326132a38182714361a321817021304210321064b9b4a996a861a898a6a286728563848273216396438143ba62a152b432a432643271326132703293a1a3818271436140318170213051204210321091a861a8a286b376b2767285827321638143a372a1527632713261327032827143614031a72181702130321061a8a28621a5728582738143a152643270327081827143618170421061a8a28672858143643270818271436140318170421061a87085a7838273875381436432a38143614031))).map Grid.toRows)
private def box11387_4_gram5_run0 : Option (Grid 12) := box11387_4_gram5_run0Rows.map Grid.ofRows
private theorem box11387_4_gram5_run0_eq : (box11387_4_gram3_right.bind (run row11387Orientation.signs 32 0x218661a4826484a364a3a483a1838143a43264326132a38182714361a321817021304210321064b9b4a996a861a898a6a286728563848273216396438143ba62a152b432a432643271326132703293a1a3818271436140318170213051204210321091a861a8a286b376b2767285827321638143a372a1527632713261327032827143614031a72181702130321061a8a28621a5728582738143a152643270327081827143618170421061a8a28672858143643270818271436140318170421061a87085a7838273875381436432a38143614031)) = box11387_4_gram5_run0 := by decide +kernel

private def box11387_4_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_4_gram5_run0.bind (run row11387Orientation.signs 32 0x218661a4826484a364a3a483a1838143a43264326132a38182714361a321817021304210321064b9b4a996a861a898a6a286728563848273216396438143ba62a152b432a432643271326132703293a1a3818271436140318170213051204210321091a861a8a286b376b2767285827321638143a372a1527632713261327032827143614031a72181702130321061a8a28621a5))).map Grid.toRows)
private def box11387_4_gram5_run32 : Option (Grid 12) := box11387_4_gram5_run32Rows.map Grid.ofRows
private theorem box11387_4_gram5_run32_eq : (box11387_4_gram5_run0.bind (run row11387Orientation.signs 32 0x218661a4826484a364a3a483a1838143a43264326132a38182714361a321817021304210321064b9b4a996a861a898a6a286728563848273216396438143ba62a152b432a432643271326132703293a1a3818271436140318170213051204210321091a861a8a286b376b2767285827321638143a372a1527632713261327032827143614031a72181702130321061a8a28621a5)) = box11387_4_gram5_run32 := by decide +kernel

private def box11387_4_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_4_gram5_run32.bind (run row11387Orientation.signs 32 0x218661a4826484a364a3a483a1838143a43264326132a38182714361a321817021304210321064b9b4a996a861a898a6a286728563848273216396438143ba62a152b432a432643271326132703293a1a3818271))).map Grid.toRows)
private def box11387_4_gram5_run64 : Option (Grid 12) := box11387_4_gram5_run64Rows.map Grid.ofRows
private theorem box11387_4_gram5_run64_eq : (box11387_4_gram5_run32.bind (run row11387Orientation.signs 32 0x218661a4826484a364a3a483a1838143a43264326132a38182714361a321817021304210321064b9b4a996a861a898a6a286728563848273216396438143ba62a152b432a432643271326132703293a1a3818271)) = box11387_4_gram5_run64 := by decide +kernel

private def box11387_4_gram5_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_4_gram5_run64.bind (run row11387Orientation.signs 10 0x218661a4826484a364a3a483a1838143a4326432))).map Grid.toRows)
private def box11387_4_gram5_run96 : Option (Grid 12) := box11387_4_gram5_run96Rows.map Grid.ofRows
private theorem box11387_4_gram5_run96_eq : (box11387_4_gram5_run64.bind (run row11387Orientation.signs 10 0x218661a4826484a364a3a483a1838143a4326432)) = box11387_4_gram5_run96 := by decide +kernel

private theorem box11387_4_gram5_run : box11387_4_gram3_right.bind (run row11387Orientation.signs 106 0x218661a4826484a364a3a483a1838143a43264326132a38182714361a321817021304210321064b9b4a996a861a898a6a286728563848273216396438143ba62a152b432a432643271326132703293a1a3818271436140318170213051204210321091a861a8a286b376b2767285827321638143a372a1527632713261327032827143614031a72181702130321061a8a28621a5728582738143a152643270327081827143618170421061a8a28672858143643270818271436140318170421061a87085a7838273875381436432a38143614031) = box11387_4_gram5_run96 :=
  run_from_eq row11387Orientation.signs 32 74 0x218661a4826484a364a3a483a1838143a43264326132a38182714361a321817021304210321064b9b4a996a861a898a6a286728563848273216396438143ba62a152b432a432643271326132703293a1a3818271436140318170213051204210321091a861a8a286b376b2767285827321638143a372a1527632713261327032827143614031a72181702130321061a8a28621a5728582738143a152643270327081827143618170421061a8a28672858143643270818271436140318170421061a87085a7838273875381436432a38143614031 box11387_4_gram5_run0_eq (run_from_eq row11387Orientation.signs 32 42 0x218661a4826484a364a3a483a1838143a43264326132a38182714361a321817021304210321064b9b4a996a861a898a6a286728563848273216396438143ba62a152b432a432643271326132703293a1a3818271436140318170213051204210321091a861a8a286b376b2767285827321638143a372a1527632713261327032827143614031a72181702130321061a8a28621a5 box11387_4_gram5_run32_eq (run_from_eq row11387Orientation.signs 32 10 0x218661a4826484a364a3a483a1838143a43264326132a38182714361a321817021304210321064b9b4a996a861a898a6a286728563848273216396438143ba62a152b432a432643271326132703293a1a3818271 box11387_4_gram5_run64_eq (box11387_4_gram5_run96_eq)))

def box11387_4_gram5 : Tree 12 := .close 106 0x218661a4826484a364a3a483a1838143a43264326132a38182714361a321817021304210321064b9b4a996a861a898a6a286728563848273216396438143ba62a152b432a432643271326132703293a1a3818271436140318170213051204210321091a861a8a286b376b2767285827321638143a372a1527632713261327032827143614031a72181702130321061a8a28621a5728582738143a152643270327081827143618170421061a8a28672858143643270818271436140318170421061a87085a7838273875381436432a38143614031
private theorem box11387_4_gram5_checked : box11387_4_gram5.checkToFrom row11387Orientation.signs (fun _ => false) box11387_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box11387_4_gram5_run (by decide +kernel)

def box11387_4_gram3 : Tree 12 := .split 39 0x6432703243615120421061a881638143a1526432613243614031213042103210643243614031213043204210321061a881638143643261324031213043204210321021303210a152615221505120 3 5 (-142986363010830) box11387_4_gram4 box11387_4_gram5
private theorem box11387_4_gram3_checked : box11387_4_gram3.checkToFrom row11387Orientation.signs (fun _ => false) box11387_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box11387_4_gram3_run box11387_4_gram3_left_eq box11387_4_gram3_right_eq box11387_4_gram4_checked box11387_4_gram5_checked

private def box11387_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_4_gram2_right.bind (run row11387Orientation.signs 32 0x64b996a8b49898a68475748387539643b4327432643293414250534032404310b4a963845043ba62a45264324031425032404310b376b27640534031435042505310))).map Grid.toRows)
private def box11387_4_gram6_run0 : Option (Grid 12) := box11387_4_gram6_run0Rows.map Grid.ofRows
private theorem box11387_4_gram6_run0_eq : (box11387_4_gram2_right.bind (run row11387Orientation.signs 32 0x64b996a8b49898a68475748387539643b4327432643293414250534032404310b4a963845043ba62a45264324031425032404310b376b27640534031435042505310)) = box11387_4_gram6_run0 := by decide +kernel

private def box11387_4_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_4_gram6_run0.bind (run row11387Orientation.signs 1 0x64b9))).map Grid.toRows)
private def box11387_4_gram6_run32 : Option (Grid 12) := box11387_4_gram6_run32Rows.map Grid.ofRows
private theorem box11387_4_gram6_run32_eq : (box11387_4_gram6_run0.bind (run row11387Orientation.signs 1 0x64b9)) = box11387_4_gram6_run32 := by decide +kernel

private theorem box11387_4_gram6_run : box11387_4_gram2_right.bind (run row11387Orientation.signs 33 0x64b996a8b49898a68475748387539643b4327432643293414250534032404310b4a963845043ba62a45264324031425032404310b376b27640534031435042505310) = box11387_4_gram6_run32 :=
  run_from_eq row11387Orientation.signs 32 1 0x64b996a8b49898a68475748387539643b4327432643293414250534032404310b4a963845043ba62a45264324031425032404310b376b27640534031435042505310 box11387_4_gram6_run0_eq (box11387_4_gram6_run32_eq)

def box11387_4_gram6 : Tree 12 := .close 33 0x64b996a8b49898a68475748387539643b4327432643293414250534032404310b4a963845043ba62a45264324031425032404310b376b27640534031435042505310
private theorem box11387_4_gram6_checked : box11387_4_gram6.checkToFrom row11387Orientation.signs (fun _ => false) box11387_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box11387_4_gram6_run (by decide +kernel)

def box11387_4_gram2 : Tree 12 := .split 24 0x403140212140213043203241403121304320324140312130432040314320403143206452653240314320324140314253 0 5 (64537535767871) box11387_4_gram3 box11387_4_gram6
private theorem box11387_4_gram2_checked : box11387_4_gram2.checkToFrom row11387Orientation.signs (fun _ => false) box11387_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box11387_4_gram2_run box11387_4_gram2_left_eq box11387_4_gram2_right_eq box11387_4_gram3_checked box11387_4_gram6_checked

private def box11387_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_4_gram1_right.bind (run row11387Orientation.signs 3 0x875353766583))).map Grid.toRows)
private def box11387_4_gram7_run0 : Option (Grid 12) := box11387_4_gram7_run0Rows.map Grid.ofRows
private theorem box11387_4_gram7_run0_eq : (box11387_4_gram1_right.bind (run row11387Orientation.signs 3 0x875353766583)) = box11387_4_gram7_run0 := by decide +kernel

private theorem box11387_4_gram7_run : box11387_4_gram1_right.bind (run row11387Orientation.signs 3 0x875353766583) = box11387_4_gram7_run0 :=
  box11387_4_gram7_run0_eq

private def box11387_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_4_gram7_run0 0 0 0 5 (64537535767871) false).map Grid.toRows)
private def box11387_4_gram7_left : Option (Grid 12) := box11387_4_gram7_leftRows.map Grid.ofRows
private theorem box11387_4_gram7_left_eq : splitChild? row11387Orientation.signs box11387_4_gram7_run0 0 0 0 5 (64537535767871) false = box11387_4_gram7_left := by decide +kernel

private def box11387_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_4_gram7_run0 0 0 0 5 (64537535767871) true).map Grid.toRows)
private def box11387_4_gram7_right : Option (Grid 12) := box11387_4_gram7_rightRows.map Grid.ofRows
private theorem box11387_4_gram7_right_eq : splitChild? row11387Orientation.signs box11387_4_gram7_run0 0 0 0 5 (64537535767871) true = box11387_4_gram7_right := by decide +kernel

private def box11387_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_4_gram7_left.bind (run row11387Orientation.signs 30 0x602121502130321061a881a621a551a2a1526132513021305120321061a8816381435062a15260526532613260324321213032106152215051305120))).map Grid.toRows)
private def box11387_4_gram8_run0 : Option (Grid 12) := box11387_4_gram8_run0Rows.map Grid.ofRows
private theorem box11387_4_gram8_run0_eq : (box11387_4_gram7_left.bind (run row11387Orientation.signs 30 0x602121502130321061a881a621a551a2a1526132513021305120321061a8816381435062a15260526532613260324321213032106152215051305120)) = box11387_4_gram8_run0 := by decide +kernel

private theorem box11387_4_gram8_run : box11387_4_gram7_left.bind (run row11387Orientation.signs 30 0x602121502130321061a881a621a551a2a1526132513021305120321061a8816381435062a15260526532613260324321213032106152215051305120) = box11387_4_gram8_run0 :=
  box11387_4_gram8_run0_eq

def box11387_4_gram8 : Tree 12 := .close 30 0x602121502130321061a881a621a551a2a1526132513021305120321061a8816381435062a15260526532613260324321213032106152215051305120
private theorem box11387_4_gram8_checked : box11387_4_gram8.checkToFrom row11387Orientation.signs (fun _ => false) box11387_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box11387_4_gram8_run (by decide +kernel)

private def box11387_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_4_gram7_right.bind (run row11387Orientation.signs 11 0xa380a031a172a783a380a031a172a783a380a052a085))).map Grid.toRows)
private def box11387_4_gram9_run0 : Option (Grid 12) := box11387_4_gram9_run0Rows.map Grid.ofRows
private theorem box11387_4_gram9_run0_eq : (box11387_4_gram7_right.bind (run row11387Orientation.signs 11 0xa380a031a172a783a380a031a172a783a380a052a085)) = box11387_4_gram9_run0 := by decide +kernel

private theorem box11387_4_gram9_run : box11387_4_gram7_right.bind (run row11387Orientation.signs 11 0xa380a031a172a783a380a031a172a783a380a052a085) = box11387_4_gram9_run0 :=
  box11387_4_gram9_run0_eq

private def box11387_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_4_gram9_run0 0 0 3 5 (-73024180970709) false).map Grid.toRows)
private def box11387_4_gram9_left : Option (Grid 12) := box11387_4_gram9_leftRows.map Grid.ofRows
private theorem box11387_4_gram9_left_eq : splitChild? row11387Orientation.signs box11387_4_gram9_run0 0 0 3 5 (-73024180970709) false = box11387_4_gram9_left := by decide +kernel

private def box11387_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_4_gram9_run0 0 0 3 5 (-73024180970709) true).map Grid.toRows)
private def box11387_4_gram9_right : Option (Grid 12) := box11387_4_gram9_rightRows.map Grid.ofRows
private theorem box11387_4_gram9_right_eq : splitChild? row11387Orientation.signs box11387_4_gram9_run0 0 0 3 5 (-73024180970709) true = box11387_4_gram9_right := by decide +kernel

private def box11387_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_4_gram9_left.bind (run row11387Orientation.signs 16 0xa031a172a783a380a031a172a783a380a031a172a783a380a031a172a7838753))).map Grid.toRows)
private def box11387_4_gram10_run0 : Option (Grid 12) := box11387_4_gram10_run0Rows.map Grid.ofRows
private theorem box11387_4_gram10_run0_eq : (box11387_4_gram9_left.bind (run row11387Orientation.signs 16 0xa031a172a783a380a031a172a783a380a031a172a783a380a031a172a7838753)) = box11387_4_gram10_run0 := by decide +kernel

private theorem box11387_4_gram10_run : box11387_4_gram9_left.bind (run row11387Orientation.signs 16 0xa031a172a783a380a031a172a783a380a031a172a783a380a031a172a7838753) = box11387_4_gram10_run0 :=
  box11387_4_gram10_run0_eq

private def box11387_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_4_gram10_run0 0 0 0 5 (87853833687851) false).map Grid.toRows)
private def box11387_4_gram10_left : Option (Grid 12) := box11387_4_gram10_leftRows.map Grid.ofRows
private theorem box11387_4_gram10_left_eq : splitChild? row11387Orientation.signs box11387_4_gram10_run0 0 0 0 5 (87853833687851) false = box11387_4_gram10_left := by decide +kernel

private def box11387_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_4_gram10_run0 0 0 0 5 (87853833687851) true).map Grid.toRows)
private def box11387_4_gram10_right : Option (Grid 12) := box11387_4_gram10_rightRows.map Grid.ofRows
private theorem box11387_4_gram10_right_eq : splitChild? row11387Orientation.signs box11387_4_gram10_run0 0 0 0 5 (87853833687851) true = box11387_4_gram10_right := by decide +kernel

private def box11387_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_4_gram10_left.bind (run row11387Orientation.signs 18 0x215051a0a031a150a031a150a031a150a031a150a031a150a031a1722130321021505130))).map Grid.toRows)
private def box11387_4_gram11_run0 : Option (Grid 12) := box11387_4_gram11_run0Rows.map Grid.ofRows
private theorem box11387_4_gram11_run0_eq : (box11387_4_gram10_left.bind (run row11387Orientation.signs 18 0x215051a0a031a150a031a150a031a150a031a150a031a150a031a1722130321021505130)) = box11387_4_gram11_run0 := by decide +kernel

private theorem box11387_4_gram11_run : box11387_4_gram10_left.bind (run row11387Orientation.signs 18 0x215051a0a031a150a031a150a031a150a031a150a031a150a031a1722130321021505130) = box11387_4_gram11_run0 :=
  box11387_4_gram11_run0_eq

private def box11387_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_4_gram11_run0 0 0 3 5 (-92113174719808) false).map Grid.toRows)
private def box11387_4_gram11_left : Option (Grid 12) := box11387_4_gram11_leftRows.map Grid.ofRows
private theorem box11387_4_gram11_left_eq : splitChild? row11387Orientation.signs box11387_4_gram11_run0 0 0 3 5 (-92113174719808) false = box11387_4_gram11_left := by decide +kernel

private def box11387_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_4_gram11_run0 0 0 3 5 (-92113174719808) true).map Grid.toRows)
private def box11387_4_gram11_right : Option (Grid 12) := box11387_4_gram11_rightRows.map Grid.ofRows
private theorem box11387_4_gram11_right_eq : splitChild? row11387Orientation.signs box11387_4_gram11_run0 0 0 3 5 (-92113174719808) true = box11387_4_gram11_right := by decide +kernel

private def box11387_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_4_gram11_left.bind (run row11387Orientation.signs 9 0x312021a772a5a783a3108753a031a1505130))).map Grid.toRows)
private def box11387_4_gram12_run0 : Option (Grid 12) := box11387_4_gram12_run0Rows.map Grid.ofRows
private theorem box11387_4_gram12_run0_eq : (box11387_4_gram11_left.bind (run row11387Orientation.signs 9 0x312021a772a5a783a3108753a031a1505130)) = box11387_4_gram12_run0 := by decide +kernel

private theorem box11387_4_gram12_run : box11387_4_gram11_left.bind (run row11387Orientation.signs 9 0x312021a772a5a783a3108753a031a1505130) = box11387_4_gram12_run0 :=
  box11387_4_gram12_run0_eq

def box11387_4_gram12 : Tree 12 := .close 9 0x312021a772a5a783a3108753a031a1505130
private theorem box11387_4_gram12_checked : box11387_4_gram12.checkToFrom row11387Orientation.signs (fun _ => false) box11387_4_gram11_left = true :=
  Tree.checkToFrom_close_eq box11387_4_gram12_run (by decide +kernel)

private def box11387_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_4_gram11_right.bind (run row11387Orientation.signs 12 0xa7212130a7107085a7838753a0538053a352703232503210))).map Grid.toRows)
private def box11387_4_gram13_run0 : Option (Grid 12) := box11387_4_gram13_run0Rows.map Grid.ofRows
private theorem box11387_4_gram13_run0_eq : (box11387_4_gram11_right.bind (run row11387Orientation.signs 12 0xa7212130a7107085a7838753a0538053a352703232503210)) = box11387_4_gram13_run0 := by decide +kernel

private theorem box11387_4_gram13_run : box11387_4_gram11_right.bind (run row11387Orientation.signs 12 0xa7212130a7107085a7838753a0538053a352703232503210) = box11387_4_gram13_run0 :=
  box11387_4_gram13_run0_eq

def box11387_4_gram13 : Tree 12 := .close 12 0xa7212130a7107085a7838753a0538053a352703232503210
private theorem box11387_4_gram13_checked : box11387_4_gram13.checkToFrom row11387Orientation.signs (fun _ => false) box11387_4_gram11_right = true :=
  Tree.checkToFrom_close_eq box11387_4_gram13_run (by decide +kernel)

def box11387_4_gram11 : Tree 12 := .split 18 0x215051a0a031a150a031a150a031a150a031a150a031a150a031a1722130321021505130 3 5 (-92113174719808) box11387_4_gram12 box11387_4_gram13
private theorem box11387_4_gram11_checked : box11387_4_gram11.checkToFrom row11387Orientation.signs (fun _ => false) box11387_4_gram10_left = true :=
  Tree.checkToFrom_split_eq box11387_4_gram11_run box11387_4_gram11_left_eq box11387_4_gram11_right_eq box11387_4_gram12_checked box11387_4_gram13_checked

private def box11387_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_4_gram10_right.bind (run row11387Orientation.signs 8 0xa130a310a172a052a031a15021505130))).map Grid.toRows)
private def box11387_4_gram14_run0 : Option (Grid 12) := box11387_4_gram14_run0Rows.map Grid.ofRows
private theorem box11387_4_gram14_run0_eq : (box11387_4_gram10_right.bind (run row11387Orientation.signs 8 0xa130a310a172a052a031a15021505130)) = box11387_4_gram14_run0 := by decide +kernel

private theorem box11387_4_gram14_run : box11387_4_gram10_right.bind (run row11387Orientation.signs 8 0xa130a310a172a052a031a15021505130) = box11387_4_gram14_run0 :=
  box11387_4_gram14_run0_eq

def box11387_4_gram14 : Tree 12 := .close 8 0xa130a310a172a052a031a15021505130
private theorem box11387_4_gram14_checked : box11387_4_gram14.checkToFrom row11387Orientation.signs (fun _ => false) box11387_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box11387_4_gram14_run (by decide +kernel)

def box11387_4_gram10 : Tree 12 := .split 16 0xa031a172a783a380a031a172a783a380a031a172a783a380a031a172a7838753 0 5 (87853833687851) box11387_4_gram11 box11387_4_gram14
private theorem box11387_4_gram10_checked : box11387_4_gram10.checkToFrom row11387Orientation.signs (fun _ => false) box11387_4_gram9_left = true :=
  Tree.checkToFrom_split_eq box11387_4_gram10_run box11387_4_gram10_left_eq box11387_4_gram10_right_eq box11387_4_gram11_checked box11387_4_gram14_checked

private def box11387_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_4_gram9_right.bind (run row11387Orientation.signs 2 0x80768753))).map Grid.toRows)
private def box11387_4_gram15_run0 : Option (Grid 12) := box11387_4_gram15_run0Rows.map Grid.ofRows
private theorem box11387_4_gram15_run0_eq : (box11387_4_gram9_right.bind (run row11387Orientation.signs 2 0x80768753)) = box11387_4_gram15_run0 := by decide +kernel

private theorem box11387_4_gram15_run : box11387_4_gram9_right.bind (run row11387Orientation.signs 2 0x80768753) = box11387_4_gram15_run0 :=
  box11387_4_gram15_run0_eq

def box11387_4_gram15 : Tree 12 := .close 2 0x80768753
private theorem box11387_4_gram15_checked : box11387_4_gram15.checkToFrom row11387Orientation.signs (fun _ => false) box11387_4_gram9_right = true :=
  Tree.checkToFrom_close_eq box11387_4_gram15_run (by decide +kernel)

def box11387_4_gram9 : Tree 12 := .split 11 0xa380a031a172a783a380a031a172a783a380a052a085 3 5 (-73024180970709) box11387_4_gram10 box11387_4_gram15
private theorem box11387_4_gram9_checked : box11387_4_gram9.checkToFrom row11387Orientation.signs (fun _ => false) box11387_4_gram7_right = true :=
  Tree.checkToFrom_split_eq box11387_4_gram9_run box11387_4_gram9_left_eq box11387_4_gram9_right_eq box11387_4_gram10_checked box11387_4_gram15_checked

def box11387_4_gram7 : Tree 12 := .split 3 0x875353766583 0 5 (64537535767871) box11387_4_gram8 box11387_4_gram9
private theorem box11387_4_gram7_checked : box11387_4_gram7.checkToFrom row11387Orientation.signs (fun _ => false) box11387_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box11387_4_gram7_run box11387_4_gram7_left_eq box11387_4_gram7_right_eq box11387_4_gram8_checked box11387_4_gram9_checked

def box11387_4_gram1 : Tree 12 := .split 4 0x96b898a696b898a6 3 5 (-111202168468906) box11387_4_gram2 box11387_4_gram7
private theorem box11387_4_gram1_checked : box11387_4_gram1.checkToFrom row11387Orientation.signs (fun _ => false) box11387_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box11387_4_gram1_run box11387_4_gram1_left_eq box11387_4_gram1_right_eq box11387_4_gram2_checked box11387_4_gram7_checked

private def box11387_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_4_gram0_right.bind (run row11387Orientation.signs 11 0x81a6a186618381638143a1726130a785605265808750))).map Grid.toRows)
private def box11387_4_gram16_run0 : Option (Grid 12) := box11387_4_gram16_run0Rows.map Grid.ofRows
private theorem box11387_4_gram16_run0_eq : (box11387_4_gram0_right.bind (run row11387Orientation.signs 11 0x81a6a186618381638143a1726130a785605265808750)) = box11387_4_gram16_run0 := by decide +kernel

private theorem box11387_4_gram16_run : box11387_4_gram0_right.bind (run row11387Orientation.signs 11 0x81a6a186618381638143a1726130a785605265808750) = box11387_4_gram16_run0 :=
  box11387_4_gram16_run0_eq

def box11387_4_gram16 : Tree 12 := .close 11 0x81a6a186618381638143a1726130a785605265808750
private theorem box11387_4_gram16_checked : box11387_4_gram16.checkToFrom row11387Orientation.signs (fun _ => false) box11387_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box11387_4_gram16_run (by decide +kernel)

def box11387_4_gram0 : Tree 12 := .split 16 0x96b8213032767632327676323276763264a832769384a184a762763243813270 0 5 (111170131607832) box11387_4_gram1 box11387_4_gram16
private theorem box11387_4_gram0_checked : box11387_4_gram0.checkToFrom row11387Orientation.signs (fun _ => false) box11387_4_start = true :=
  Tree.checkToFrom_split_eq box11387_4_gram0_run box11387_4_gram0_left_eq box11387_4_gram0_right_eq box11387_4_gram1_checked box11387_4_gram16_checked

def box11387_4 : CoherenceTree 12 := .box box11387_4_gram0

theorem box11387_4_checked : box11387_4.withAngles row11387Pattern row11387Orientation.signs row11387Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11387Pattern) (s := row11387Orientation.signs) (cuts := row11387Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box11387_4_gram0)
    box11387_4_start_eq box11387_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
