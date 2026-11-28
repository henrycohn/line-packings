module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

/-! # Gram checks for row 36647 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_13_gram673_run : box36647_13_gram555_right.bind (run row36647Orientation.signs 0 0x0) = box36647_13_gram555_right :=
  run_from_zero row36647Orientation.signs 0 box36647_13_gram555_right

private def box36647_13_gram673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram555_right 0 0 5 6 (175480232555112) false).map Grid.toRows)
private def box36647_13_gram673_left : Option (Grid 11) := box36647_13_gram673_leftRows.map Grid.ofRows
private theorem box36647_13_gram673_left_eq : splitChild? row36647Orientation.signs box36647_13_gram555_right 0 0 5 6 (175480232555112) false = box36647_13_gram673_left := by decide +kernel

private def box36647_13_gram673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram555_right 0 0 5 6 (175480232555112) true).map Grid.toRows)
private def box36647_13_gram673_right : Option (Grid 11) := box36647_13_gram673_rightRows.map Grid.ofRows
private theorem box36647_13_gram673_right_eq : splitChild? row36647Orientation.signs box36647_13_gram555_right 0 0 5 6 (175480232555112) true = box36647_13_gram673_right := by decide +kernel

private def box36647_13_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram673_left.bind (run row36647Orientation.signs 5 0x42a621a5a26550626052))).map Grid.toRows)
private def box36647_13_gram674_run0 : Option (Grid 11) := box36647_13_gram674_run0Rows.map Grid.ofRows
private theorem box36647_13_gram674_run0_eq : (box36647_13_gram673_left.bind (run row36647Orientation.signs 5 0x42a621a5a26550626052)) = box36647_13_gram674_run0 := by decide +kernel

private theorem box36647_13_gram674_run : box36647_13_gram673_left.bind (run row36647Orientation.signs 5 0x42a621a5a26550626052) = box36647_13_gram674_run0 :=
  box36647_13_gram674_run0_eq

private def box36647_13_gram674_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram674_run0 0 0 4 5 (26946558760064) false).map Grid.toRows)
private def box36647_13_gram674_left : Option (Grid 11) := box36647_13_gram674_leftRows.map Grid.ofRows
private theorem box36647_13_gram674_left_eq : splitChild? row36647Orientation.signs box36647_13_gram674_run0 0 0 4 5 (26946558760064) false = box36647_13_gram674_left := by decide +kernel

private def box36647_13_gram674_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram674_run0 0 0 4 5 (26946558760064) true).map Grid.toRows)
private def box36647_13_gram674_right : Option (Grid 11) := box36647_13_gram674_rightRows.map Grid.ofRows
private theorem box36647_13_gram674_right_eq : splitChild? row36647Orientation.signs box36647_13_gram674_run0 0 0 4 5 (26946558760064) true = box36647_13_gram674_right := by decide +kernel

private def box36647_13_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram674_left.bind (run row36647Orientation.signs 3 0x915442514051))).map Grid.toRows)
private def box36647_13_gram675_run0 : Option (Grid 11) := box36647_13_gram675_run0Rows.map Grid.ofRows
private theorem box36647_13_gram675_run0_eq : (box36647_13_gram674_left.bind (run row36647Orientation.signs 3 0x915442514051)) = box36647_13_gram675_run0 := by decide +kernel

private theorem box36647_13_gram675_run : box36647_13_gram674_left.bind (run row36647Orientation.signs 3 0x915442514051) = box36647_13_gram675_run0 :=
  box36647_13_gram675_run0_eq

private def box36647_13_gram675_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram675_run0 0 0 4 6 (-125969007956764) false).map Grid.toRows)
private def box36647_13_gram675_left : Option (Grid 11) := box36647_13_gram675_leftRows.map Grid.ofRows
private theorem box36647_13_gram675_left_eq : splitChild? row36647Orientation.signs box36647_13_gram675_run0 0 0 4 6 (-125969007956764) false = box36647_13_gram675_left := by decide +kernel

private def box36647_13_gram675_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram675_run0 0 0 4 6 (-125969007956764) true).map Grid.toRows)
private def box36647_13_gram675_right : Option (Grid 11) := box36647_13_gram675_rightRows.map Grid.ofRows
private theorem box36647_13_gram675_right_eq : splitChild? row36647Orientation.signs box36647_13_gram675_run0 0 0 4 6 (-125969007956764) true = box36647_13_gram675_right := by decide +kernel

private def box36647_13_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram675_left.bind (run row36647Orientation.signs 1 0x6194))).map Grid.toRows)
private def box36647_13_gram676_run0 : Option (Grid 11) := box36647_13_gram676_run0Rows.map Grid.ofRows
private theorem box36647_13_gram676_run0_eq : (box36647_13_gram675_left.bind (run row36647Orientation.signs 1 0x6194)) = box36647_13_gram676_run0 := by decide +kernel

private theorem box36647_13_gram676_run : box36647_13_gram675_left.bind (run row36647Orientation.signs 1 0x6194) = box36647_13_gram676_run0 :=
  box36647_13_gram676_run0_eq

private def box36647_13_gram676_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram676_run0 0 0 5 6 (163102426405524) false).map Grid.toRows)
private def box36647_13_gram676_left : Option (Grid 11) := box36647_13_gram676_leftRows.map Grid.ofRows
private theorem box36647_13_gram676_left_eq : splitChild? row36647Orientation.signs box36647_13_gram676_run0 0 0 5 6 (163102426405524) false = box36647_13_gram676_left := by decide +kernel

private def box36647_13_gram676_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram676_run0 0 0 5 6 (163102426405524) true).map Grid.toRows)
private def box36647_13_gram676_right : Option (Grid 11) := box36647_13_gram676_rightRows.map Grid.ofRows
private theorem box36647_13_gram676_right_eq : splitChild? row36647Orientation.signs box36647_13_gram676_run0 0 0 5 6 (163102426405524) true = box36647_13_gram676_right := by decide +kernel

private def box36647_13_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram676_left.bind (run row36647Orientation.signs 5 0x615221a6a26542656152))).map Grid.toRows)
private def box36647_13_gram677_run0 : Option (Grid 11) := box36647_13_gram677_run0Rows.map Grid.ofRows
private theorem box36647_13_gram677_run0_eq : (box36647_13_gram676_left.bind (run row36647Orientation.signs 5 0x615221a6a26542656152)) = box36647_13_gram677_run0 := by decide +kernel

private theorem box36647_13_gram677_run : box36647_13_gram676_left.bind (run row36647Orientation.signs 5 0x615221a6a26542656152) = box36647_13_gram677_run0 :=
  box36647_13_gram677_run0_eq

private def box36647_13_gram677_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram677_run0 0 0 4 5 (14568752610477) false).map Grid.toRows)
private def box36647_13_gram677_left : Option (Grid 11) := box36647_13_gram677_leftRows.map Grid.ofRows
private theorem box36647_13_gram677_left_eq : splitChild? row36647Orientation.signs box36647_13_gram677_run0 0 0 4 5 (14568752610477) false = box36647_13_gram677_left := by decide +kernel

private def box36647_13_gram677_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram677_run0 0 0 4 5 (14568752610477) true).map Grid.toRows)
private def box36647_13_gram677_right : Option (Grid 11) := box36647_13_gram677_rightRows.map Grid.ofRows
private theorem box36647_13_gram677_right_eq : splitChild? row36647Orientation.signs box36647_13_gram677_run0 0 0 4 5 (14568752610477) true = box36647_13_gram677_right := by decide +kernel

private def box36647_13_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram677_left.bind (run row36647Orientation.signs 8 0x65a0a098a084a96498649054645250429041421040a88096a465a06586a498649564916490546452615260525042a0612150421086a4a052504240614210a46542659564605240525041))).map Grid.toRows)
private def box36647_13_gram678_run0 : Option (Grid 11) := box36647_13_gram678_run0Rows.map Grid.ofRows
private theorem box36647_13_gram678_run0_eq : (box36647_13_gram677_left.bind (run row36647Orientation.signs 8 0x65a0a098a084a96498649054645250429041421040a88096a465a06586a498649564916490546452615260525042a0612150421086a4a052504240614210a46542659564605240525041)) = box36647_13_gram678_run0 := by decide +kernel

private def box36647_13_gram678_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram678_run0.bind (run row36647Orientation.signs 8 0x65a0a098a084a96498649054645250429041421040a88096a465a06586a498649564916490546452615260525042a0612150421086a4a0525042))).map Grid.toRows)
private def box36647_13_gram678_run8 : Option (Grid 11) := box36647_13_gram678_run8Rows.map Grid.ofRows
private theorem box36647_13_gram678_run8_eq : (box36647_13_gram678_run0.bind (run row36647Orientation.signs 8 0x65a0a098a084a96498649054645250429041421040a88096a465a06586a498649564916490546452615260525042a0612150421086a4a0525042)) = box36647_13_gram678_run8 := by decide +kernel

private def box36647_13_gram678_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram678_run8.bind (run row36647Orientation.signs 8 0x65a0a098a084a96498649054645250429041421040a88096a465a06586a4986495649164905464526152))).map Grid.toRows)
private def box36647_13_gram678_run16 : Option (Grid 11) := box36647_13_gram678_run16Rows.map Grid.ofRows
private theorem box36647_13_gram678_run16_eq : (box36647_13_gram678_run8.bind (run row36647Orientation.signs 8 0x65a0a098a084a96498649054645250429041421040a88096a465a06586a4986495649164905464526152)) = box36647_13_gram678_run16 := by decide +kernel

private def box36647_13_gram678_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram678_run16.bind (run row36647Orientation.signs 8 0x65a0a098a084a96498649054645250429041421040a88096a465))).map Grid.toRows)
private def box36647_13_gram678_run24 : Option (Grid 11) := box36647_13_gram678_run24Rows.map Grid.ofRows
private theorem box36647_13_gram678_run24_eq : (box36647_13_gram678_run16.bind (run row36647Orientation.signs 8 0x65a0a098a084a96498649054645250429041421040a88096a465)) = box36647_13_gram678_run24 := by decide +kernel

private def box36647_13_gram678_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram678_run24.bind (run row36647Orientation.signs 5 0x65a0a098a084a9649864))).map Grid.toRows)
private def box36647_13_gram678_run32 : Option (Grid 11) := box36647_13_gram678_run32Rows.map Grid.ofRows
private theorem box36647_13_gram678_run32_eq : (box36647_13_gram678_run24.bind (run row36647Orientation.signs 5 0x65a0a098a084a9649864)) = box36647_13_gram678_run32 := by decide +kernel

private theorem box36647_13_gram678_run : box36647_13_gram677_left.bind (run row36647Orientation.signs 37 0x65a0a098a084a96498649054645250429041421040a88096a465a06586a498649564916490546452615260525042a0612150421086a4a052504240614210a46542659564605240525041) = box36647_13_gram678_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x65a0a098a084a96498649054645250429041421040a88096a465a06586a498649564916490546452615260525042a0612150421086a4a052504240614210a46542659564605240525041 box36647_13_gram678_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x65a0a098a084a96498649054645250429041421040a88096a465a06586a498649564916490546452615260525042a0612150421086a4a0525042 box36647_13_gram678_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x65a0a098a084a96498649054645250429041421040a88096a465a06586a4986495649164905464526152 box36647_13_gram678_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x65a0a098a084a96498649054645250429041421040a88096a465 box36647_13_gram678_run24_eq (box36647_13_gram678_run32_eq))))

def box36647_13_gram678 : Tree 11 := .close 37 0x65a0a098a084a96498649054645250429041421040a88096a465a06586a498649564916490546452615260525042a0612150421086a4a052504240614210a46542659564605240525041
private theorem box36647_13_gram678_checked : box36647_13_gram678.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram677_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram678_run (by decide +kernel)

private def box36647_13_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram677_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_13_gram679_run0 : Option (Grid 11) := box36647_13_gram679_run0Rows.map Grid.ofRows
private theorem box36647_13_gram679_run0_eq : (box36647_13_gram677_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_13_gram679_run0 := by decide +kernel

private theorem box36647_13_gram679_run : box36647_13_gram677_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_13_gram679_run0 :=
  box36647_13_gram679_run0_eq

def box36647_13_gram679 : Tree 11 := .close 2 0x65424251
private theorem box36647_13_gram679_checked : box36647_13_gram679.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram677_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram679_run (by decide +kernel)

def box36647_13_gram677 : Tree 11 := .split 5 0x615221a6a26542656152 4 5 (14568752610477) box36647_13_gram678 box36647_13_gram679
private theorem box36647_13_gram677_checked : box36647_13_gram677.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram676_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram677_run box36647_13_gram677_left_eq box36647_13_gram677_right_eq box36647_13_gram678_checked box36647_13_gram679_checked

private def box36647_13_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram676_right.bind (run row36647Orientation.signs 3 0x21a5a2654265))).map Grid.toRows)
private def box36647_13_gram680_run0 : Option (Grid 11) := box36647_13_gram680_run0Rows.map Grid.ofRows
private theorem box36647_13_gram680_run0_eq : (box36647_13_gram676_right.bind (run row36647Orientation.signs 3 0x21a5a2654265)) = box36647_13_gram680_run0 := by decide +kernel

private theorem box36647_13_gram680_run : box36647_13_gram676_right.bind (run row36647Orientation.signs 3 0x21a5a2654265) = box36647_13_gram680_run0 :=
  box36647_13_gram680_run0_eq

private def box36647_13_gram680_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram680_run0 0 0 4 5 (14568752610477) false).map Grid.toRows)
private def box36647_13_gram680_left : Option (Grid 11) := box36647_13_gram680_leftRows.map Grid.ofRows
private theorem box36647_13_gram680_left_eq : splitChild? row36647Orientation.signs box36647_13_gram680_run0 0 0 4 5 (14568752610477) false = box36647_13_gram680_left := by decide +kernel

private def box36647_13_gram680_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram680_run0 0 0 4 5 (14568752610477) true).map Grid.toRows)
private def box36647_13_gram680_right : Option (Grid 11) := box36647_13_gram680_rightRows.map Grid.ofRows
private theorem box36647_13_gram680_right_eq : splitChild? row36647Orientation.signs box36647_13_gram680_run0 0 0 4 5 (14568752610477) true = box36647_13_gram680_right := by decide +kernel

private def box36647_13_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram680_left.bind (run row36647Orientation.signs 8 0x65a0a098809686a4a084a96498649054645260525042421040a88096a465a06586a4986495649054645260525042421040a88096a0659864905460525042a0619041421086a421546152a0524052a465426595645041))).map Grid.toRows)
private def box36647_13_gram681_run0 : Option (Grid 11) := box36647_13_gram681_run0Rows.map Grid.ofRows
private theorem box36647_13_gram681_run0_eq : (box36647_13_gram680_left.bind (run row36647Orientation.signs 8 0x65a0a098809686a4a084a96498649054645260525042421040a88096a465a06586a4986495649054645260525042421040a88096a0659864905460525042a0619041421086a421546152a0524052a465426595645041)) = box36647_13_gram681_run0 := by decide +kernel

private def box36647_13_gram681_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram681_run0.bind (run row36647Orientation.signs 8 0x65a0a098809686a4a084a96498649054645260525042421040a88096a465a06586a4986495649054645260525042421040a88096a0659864905460525042a0619041421086a4))).map Grid.toRows)
private def box36647_13_gram681_run8 : Option (Grid 11) := box36647_13_gram681_run8Rows.map Grid.ofRows
private theorem box36647_13_gram681_run8_eq : (box36647_13_gram681_run0.bind (run row36647Orientation.signs 8 0x65a0a098809686a4a084a96498649054645260525042421040a88096a465a06586a4986495649054645260525042421040a88096a0659864905460525042a0619041421086a4)) = box36647_13_gram681_run8 := by decide +kernel

private def box36647_13_gram681_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram681_run8.bind (run row36647Orientation.signs 8 0x65a0a098809686a4a084a96498649054645260525042421040a88096a465a06586a4986495649054645260525042421040a88096a065))).map Grid.toRows)
private def box36647_13_gram681_run16 : Option (Grid 11) := box36647_13_gram681_run16Rows.map Grid.ofRows
private theorem box36647_13_gram681_run16_eq : (box36647_13_gram681_run8.bind (run row36647Orientation.signs 8 0x65a0a098809686a4a084a96498649054645260525042421040a88096a465a06586a4986495649054645260525042421040a88096a065)) = box36647_13_gram681_run16 := by decide +kernel

private def box36647_13_gram681_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram681_run16.bind (run row36647Orientation.signs 8 0x65a0a098809686a4a084a96498649054645260525042421040a88096a465a06586a498649564))).map Grid.toRows)
private def box36647_13_gram681_run24 : Option (Grid 11) := box36647_13_gram681_run24Rows.map Grid.ofRows
private theorem box36647_13_gram681_run24_eq : (box36647_13_gram681_run16.bind (run row36647Orientation.signs 8 0x65a0a098809686a4a084a96498649054645260525042421040a88096a465a06586a498649564)) = box36647_13_gram681_run24 := by decide +kernel

private def box36647_13_gram681_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram681_run24.bind (run row36647Orientation.signs 8 0x65a0a098809686a4a084a96498649054645260525042))).map Grid.toRows)
private def box36647_13_gram681_run32 : Option (Grid 11) := box36647_13_gram681_run32Rows.map Grid.ofRows
private theorem box36647_13_gram681_run32_eq : (box36647_13_gram681_run24.bind (run row36647Orientation.signs 8 0x65a0a098809686a4a084a96498649054645260525042)) = box36647_13_gram681_run32 := by decide +kernel

private def box36647_13_gram681_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram681_run32.bind (run row36647Orientation.signs 3 0x65a0a0988096))).map Grid.toRows)
private def box36647_13_gram681_run40 : Option (Grid 11) := box36647_13_gram681_run40Rows.map Grid.ofRows
private theorem box36647_13_gram681_run40_eq : (box36647_13_gram681_run32.bind (run row36647Orientation.signs 3 0x65a0a0988096)) = box36647_13_gram681_run40 := by decide +kernel

private theorem box36647_13_gram681_run : box36647_13_gram680_left.bind (run row36647Orientation.signs 43 0x65a0a098809686a4a084a96498649054645260525042421040a88096a465a06586a4986495649054645260525042421040a88096a0659864905460525042a0619041421086a421546152a0524052a465426595645041) = box36647_13_gram681_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x65a0a098809686a4a084a96498649054645260525042421040a88096a465a06586a4986495649054645260525042421040a88096a0659864905460525042a0619041421086a421546152a0524052a465426595645041 box36647_13_gram681_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x65a0a098809686a4a084a96498649054645260525042421040a88096a465a06586a4986495649054645260525042421040a88096a0659864905460525042a0619041421086a4 box36647_13_gram681_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x65a0a098809686a4a084a96498649054645260525042421040a88096a465a06586a4986495649054645260525042421040a88096a065 box36647_13_gram681_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x65a0a098809686a4a084a96498649054645260525042421040a88096a465a06586a498649564 box36647_13_gram681_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x65a0a098809686a4a084a96498649054645260525042 box36647_13_gram681_run32_eq (box36647_13_gram681_run40_eq)))))

def box36647_13_gram681 : Tree 11 := .close 43 0x65a0a098809686a4a084a96498649054645260525042421040a88096a465a06586a4986495649054645260525042421040a88096a0659864905460525042a0619041421086a421546152a0524052a465426595645041
private theorem box36647_13_gram681_checked : box36647_13_gram681.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram680_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram681_run (by decide +kernel)

private def box36647_13_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram680_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_13_gram682_run0 : Option (Grid 11) := box36647_13_gram682_run0Rows.map Grid.ofRows
private theorem box36647_13_gram682_run0_eq : (box36647_13_gram680_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_13_gram682_run0 := by decide +kernel

private theorem box36647_13_gram682_run : box36647_13_gram680_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_13_gram682_run0 :=
  box36647_13_gram682_run0_eq

def box36647_13_gram682 : Tree 11 := .close 2 0x65424251
private theorem box36647_13_gram682_checked : box36647_13_gram682.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram680_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram682_run (by decide +kernel)

def box36647_13_gram680 : Tree 11 := .split 3 0x21a5a2654265 4 5 (14568752610477) box36647_13_gram681 box36647_13_gram682
private theorem box36647_13_gram680_checked : box36647_13_gram680.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram676_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram680_run box36647_13_gram680_left_eq box36647_13_gram680_right_eq box36647_13_gram681_checked box36647_13_gram682_checked

def box36647_13_gram676 : Tree 11 := .split 1 0x6194 5 6 (163102426405524) box36647_13_gram677 box36647_13_gram680
private theorem box36647_13_gram676_checked : box36647_13_gram676.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram675_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram676_run box36647_13_gram676_left_eq box36647_13_gram676_right_eq box36647_13_gram677_checked box36647_13_gram680_checked

private def box36647_13_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram675_right.bind (run row36647Orientation.signs 8 0x6542421040616152605250614051604121506152504240512150504242656194))).map Grid.toRows)
private def box36647_13_gram683_run0 : Option (Grid 11) := box36647_13_gram683_run0Rows.map Grid.ofRows
private theorem box36647_13_gram683_run0_eq : (box36647_13_gram675_right.bind (run row36647Orientation.signs 8 0x6542421040616152605250614051604121506152504240512150504242656194)) = box36647_13_gram683_run0 := by decide +kernel

private def box36647_13_gram683_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram683_run0.bind (run row36647Orientation.signs 8 0x65424210406161526052506140516041))).map Grid.toRows)
private def box36647_13_gram683_run8 : Option (Grid 11) := box36647_13_gram683_run8Rows.map Grid.ofRows
private theorem box36647_13_gram683_run8_eq : (box36647_13_gram683_run0.bind (run row36647Orientation.signs 8 0x65424210406161526052506140516041)) = box36647_13_gram683_run8 := by decide +kernel

private theorem box36647_13_gram683_run : box36647_13_gram675_right.bind (run row36647Orientation.signs 16 0x6542421040616152605250614051604121506152504240512150504242656194) = box36647_13_gram683_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x6542421040616152605250614051604121506152504240512150504242656194 box36647_13_gram683_run0_eq (box36647_13_gram683_run8_eq)

def box36647_13_gram683 : Tree 11 := .close 16 0x6542421040616152605250614051604121506152504240512150504242656194
private theorem box36647_13_gram683_checked : box36647_13_gram683.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram675_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram683_run (by decide +kernel)

def box36647_13_gram675 : Tree 11 := .split 3 0x915442514051 4 6 (-125969007956764) box36647_13_gram676 box36647_13_gram683
private theorem box36647_13_gram675_checked : box36647_13_gram675.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram674_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram675_run box36647_13_gram675_left_eq box36647_13_gram675_right_eq box36647_13_gram676_checked box36647_13_gram683_checked

private def box36647_13_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram674_right.bind (run row36647Orientation.signs 7 0x526464526542426542a6a4654251))).map Grid.toRows)
private def box36647_13_gram684_run0 : Option (Grid 11) := box36647_13_gram684_run0Rows.map Grid.ofRows
private theorem box36647_13_gram684_run0_eq : (box36647_13_gram674_right.bind (run row36647Orientation.signs 7 0x526464526542426542a6a4654251)) = box36647_13_gram684_run0 := by decide +kernel

private theorem box36647_13_gram684_run : box36647_13_gram674_right.bind (run row36647Orientation.signs 7 0x526464526542426542a6a4654251) = box36647_13_gram684_run0 :=
  box36647_13_gram684_run0_eq

def box36647_13_gram684 : Tree 11 := .close 7 0x526464526542426542a6a4654251
private theorem box36647_13_gram684_checked : box36647_13_gram684.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram674_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram684_run (by decide +kernel)

def box36647_13_gram674 : Tree 11 := .split 5 0x42a621a5a26550626052 4 5 (26946558760064) box36647_13_gram675 box36647_13_gram684
private theorem box36647_13_gram674_checked : box36647_13_gram674.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram673_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram674_run box36647_13_gram674_left_eq box36647_13_gram674_right_eq box36647_13_gram675_checked box36647_13_gram684_checked

private def box36647_13_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram673_right.bind (run row36647Orientation.signs 7 0x76a5a752615295a6429621a5a265))).map Grid.toRows)
private def box36647_13_gram685_run0 : Option (Grid 11) := box36647_13_gram685_run0Rows.map Grid.ofRows
private theorem box36647_13_gram685_run0_eq : (box36647_13_gram673_right.bind (run row36647Orientation.signs 7 0x76a5a752615295a6429621a5a265)) = box36647_13_gram685_run0 := by decide +kernel

private theorem box36647_13_gram685_run : box36647_13_gram673_right.bind (run row36647Orientation.signs 7 0x76a5a752615295a6429621a5a265) = box36647_13_gram685_run0 :=
  box36647_13_gram685_run0_eq

private def box36647_13_gram685_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram685_run0 0 0 4 5 (26946558760064) false).map Grid.toRows)
private def box36647_13_gram685_left : Option (Grid 11) := box36647_13_gram685_leftRows.map Grid.ofRows
private theorem box36647_13_gram685_left_eq : splitChild? row36647Orientation.signs box36647_13_gram685_run0 0 0 4 5 (26946558760064) false = box36647_13_gram685_left := by decide +kernel

private def box36647_13_gram685_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram685_run0 0 0 4 5 (26946558760064) true).map Grid.toRows)
private def box36647_13_gram685_right : Option (Grid 11) := box36647_13_gram685_rightRows.map Grid.ofRows
private theorem box36647_13_gram685_right_eq : splitChild? row36647Orientation.signs box36647_13_gram685_run0 0 0 4 5 (26946558760064) true = box36647_13_gram685_right := by decide +kernel

private def box36647_13_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram685_left.bind (run row36647Orientation.signs 5 0x42a6a465a45142514051))).map Grid.toRows)
private def box36647_13_gram686_run0 : Option (Grid 11) := box36647_13_gram686_run0Rows.map Grid.ofRows
private theorem box36647_13_gram686_run0_eq : (box36647_13_gram685_left.bind (run row36647Orientation.signs 5 0x42a6a465a45142514051)) = box36647_13_gram686_run0 := by decide +kernel

private theorem box36647_13_gram686_run : box36647_13_gram685_left.bind (run row36647Orientation.signs 5 0x42a6a465a45142514051) = box36647_13_gram686_run0 :=
  box36647_13_gram686_run0_eq

private def box36647_13_gram686_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram686_run0 0 0 4 6 (-125969007956764) false).map Grid.toRows)
private def box36647_13_gram686_left : Option (Grid 11) := box36647_13_gram686_leftRows.map Grid.ofRows
private theorem box36647_13_gram686_left_eq : splitChild? row36647Orientation.signs box36647_13_gram686_run0 0 0 4 6 (-125969007956764) false = box36647_13_gram686_left := by decide +kernel

private def box36647_13_gram686_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram686_run0 0 0 4 6 (-125969007956764) true).map Grid.toRows)
private def box36647_13_gram686_right : Option (Grid 11) := box36647_13_gram686_rightRows.map Grid.ofRows
private theorem box36647_13_gram686_right_eq : splitChild? row36647Orientation.signs box36647_13_gram686_run0 0 0 4 6 (-125969007956764) true = box36647_13_gram686_right := by decide +kernel

private theorem box36647_13_gram687_run : box36647_13_gram686_left.bind (run row36647Orientation.signs 0 0x0) = box36647_13_gram686_left :=
  run_from_zero row36647Orientation.signs 0 box36647_13_gram686_left

private def box36647_13_gram687_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram686_left 0 0 5 6 (187858038704699) false).map Grid.toRows)
private def box36647_13_gram687_left : Option (Grid 11) := box36647_13_gram687_leftRows.map Grid.ofRows
private theorem box36647_13_gram687_left_eq : splitChild? row36647Orientation.signs box36647_13_gram686_left 0 0 5 6 (187858038704699) false = box36647_13_gram687_left := by decide +kernel

private def box36647_13_gram687_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram686_left 0 0 5 6 (187858038704699) true).map Grid.toRows)
private def box36647_13_gram687_right : Option (Grid 11) := box36647_13_gram687_rightRows.map Grid.ofRows
private theorem box36647_13_gram687_right_eq : splitChild? row36647Orientation.signs box36647_13_gram686_left 0 0 5 6 (187858038704699) true = box36647_13_gram687_right := by decide +kernel

private def box36647_13_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram687_left.bind (run row36647Orientation.signs 8 0x986476a586a4a75243a8a465a2654265))).map Grid.toRows)
private def box36647_13_gram688_run0 : Option (Grid 11) := box36647_13_gram688_run0Rows.map Grid.ofRows
private theorem box36647_13_gram688_run0_eq : (box36647_13_gram687_left.bind (run row36647Orientation.signs 8 0x986476a586a4a75243a8a465a2654265)) = box36647_13_gram688_run0 := by decide +kernel

private theorem box36647_13_gram688_run : box36647_13_gram687_left.bind (run row36647Orientation.signs 8 0x986476a586a4a75243a8a465a2654265) = box36647_13_gram688_run0 :=
  box36647_13_gram688_run0_eq

private def box36647_13_gram688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram688_run0 0 0 4 5 (14568752610477) false).map Grid.toRows)
private def box36647_13_gram688_left : Option (Grid 11) := box36647_13_gram688_leftRows.map Grid.ofRows
private theorem box36647_13_gram688_left_eq : splitChild? row36647Orientation.signs box36647_13_gram688_run0 0 0 4 5 (14568752610477) false = box36647_13_gram688_left := by decide +kernel

private def box36647_13_gram688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram688_run0 0 0 4 5 (14568752610477) true).map Grid.toRows)
private def box36647_13_gram688_right : Option (Grid 11) := box36647_13_gram688_rightRows.map Grid.ofRows
private theorem box36647_13_gram688_right_eq : splitChild? row36647Orientation.signs box36647_13_gram688_run0 0 0 4 5 (14568752610477) true = box36647_13_gram688_right := by decide +kernel

private def box36647_13_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram688_left.bind (run row36647Orientation.signs 8 0xa48282304210809682a432a1405190413270316063846052421043a8504270614051a32131606384421043a8a321327031602150317671659054637261526052504270614051215042106384605250424051421082a982a6716586a46194a96491546152405250424210a465426595642154405242515041))).map Grid.toRows)
private def box36647_13_gram689_run0 : Option (Grid 11) := box36647_13_gram689_run0Rows.map Grid.ofRows
private theorem box36647_13_gram689_run0_eq : (box36647_13_gram688_left.bind (run row36647Orientation.signs 8 0xa48282304210809682a432a1405190413270316063846052421043a8504270614051a32131606384421043a8a321327031602150317671659054637261526052504270614051215042106384605250424051421082a982a6716586a46194a96491546152405250424210a465426595642154405242515041)) = box36647_13_gram689_run0 := by decide +kernel

private def box36647_13_gram689_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram689_run0.bind (run row36647Orientation.signs 8 0xa48282304210809682a432a1405190413270316063846052421043a8504270614051a32131606384421043a8a321327031602150317671659054637261526052504270614051215042106384605250424051421082a982a6716586a46194a9649154615240525042))).map Grid.toRows)
private def box36647_13_gram689_run8 : Option (Grid 11) := box36647_13_gram689_run8Rows.map Grid.ofRows
private theorem box36647_13_gram689_run8_eq : (box36647_13_gram689_run0.bind (run row36647Orientation.signs 8 0xa48282304210809682a432a1405190413270316063846052421043a8504270614051a32131606384421043a8a321327031602150317671659054637261526052504270614051215042106384605250424051421082a982a6716586a46194a9649154615240525042)) = box36647_13_gram689_run8 := by decide +kernel

private def box36647_13_gram689_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram689_run8.bind (run row36647Orientation.signs 8 0xa48282304210809682a432a1405190413270316063846052421043a8504270614051a32131606384421043a8a321327031602150317671659054637261526052504270614051215042106384605250424051421082a982a6))).map Grid.toRows)
private def box36647_13_gram689_run16 : Option (Grid 11) := box36647_13_gram689_run16Rows.map Grid.ofRows
private theorem box36647_13_gram689_run16_eq : (box36647_13_gram689_run8.bind (run row36647Orientation.signs 8 0xa48282304210809682a432a1405190413270316063846052421043a8504270614051a32131606384421043a8a321327031602150317671659054637261526052504270614051215042106384605250424051421082a982a6)) = box36647_13_gram689_run16 := by decide +kernel

private def box36647_13_gram689_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram689_run16.bind (run row36647Orientation.signs 8 0xa48282304210809682a432a1405190413270316063846052421043a8504270614051a32131606384421043a8a3213270316021503176716590546372615260525042706140512150))).map Grid.toRows)
private def box36647_13_gram689_run24 : Option (Grid 11) := box36647_13_gram689_run24Rows.map Grid.ofRows
private theorem box36647_13_gram689_run24_eq : (box36647_13_gram689_run16.bind (run row36647Orientation.signs 8 0xa48282304210809682a432a1405190413270316063846052421043a8504270614051a32131606384421043a8a3213270316021503176716590546372615260525042706140512150)) = box36647_13_gram689_run24 := by decide +kernel

private def box36647_13_gram689_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram689_run24.bind (run row36647Orientation.signs 8 0xa48282304210809682a432a1405190413270316063846052421043a8504270614051a32131606384421043a8a32132703160215031767165))).map Grid.toRows)
private def box36647_13_gram689_run32 : Option (Grid 11) := box36647_13_gram689_run32Rows.map Grid.ofRows
private theorem box36647_13_gram689_run32_eq : (box36647_13_gram689_run24.bind (run row36647Orientation.signs 8 0xa48282304210809682a432a1405190413270316063846052421043a8504270614051a32131606384421043a8a32132703160215031767165)) = box36647_13_gram689_run32 := by decide +kernel

private def box36647_13_gram689_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram689_run32.bind (run row36647Orientation.signs 8 0xa48282304210809682a432a1405190413270316063846052421043a8504270614051a32131606384))).map Grid.toRows)
private def box36647_13_gram689_run40 : Option (Grid 11) := box36647_13_gram689_run40Rows.map Grid.ofRows
private theorem box36647_13_gram689_run40_eq : (box36647_13_gram689_run32.bind (run row36647Orientation.signs 8 0xa48282304210809682a432a1405190413270316063846052421043a8504270614051a32131606384)) = box36647_13_gram689_run40 := by decide +kernel

private def box36647_13_gram689_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram689_run40.bind (run row36647Orientation.signs 8 0xa48282304210809682a432a1405190413270316063846052))).map Grid.toRows)
private def box36647_13_gram689_run48 : Option (Grid 11) := box36647_13_gram689_run48Rows.map Grid.ofRows
private theorem box36647_13_gram689_run48_eq : (box36647_13_gram689_run40.bind (run row36647Orientation.signs 8 0xa48282304210809682a432a1405190413270316063846052)) = box36647_13_gram689_run48 := by decide +kernel

private def box36647_13_gram689_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram689_run48.bind (run row36647Orientation.signs 4 0xa482823042108096))).map Grid.toRows)
private def box36647_13_gram689_run56 : Option (Grid 11) := box36647_13_gram689_run56Rows.map Grid.ofRows
private theorem box36647_13_gram689_run56_eq : (box36647_13_gram689_run48.bind (run row36647Orientation.signs 4 0xa482823042108096)) = box36647_13_gram689_run56 := by decide +kernel

private theorem box36647_13_gram689_run : box36647_13_gram688_left.bind (run row36647Orientation.signs 60 0xa48282304210809682a432a1405190413270316063846052421043a8504270614051a32131606384421043a8a321327031602150317671659054637261526052504270614051215042106384605250424051421082a982a6716586a46194a96491546152405250424210a465426595642154405242515041) = box36647_13_gram689_run56 :=
  run_from_eq row36647Orientation.signs 8 52 0xa48282304210809682a432a1405190413270316063846052421043a8504270614051a32131606384421043a8a321327031602150317671659054637261526052504270614051215042106384605250424051421082a982a6716586a46194a96491546152405250424210a465426595642154405242515041 box36647_13_gram689_run0_eq (run_from_eq row36647Orientation.signs 8 44 0xa48282304210809682a432a1405190413270316063846052421043a8504270614051a32131606384421043a8a321327031602150317671659054637261526052504270614051215042106384605250424051421082a982a6716586a46194a9649154615240525042 box36647_13_gram689_run8_eq (run_from_eq row36647Orientation.signs 8 36 0xa48282304210809682a432a1405190413270316063846052421043a8504270614051a32131606384421043a8a321327031602150317671659054637261526052504270614051215042106384605250424051421082a982a6 box36647_13_gram689_run16_eq (run_from_eq row36647Orientation.signs 8 28 0xa48282304210809682a432a1405190413270316063846052421043a8504270614051a32131606384421043a8a3213270316021503176716590546372615260525042706140512150 box36647_13_gram689_run24_eq (run_from_eq row36647Orientation.signs 8 20 0xa48282304210809682a432a1405190413270316063846052421043a8504270614051a32131606384421043a8a32132703160215031767165 box36647_13_gram689_run32_eq (run_from_eq row36647Orientation.signs 8 12 0xa48282304210809682a432a1405190413270316063846052421043a8504270614051a32131606384 box36647_13_gram689_run40_eq (run_from_eq row36647Orientation.signs 8 4 0xa48282304210809682a432a1405190413270316063846052 box36647_13_gram689_run48_eq (box36647_13_gram689_run56_eq)))))))

def box36647_13_gram689 : Tree 11 := .close 60 0xa48282304210809682a432a1405190413270316063846052421043a8504270614051a32131606384421043a8a321327031602150317671659054637261526052504270614051215042106384605250424051421082a982a6716586a46194a96491546152405250424210a465426595642154405242515041
private theorem box36647_13_gram689_checked : box36647_13_gram689.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram688_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram689_run (by decide +kernel)

private def box36647_13_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram688_right.bind (run row36647Orientation.signs 2 0x52644251))).map Grid.toRows)
private def box36647_13_gram690_run0 : Option (Grid 11) := box36647_13_gram690_run0Rows.map Grid.ofRows
private theorem box36647_13_gram690_run0_eq : (box36647_13_gram688_right.bind (run row36647Orientation.signs 2 0x52644251)) = box36647_13_gram690_run0 := by decide +kernel

private theorem box36647_13_gram690_run : box36647_13_gram688_right.bind (run row36647Orientation.signs 2 0x52644251) = box36647_13_gram690_run0 :=
  box36647_13_gram690_run0_eq

def box36647_13_gram690 : Tree 11 := .close 2 0x52644251
private theorem box36647_13_gram690_checked : box36647_13_gram690.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram688_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram690_run (by decide +kernel)

def box36647_13_gram688 : Tree 11 := .split 8 0x986476a586a4a75243a8a465a2654265 4 5 (14568752610477) box36647_13_gram689 box36647_13_gram690
private theorem box36647_13_gram688_checked : box36647_13_gram688.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram687_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram688_run box36647_13_gram688_left_eq box36647_13_gram688_right_eq box36647_13_gram689_checked box36647_13_gram690_checked

private def box36647_13_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram687_right.bind (run row36647Orientation.signs 8 0xa210a1757165a0838043a372a072615232a13270312043a82175a37232a17041a321a02132703176217676a5a17571656372a75276526152a05270413270217676a572a574956175a765a4657465a26571657652))).map Grid.toRows)
private def box36647_13_gram691_run0 : Option (Grid 11) := box36647_13_gram691_run0Rows.map Grid.ofRows
private theorem box36647_13_gram691_run0_eq : (box36647_13_gram687_right.bind (run row36647Orientation.signs 8 0xa210a1757165a0838043a372a072615232a13270312043a82175a37232a17041a321a02132703176217676a5a17571656372a75276526152a05270413270217676a572a574956175a765a4657465a26571657652)) = box36647_13_gram691_run0 := by decide +kernel

private def box36647_13_gram691_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram691_run0.bind (run row36647Orientation.signs 8 0xa210a1757165a0838043a372a072615232a13270312043a82175a37232a17041a321a02132703176217676a5a17571656372a75276526152a05270413270217676a572a5))).map Grid.toRows)
private def box36647_13_gram691_run8 : Option (Grid 11) := box36647_13_gram691_run8Rows.map Grid.ofRows
private theorem box36647_13_gram691_run8_eq : (box36647_13_gram691_run0.bind (run row36647Orientation.signs 8 0xa210a1757165a0838043a372a072615232a13270312043a82175a37232a17041a321a02132703176217676a5a17571656372a75276526152a05270413270217676a572a5)) = box36647_13_gram691_run8 := by decide +kernel

private def box36647_13_gram691_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram691_run8.bind (run row36647Orientation.signs 8 0xa210a1757165a0838043a372a072615232a13270312043a82175a37232a17041a321a02132703176217676a5a17571656372a752))).map Grid.toRows)
private def box36647_13_gram691_run16 : Option (Grid 11) := box36647_13_gram691_run16Rows.map Grid.ofRows
private theorem box36647_13_gram691_run16_eq : (box36647_13_gram691_run8.bind (run row36647Orientation.signs 8 0xa210a1757165a0838043a372a072615232a13270312043a82175a37232a17041a321a02132703176217676a5a17571656372a752)) = box36647_13_gram691_run16 := by decide +kernel

private def box36647_13_gram691_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram691_run16.bind (run row36647Orientation.signs 8 0xa210a1757165a0838043a372a072615232a13270312043a82175a37232a17041a321a021))).map Grid.toRows)
private def box36647_13_gram691_run24 : Option (Grid 11) := box36647_13_gram691_run24Rows.map Grid.ofRows
private theorem box36647_13_gram691_run24_eq : (box36647_13_gram691_run16.bind (run row36647Orientation.signs 8 0xa210a1757165a0838043a372a072615232a13270312043a82175a37232a17041a321a021)) = box36647_13_gram691_run24 := by decide +kernel

private def box36647_13_gram691_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram691_run24.bind (run row36647Orientation.signs 8 0xa210a1757165a0838043a372a072615232a13270))).map Grid.toRows)
private def box36647_13_gram691_run32 : Option (Grid 11) := box36647_13_gram691_run32Rows.map Grid.ofRows
private theorem box36647_13_gram691_run32_eq : (box36647_13_gram691_run24.bind (run row36647Orientation.signs 8 0xa210a1757165a0838043a372a072615232a13270)) = box36647_13_gram691_run32 := by decide +kernel

private def box36647_13_gram691_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram691_run32.bind (run row36647Orientation.signs 2 0xa210a175))).map Grid.toRows)
private def box36647_13_gram691_run40 : Option (Grid 11) := box36647_13_gram691_run40Rows.map Grid.ofRows
private theorem box36647_13_gram691_run40_eq : (box36647_13_gram691_run32.bind (run row36647Orientation.signs 2 0xa210a175)) = box36647_13_gram691_run40 := by decide +kernel

private theorem box36647_13_gram691_run : box36647_13_gram687_right.bind (run row36647Orientation.signs 42 0xa210a1757165a0838043a372a072615232a13270312043a82175a37232a17041a321a02132703176217676a5a17571656372a75276526152a05270413270217676a572a574956175a765a4657465a26571657652) = box36647_13_gram691_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0xa210a1757165a0838043a372a072615232a13270312043a82175a37232a17041a321a02132703176217676a5a17571656372a75276526152a05270413270217676a572a574956175a765a4657465a26571657652 box36647_13_gram691_run0_eq (run_from_eq row36647Orientation.signs 8 26 0xa210a1757165a0838043a372a072615232a13270312043a82175a37232a17041a321a02132703176217676a5a17571656372a75276526152a05270413270217676a572a5 box36647_13_gram691_run8_eq (run_from_eq row36647Orientation.signs 8 18 0xa210a1757165a0838043a372a072615232a13270312043a82175a37232a17041a321a02132703176217676a5a17571656372a752 box36647_13_gram691_run16_eq (run_from_eq row36647Orientation.signs 8 10 0xa210a1757165a0838043a372a072615232a13270312043a82175a37232a17041a321a021 box36647_13_gram691_run24_eq (run_from_eq row36647Orientation.signs 8 2 0xa210a1757165a0838043a372a072615232a13270 box36647_13_gram691_run32_eq (box36647_13_gram691_run40_eq)))))

def box36647_13_gram691 : Tree 11 := .close 42 0xa210a1757165a0838043a372a072615232a13270312043a82175a37232a17041a321a02132703176217676a5a17571656372a75276526152a05270413270217676a572a574956175a765a4657465a26571657652
private theorem box36647_13_gram691_checked : box36647_13_gram691.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram687_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram691_run (by decide +kernel)

def box36647_13_gram687 : Tree 11 := .split 0 0x0 5 6 (187858038704699) box36647_13_gram688 box36647_13_gram691
private theorem box36647_13_gram687_checked : box36647_13_gram687.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram686_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram687_run box36647_13_gram687_left_eq box36647_13_gram687_right_eq box36647_13_gram688_checked box36647_13_gram691_checked

private def box36647_13_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram686_right.bind (run row36647Orientation.signs 3 0x615221544265))).map Grid.toRows)
private def box36647_13_gram692_run0 : Option (Grid 11) := box36647_13_gram692_run0Rows.map Grid.ofRows
private theorem box36647_13_gram692_run0_eq : (box36647_13_gram686_right.bind (run row36647Orientation.signs 3 0x615221544265)) = box36647_13_gram692_run0 := by decide +kernel

private theorem box36647_13_gram692_run : box36647_13_gram686_right.bind (run row36647Orientation.signs 3 0x615221544265) = box36647_13_gram692_run0 :=
  box36647_13_gram692_run0_eq

private def box36647_13_gram692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram692_run0 0 0 4 6 (-113591201807177) false).map Grid.toRows)
private def box36647_13_gram692_left : Option (Grid 11) := box36647_13_gram692_leftRows.map Grid.ofRows
private theorem box36647_13_gram692_left_eq : splitChild? row36647Orientation.signs box36647_13_gram692_run0 0 0 4 6 (-113591201807177) false = box36647_13_gram692_left := by decide +kernel

private def box36647_13_gram692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram692_run0 0 0 4 6 (-113591201807177) true).map Grid.toRows)
private def box36647_13_gram692_right : Option (Grid 11) := box36647_13_gram692_rightRows.map Grid.ofRows
private theorem box36647_13_gram692_right_eq : splitChild? row36647Orientation.signs box36647_13_gram692_run0 0 0 4 6 (-113591201807177) true = box36647_13_gram692_right := by decide +kernel

private def box36647_13_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram692_left.bind (run row36647Orientation.signs 5 0x86a461949154a4659564))).map Grid.toRows)
private def box36647_13_gram693_run0 : Option (Grid 11) := box36647_13_gram693_run0Rows.map Grid.ofRows
private theorem box36647_13_gram693_run0_eq : (box36647_13_gram692_left.bind (run row36647Orientation.signs 5 0x86a461949154a4659564)) = box36647_13_gram693_run0 := by decide +kernel

private theorem box36647_13_gram693_run : box36647_13_gram692_left.bind (run row36647Orientation.signs 5 0x86a461949154a4659564) = box36647_13_gram693_run0 :=
  box36647_13_gram693_run0_eq

private def box36647_13_gram693_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram693_run0 0 0 5 6 (187858038704699) false).map Grid.toRows)
private def box36647_13_gram693_left : Option (Grid 11) := box36647_13_gram693_leftRows.map Grid.ofRows
private theorem box36647_13_gram693_left_eq : splitChild? row36647Orientation.signs box36647_13_gram693_run0 0 0 5 6 (187858038704699) false = box36647_13_gram693_left := by decide +kernel

private def box36647_13_gram693_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram693_run0 0 0 5 6 (187858038704699) true).map Grid.toRows)
private def box36647_13_gram693_right : Option (Grid 11) := box36647_13_gram693_rightRows.map Grid.ofRows
private theorem box36647_13_gram693_right_eq : splitChild? row36647Orientation.signs box36647_13_gram693_run0 0 0 5 6 (187858038704699) true = box36647_13_gram693_right := by decide +kernel

private def box36647_13_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram693_left.bind (run row36647Orientation.signs 8 0x654242104061605140516152504242652165619491646152))).map Grid.toRows)
private def box36647_13_gram694_run0 : Option (Grid 11) := box36647_13_gram694_run0Rows.map Grid.ofRows
private theorem box36647_13_gram694_run0_eq : (box36647_13_gram693_left.bind (run row36647Orientation.signs 8 0x654242104061605140516152504242652165619491646152)) = box36647_13_gram694_run0 := by decide +kernel

private def box36647_13_gram694_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram694_run0.bind (run row36647Orientation.signs 4 0x6542421040616051))).map Grid.toRows)
private def box36647_13_gram694_run8 : Option (Grid 11) := box36647_13_gram694_run8Rows.map Grid.ofRows
private theorem box36647_13_gram694_run8_eq : (box36647_13_gram694_run0.bind (run row36647Orientation.signs 4 0x6542421040616051)) = box36647_13_gram694_run8 := by decide +kernel

private theorem box36647_13_gram694_run : box36647_13_gram693_left.bind (run row36647Orientation.signs 12 0x654242104061605140516152504242652165619491646152) = box36647_13_gram694_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x654242104061605140516152504242652165619491646152 box36647_13_gram694_run0_eq (box36647_13_gram694_run8_eq)

def box36647_13_gram694 : Tree 11 := .close 12 0x654242104061605140516152504242652165619491646152
private theorem box36647_13_gram694_checked : box36647_13_gram694.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram693_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram694_run (by decide +kernel)

private def box36647_13_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram693_right.bind (run row36647Orientation.signs 8 0x402121a0a210a083a372a072a0617041a32132703176807676a5a1752175716586a461948764915463726072a75276526152a0527041217676a572a57495a765a465a265426571659564))).map Grid.toRows)
private def box36647_13_gram695_run0 : Option (Grid 11) := box36647_13_gram695_run0Rows.map Grid.ofRows
private theorem box36647_13_gram695_run0_eq : (box36647_13_gram693_right.bind (run row36647Orientation.signs 8 0x402121a0a210a083a372a072a0617041a32132703176807676a5a1752175716586a461948764915463726072a75276526152a0527041217676a572a57495a765a465a265426571659564)) = box36647_13_gram695_run0 := by decide +kernel

private def box36647_13_gram695_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram695_run0.bind (run row36647Orientation.signs 8 0x402121a0a210a083a372a072a0617041a32132703176807676a5a1752175716586a461948764915463726072a75276526152a0527041217676a5))).map Grid.toRows)
private def box36647_13_gram695_run8 : Option (Grid 11) := box36647_13_gram695_run8Rows.map Grid.ofRows
private theorem box36647_13_gram695_run8_eq : (box36647_13_gram695_run0.bind (run row36647Orientation.signs 8 0x402121a0a210a083a372a072a0617041a32132703176807676a5a1752175716586a461948764915463726072a75276526152a0527041217676a5)) = box36647_13_gram695_run8 := by decide +kernel

private def box36647_13_gram695_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram695_run8.bind (run row36647Orientation.signs 8 0x402121a0a210a083a372a072a0617041a32132703176807676a5a1752175716586a46194876491546372))).map Grid.toRows)
private def box36647_13_gram695_run16 : Option (Grid 11) := box36647_13_gram695_run16Rows.map Grid.ofRows
private theorem box36647_13_gram695_run16_eq : (box36647_13_gram695_run8.bind (run row36647Orientation.signs 8 0x402121a0a210a083a372a072a0617041a32132703176807676a5a1752175716586a46194876491546372)) = box36647_13_gram695_run16 := by decide +kernel

private def box36647_13_gram695_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram695_run16.bind (run row36647Orientation.signs 8 0x402121a0a210a083a372a072a0617041a32132703176807676a5))).map Grid.toRows)
private def box36647_13_gram695_run24 : Option (Grid 11) := box36647_13_gram695_run24Rows.map Grid.ofRows
private theorem box36647_13_gram695_run24_eq : (box36647_13_gram695_run16.bind (run row36647Orientation.signs 8 0x402121a0a210a083a372a072a0617041a32132703176807676a5)) = box36647_13_gram695_run24 := by decide +kernel

private def box36647_13_gram695_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram695_run24.bind (run row36647Orientation.signs 5 0x402121a0a210a083a372))).map Grid.toRows)
private def box36647_13_gram695_run32 : Option (Grid 11) := box36647_13_gram695_run32Rows.map Grid.ofRows
private theorem box36647_13_gram695_run32_eq : (box36647_13_gram695_run24.bind (run row36647Orientation.signs 5 0x402121a0a210a083a372)) = box36647_13_gram695_run32 := by decide +kernel

private theorem box36647_13_gram695_run : box36647_13_gram693_right.bind (run row36647Orientation.signs 37 0x402121a0a210a083a372a072a0617041a32132703176807676a5a1752175716586a461948764915463726072a75276526152a0527041217676a572a57495a765a465a265426571659564) = box36647_13_gram695_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x402121a0a210a083a372a072a0617041a32132703176807676a5a1752175716586a461948764915463726072a75276526152a0527041217676a572a57495a765a465a265426571659564 box36647_13_gram695_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x402121a0a210a083a372a072a0617041a32132703176807676a5a1752175716586a461948764915463726072a75276526152a0527041217676a5 box36647_13_gram695_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x402121a0a210a083a372a072a0617041a32132703176807676a5a1752175716586a46194876491546372 box36647_13_gram695_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x402121a0a210a083a372a072a0617041a32132703176807676a5 box36647_13_gram695_run24_eq (box36647_13_gram695_run32_eq))))

def box36647_13_gram695 : Tree 11 := .close 37 0x402121a0a210a083a372a072a0617041a32132703176807676a5a1752175716586a461948764915463726072a75276526152a0527041217676a572a57495a765a465a265426571659564
private theorem box36647_13_gram695_checked : box36647_13_gram695.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram693_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram695_run (by decide +kernel)

def box36647_13_gram693 : Tree 11 := .split 5 0x86a461949154a4659564 5 6 (187858038704699) box36647_13_gram694 box36647_13_gram695
private theorem box36647_13_gram693_checked : box36647_13_gram693.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram692_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram693_run box36647_13_gram693_left_eq box36647_13_gram693_right_eq box36647_13_gram694_checked box36647_13_gram695_checked

private def box36647_13_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram692_right.bind (run row36647Orientation.signs 5 0x54624210405150424265))).map Grid.toRows)
private def box36647_13_gram696_run0 : Option (Grid 11) := box36647_13_gram696_run0Rows.map Grid.ofRows
private theorem box36647_13_gram696_run0_eq : (box36647_13_gram692_right.bind (run row36647Orientation.signs 5 0x54624210405150424265)) = box36647_13_gram696_run0 := by decide +kernel

private theorem box36647_13_gram696_run : box36647_13_gram692_right.bind (run row36647Orientation.signs 5 0x54624210405150424265) = box36647_13_gram696_run0 :=
  box36647_13_gram696_run0_eq

def box36647_13_gram696 : Tree 11 := .close 5 0x54624210405150424265
private theorem box36647_13_gram696_checked : box36647_13_gram696.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram692_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram696_run (by decide +kernel)

def box36647_13_gram692 : Tree 11 := .split 3 0x615221544265 4 6 (-113591201807177) box36647_13_gram693 box36647_13_gram696
private theorem box36647_13_gram692_checked : box36647_13_gram692.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram686_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram692_run box36647_13_gram692_left_eq box36647_13_gram692_right_eq box36647_13_gram693_checked box36647_13_gram696_checked

def box36647_13_gram686 : Tree 11 := .split 5 0x42a6a465a45142514051 4 6 (-125969007956764) box36647_13_gram687 box36647_13_gram692
private theorem box36647_13_gram686_checked : box36647_13_gram686.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram685_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram686_run box36647_13_gram686_left_eq box36647_13_gram686_right_eq box36647_13_gram687_checked box36647_13_gram692_checked

private def box36647_13_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram685_right.bind (run row36647Orientation.signs 1 0x9154))).map Grid.toRows)
private def box36647_13_gram697_run0 : Option (Grid 11) := box36647_13_gram697_run0Rows.map Grid.ofRows
private theorem box36647_13_gram697_run0_eq : (box36647_13_gram685_right.bind (run row36647Orientation.signs 1 0x9154)) = box36647_13_gram697_run0 := by decide +kernel

private theorem box36647_13_gram697_run : box36647_13_gram685_right.bind (run row36647Orientation.signs 1 0x9154) = box36647_13_gram697_run0 :=
  box36647_13_gram697_run0_eq

private def box36647_13_gram697_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram697_run0 0 0 4 6 (-125969007956764) false).map Grid.toRows)
private def box36647_13_gram697_left : Option (Grid 11) := box36647_13_gram697_leftRows.map Grid.ofRows
private theorem box36647_13_gram697_left_eq : splitChild? row36647Orientation.signs box36647_13_gram697_run0 0 0 4 6 (-125969007956764) false = box36647_13_gram697_left := by decide +kernel

private def box36647_13_gram697_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram697_run0 0 0 4 6 (-125969007956764) true).map Grid.toRows)
private def box36647_13_gram697_right : Option (Grid 11) := box36647_13_gram697_rightRows.map Grid.ofRows
private theorem box36647_13_gram697_right_eq : splitChild? row36647Orientation.signs box36647_13_gram697_run0 0 0 4 6 (-125969007956764) true = box36647_13_gram697_right := by decide +kernel

private def box36647_13_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram697_left.bind (run row36647Orientation.signs 8 0x524121542195926491549562654242962176926492549562645261527642425142969276217674956194925491547154956274626152425142962176925471547462615242514276217661949154749574659564))).map Grid.toRows)
private def box36647_13_gram698_run0 : Option (Grid 11) := box36647_13_gram698_run0Rows.map Grid.ofRows
private theorem box36647_13_gram698_run0_eq : (box36647_13_gram697_left.bind (run row36647Orientation.signs 8 0x524121542195926491549562654242962176926492549562645261527642425142969276217674956194925491547154956274626152425142962176925471547462615242514276217661949154749574659564)) = box36647_13_gram698_run0 := by decide +kernel

private def box36647_13_gram698_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram698_run0.bind (run row36647Orientation.signs 8 0x5241215421959264915495626542429621769264925495626452615276424251429692762176749561949254915471549562746261524251429621769254715474626152))).map Grid.toRows)
private def box36647_13_gram698_run8 : Option (Grid 11) := box36647_13_gram698_run8Rows.map Grid.ofRows
private theorem box36647_13_gram698_run8_eq : (box36647_13_gram698_run0.bind (run row36647Orientation.signs 8 0x5241215421959264915495626542429621769264925495626452615276424251429692762176749561949254915471549562746261524251429621769254715474626152)) = box36647_13_gram698_run8 := by decide +kernel

private def box36647_13_gram698_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram698_run8.bind (run row36647Orientation.signs 8 0x52412154219592649154956265424296217692649254956264526152764242514296927621767495619492549154715495627462))).map Grid.toRows)
private def box36647_13_gram698_run16 : Option (Grid 11) := box36647_13_gram698_run16Rows.map Grid.ofRows
private theorem box36647_13_gram698_run16_eq : (box36647_13_gram698_run8.bind (run row36647Orientation.signs 8 0x52412154219592649154956265424296217692649254956264526152764242514296927621767495619492549154715495627462)) = box36647_13_gram698_run16 := by decide +kernel

private def box36647_13_gram698_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram698_run16.bind (run row36647Orientation.signs 8 0x524121542195926491549562654242962176926492549562645261527642425142969276))).map Grid.toRows)
private def box36647_13_gram698_run24 : Option (Grid 11) := box36647_13_gram698_run24Rows.map Grid.ofRows
private theorem box36647_13_gram698_run24_eq : (box36647_13_gram698_run16.bind (run row36647Orientation.signs 8 0x524121542195926491549562654242962176926492549562645261527642425142969276)) = box36647_13_gram698_run24 := by decide +kernel

private def box36647_13_gram698_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram698_run24.bind (run row36647Orientation.signs 8 0x5241215421959264915495626542429621769264))).map Grid.toRows)
private def box36647_13_gram698_run32 : Option (Grid 11) := box36647_13_gram698_run32Rows.map Grid.ofRows
private theorem box36647_13_gram698_run32_eq : (box36647_13_gram698_run24.bind (run row36647Orientation.signs 8 0x5241215421959264915495626542429621769264)) = box36647_13_gram698_run32 := by decide +kernel

private def box36647_13_gram698_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram698_run32.bind (run row36647Orientation.signs 2 0x52412154))).map Grid.toRows)
private def box36647_13_gram698_run40 : Option (Grid 11) := box36647_13_gram698_run40Rows.map Grid.ofRows
private theorem box36647_13_gram698_run40_eq : (box36647_13_gram698_run32.bind (run row36647Orientation.signs 2 0x52412154)) = box36647_13_gram698_run40 := by decide +kernel

private theorem box36647_13_gram698_run : box36647_13_gram697_left.bind (run row36647Orientation.signs 42 0x524121542195926491549562654242962176926492549562645261527642425142969276217674956194925491547154956274626152425142962176925471547462615242514276217661949154749574659564) = box36647_13_gram698_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0x524121542195926491549562654242962176926492549562645261527642425142969276217674956194925491547154956274626152425142962176925471547462615242514276217661949154749574659564 box36647_13_gram698_run0_eq (run_from_eq row36647Orientation.signs 8 26 0x5241215421959264915495626542429621769264925495626452615276424251429692762176749561949254915471549562746261524251429621769254715474626152 box36647_13_gram698_run8_eq (run_from_eq row36647Orientation.signs 8 18 0x52412154219592649154956265424296217692649254956264526152764242514296927621767495619492549154715495627462 box36647_13_gram698_run16_eq (run_from_eq row36647Orientation.signs 8 10 0x524121542195926491549562654242962176926492549562645261527642425142969276 box36647_13_gram698_run24_eq (run_from_eq row36647Orientation.signs 8 2 0x5241215421959264915495626542429621769264 box36647_13_gram698_run32_eq (box36647_13_gram698_run40_eq)))))

def box36647_13_gram698 : Tree 11 := .close 42 0x524121542195926491549562654242962176926492549562645261527642425142969276217674956194925491547154956274626152425142962176925471547462615242514276217661949154749574659564
private theorem box36647_13_gram698_checked : box36647_13_gram698.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram697_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram698_run (by decide +kernel)

private def box36647_13_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram697_right.bind (run row36647Orientation.signs 7 0x6542425142762176749561949564))).map Grid.toRows)
private def box36647_13_gram699_run0 : Option (Grid 11) := box36647_13_gram699_run0Rows.map Grid.ofRows
private theorem box36647_13_gram699_run0_eq : (box36647_13_gram697_right.bind (run row36647Orientation.signs 7 0x6542425142762176749561949564)) = box36647_13_gram699_run0 := by decide +kernel

private theorem box36647_13_gram699_run : box36647_13_gram697_right.bind (run row36647Orientation.signs 7 0x6542425142762176749561949564) = box36647_13_gram699_run0 :=
  box36647_13_gram699_run0_eq

def box36647_13_gram699 : Tree 11 := .close 7 0x6542425142762176749561949564
private theorem box36647_13_gram699_checked : box36647_13_gram699.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram697_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram699_run (by decide +kernel)

def box36647_13_gram697 : Tree 11 := .split 1 0x9154 4 6 (-125969007956764) box36647_13_gram698 box36647_13_gram699
private theorem box36647_13_gram697_checked : box36647_13_gram697.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram685_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram697_run box36647_13_gram697_left_eq box36647_13_gram697_right_eq box36647_13_gram698_checked box36647_13_gram699_checked

def box36647_13_gram685 : Tree 11 := .split 7 0x76a5a752615295a6429621a5a265 4 5 (26946558760064) box36647_13_gram686 box36647_13_gram697
private theorem box36647_13_gram685_checked : box36647_13_gram685.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram673_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram685_run box36647_13_gram685_left_eq box36647_13_gram685_right_eq box36647_13_gram686_checked box36647_13_gram697_checked

def box36647_13_gram673 : Tree 11 := .split 0 0x0 5 6 (175480232555112) box36647_13_gram674 box36647_13_gram685
theorem box36647_13_gram673_checked : box36647_13_gram673.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram555_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram673_run box36647_13_gram673_left_eq box36647_13_gram673_right_eq box36647_13_gram674_checked box36647_13_gram685_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
