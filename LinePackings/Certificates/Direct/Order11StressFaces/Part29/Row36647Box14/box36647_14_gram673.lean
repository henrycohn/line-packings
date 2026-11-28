module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

/-! # Gram checks for row 36647 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_14_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram647_right.bind (run row36647Orientation.signs 2 0x42969276))).map Grid.toRows)
private def box36647_14_gram673_run0 : Option (Grid 11) := box36647_14_gram673_run0Rows.map Grid.ofRows
private theorem box36647_14_gram673_run0_eq : (box36647_14_gram647_right.bind (run row36647Orientation.signs 2 0x42969276)) = box36647_14_gram673_run0 := by decide +kernel

private theorem box36647_14_gram673_run : box36647_14_gram647_right.bind (run row36647Orientation.signs 2 0x42969276) = box36647_14_gram673_run0 :=
  box36647_14_gram673_run0_eq

private def box36647_14_gram673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram673_run0 0 0 4 5 (28069434922940) false).map Grid.toRows)
private def box36647_14_gram673_left : Option (Grid 11) := box36647_14_gram673_leftRows.map Grid.ofRows
private theorem box36647_14_gram673_left_eq : splitChild? row36647Orientation.signs box36647_14_gram673_run0 0 0 4 5 (28069434922940) false = box36647_14_gram673_left := by decide +kernel

private def box36647_14_gram673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram673_run0 0 0 4 5 (28069434922940) true).map Grid.toRows)
private def box36647_14_gram673_right : Option (Grid 11) := box36647_14_gram673_rightRows.map Grid.ofRows
private theorem box36647_14_gram673_right_eq : splitChild? row36647Orientation.signs box36647_14_gram673_run0 0 0 4 5 (28069434922940) true = box36647_14_gram673_right := by decide +kernel

private theorem box36647_14_gram674_run : box36647_14_gram673_left.bind (run row36647Orientation.signs 0 0x0) = box36647_14_gram673_left :=
  run_from_zero row36647Orientation.signs 0 box36647_14_gram673_left

private def box36647_14_gram674_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram673_left 0 0 4 6 (-126695877778564) false).map Grid.toRows)
private def box36647_14_gram674_left : Option (Grid 11) := box36647_14_gram674_leftRows.map Grid.ofRows
private theorem box36647_14_gram674_left_eq : splitChild? row36647Orientation.signs box36647_14_gram673_left 0 0 4 6 (-126695877778564) false = box36647_14_gram674_left := by decide +kernel

private def box36647_14_gram674_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram673_left 0 0 4 6 (-126695877778564) true).map Grid.toRows)
private def box36647_14_gram674_right : Option (Grid 11) := box36647_14_gram674_rightRows.map Grid.ofRows
private theorem box36647_14_gram674_right_eq : splitChild? row36647Orientation.signs box36647_14_gram673_left 0 0 4 6 (-126695877778564) true = box36647_14_gram674_right := by decide +kernel

private theorem box36647_14_gram675_run : box36647_14_gram674_left.bind (run row36647Orientation.signs 0 0x0) = box36647_14_gram674_left :=
  run_from_zero row36647Orientation.signs 0 box36647_14_gram674_left

private def box36647_14_gram675_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram674_left 0 0 5 6 (176009099206376) false).map Grid.toRows)
private def box36647_14_gram675_left : Option (Grid 11) := box36647_14_gram675_leftRows.map Grid.ofRows
private theorem box36647_14_gram675_left_eq : splitChild? row36647Orientation.signs box36647_14_gram674_left 0 0 5 6 (176009099206376) false = box36647_14_gram675_left := by decide +kernel

private def box36647_14_gram675_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram674_left 0 0 5 6 (176009099206376) true).map Grid.toRows)
private def box36647_14_gram675_right : Option (Grid 11) := box36647_14_gram675_rightRows.map Grid.ofRows
private theorem box36647_14_gram675_right_eq : splitChild? row36647Orientation.signs box36647_14_gram674_left 0 0 5 6 (176009099206376) true = box36647_14_gram675_right := by decide +kernel

private def box36647_14_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram675_left.bind (run row36647Orientation.signs 2 0x21544265))).map Grid.toRows)
private def box36647_14_gram676_run0 : Option (Grid 11) := box36647_14_gram676_run0Rows.map Grid.ofRows
private theorem box36647_14_gram676_run0_eq : (box36647_14_gram675_left.bind (run row36647Orientation.signs 2 0x21544265)) = box36647_14_gram676_run0 := by decide +kernel

private theorem box36647_14_gram676_run : box36647_14_gram675_left.bind (run row36647Orientation.signs 2 0x21544265) = box36647_14_gram676_run0 :=
  box36647_14_gram676_run0_eq

private def box36647_14_gram676_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram676_run0 0 0 4 5 (15741129565987) false).map Grid.toRows)
private def box36647_14_gram676_left : Option (Grid 11) := box36647_14_gram676_leftRows.map Grid.ofRows
private theorem box36647_14_gram676_left_eq : splitChild? row36647Orientation.signs box36647_14_gram676_run0 0 0 4 5 (15741129565987) false = box36647_14_gram676_left := by decide +kernel

private def box36647_14_gram676_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram676_run0 0 0 4 5 (15741129565987) true).map Grid.toRows)
private def box36647_14_gram676_right : Option (Grid 11) := box36647_14_gram676_rightRows.map Grid.ofRows
private theorem box36647_14_gram676_right_eq : splitChild? row36647Orientation.signs box36647_14_gram676_run0 0 0 4 5 (15741129565987) true = box36647_14_gram676_right := by decide +kernel

private def box36647_14_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram676_left.bind (run row36647Orientation.signs 8 0x61524052421021544052426550626052425140515041))).map Grid.toRows)
private def box36647_14_gram677_run0 : Option (Grid 11) := box36647_14_gram677_run0Rows.map Grid.ofRows
private theorem box36647_14_gram677_run0_eq : (box36647_14_gram676_left.bind (run row36647Orientation.signs 8 0x61524052421021544052426550626052425140515041)) = box36647_14_gram677_run0 := by decide +kernel

private def box36647_14_gram677_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram677_run0.bind (run row36647Orientation.signs 3 0x615240524210))).map Grid.toRows)
private def box36647_14_gram677_run8 : Option (Grid 11) := box36647_14_gram677_run8Rows.map Grid.ofRows
private theorem box36647_14_gram677_run8_eq : (box36647_14_gram677_run0.bind (run row36647Orientation.signs 3 0x615240524210)) = box36647_14_gram677_run8 := by decide +kernel

private theorem box36647_14_gram677_run : box36647_14_gram676_left.bind (run row36647Orientation.signs 11 0x61524052421021544052426550626052425140515041) = box36647_14_gram677_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x61524052421021544052426550626052425140515041 box36647_14_gram677_run0_eq (box36647_14_gram677_run8_eq)

private def box36647_14_gram677_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram677_run8 0 0 4 6 (-139024183135517) false).map Grid.toRows)
private def box36647_14_gram677_left : Option (Grid 11) := box36647_14_gram677_leftRows.map Grid.ofRows
private theorem box36647_14_gram677_left_eq : splitChild? row36647Orientation.signs box36647_14_gram677_run8 0 0 4 6 (-139024183135517) false = box36647_14_gram677_left := by decide +kernel

private def box36647_14_gram677_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram677_run8 0 0 4 6 (-139024183135517) true).map Grid.toRows)
private def box36647_14_gram677_right : Option (Grid 11) := box36647_14_gram677_rightRows.map Grid.ofRows
private theorem box36647_14_gram677_right_eq : splitChild? row36647Orientation.signs box36647_14_gram677_run8 0 0 4 6 (-139024183135517) true = box36647_14_gram677_right := by decide +kernel

private def box36647_14_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram677_left.bind (run row36647Orientation.signs 4 0x6194915498649564))).map Grid.toRows)
private def box36647_14_gram678_run0 : Option (Grid 11) := box36647_14_gram678_run0Rows.map Grid.ofRows
private theorem box36647_14_gram678_run0_eq : (box36647_14_gram677_left.bind (run row36647Orientation.signs 4 0x6194915498649564)) = box36647_14_gram678_run0 := by decide +kernel

private theorem box36647_14_gram678_run : box36647_14_gram677_left.bind (run row36647Orientation.signs 4 0x6194915498649564) = box36647_14_gram678_run0 :=
  box36647_14_gram678_run0_eq

private def box36647_14_gram678_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram678_run0 0 0 5 6 (163680793849423) false).map Grid.toRows)
private def box36647_14_gram678_left : Option (Grid 11) := box36647_14_gram678_leftRows.map Grid.ofRows
private theorem box36647_14_gram678_left_eq : splitChild? row36647Orientation.signs box36647_14_gram678_run0 0 0 5 6 (163680793849423) false = box36647_14_gram678_left := by decide +kernel

private def box36647_14_gram678_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram678_run0 0 0 5 6 (163680793849423) true).map Grid.toRows)
private def box36647_14_gram678_right : Option (Grid 11) := box36647_14_gram678_rightRows.map Grid.ofRows
private theorem box36647_14_gram678_right_eq : splitChild? row36647Orientation.signs box36647_14_gram678_run0 0 0 5 6 (163680793849423) true = box36647_14_gram678_right := by decide +kernel

private def box36647_14_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram678_left.bind (run row36647Orientation.signs 8 0x65a0a0988096a065a0849864905460525042406190414210809686a4a96491646152a052406190414021a465426521656152))).map Grid.toRows)
private def box36647_14_gram679_run0 : Option (Grid 11) := box36647_14_gram679_run0Rows.map Grid.ofRows
private theorem box36647_14_gram679_run0_eq : (box36647_14_gram678_left.bind (run row36647Orientation.signs 8 0x65a0a0988096a065a0849864905460525042406190414210809686a4a96491646152a052406190414021a465426521656152)) = box36647_14_gram679_run0 := by decide +kernel

private def box36647_14_gram679_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram679_run0.bind (run row36647Orientation.signs 8 0x65a0a0988096a065a0849864905460525042406190414210809686a4a96491646152))).map Grid.toRows)
private def box36647_14_gram679_run8 : Option (Grid 11) := box36647_14_gram679_run8Rows.map Grid.ofRows
private theorem box36647_14_gram679_run8_eq : (box36647_14_gram679_run0.bind (run row36647Orientation.signs 8 0x65a0a0988096a065a0849864905460525042406190414210809686a4a96491646152)) = box36647_14_gram679_run8 := by decide +kernel

private def box36647_14_gram679_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram679_run8.bind (run row36647Orientation.signs 8 0x65a0a0988096a065a0849864905460525042))).map Grid.toRows)
private def box36647_14_gram679_run16 : Option (Grid 11) := box36647_14_gram679_run16Rows.map Grid.ofRows
private theorem box36647_14_gram679_run16_eq : (box36647_14_gram679_run8.bind (run row36647Orientation.signs 8 0x65a0a0988096a065a0849864905460525042)) = box36647_14_gram679_run16 := by decide +kernel

private def box36647_14_gram679_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram679_run16.bind (run row36647Orientation.signs 1 0x65a0))).map Grid.toRows)
private def box36647_14_gram679_run24 : Option (Grid 11) := box36647_14_gram679_run24Rows.map Grid.ofRows
private theorem box36647_14_gram679_run24_eq : (box36647_14_gram679_run16.bind (run row36647Orientation.signs 1 0x65a0)) = box36647_14_gram679_run24 := by decide +kernel

private theorem box36647_14_gram679_run : box36647_14_gram678_left.bind (run row36647Orientation.signs 25 0x65a0a0988096a065a0849864905460525042406190414210809686a4a96491646152a052406190414021a465426521656152) = box36647_14_gram679_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x65a0a0988096a065a0849864905460525042406190414210809686a4a96491646152a052406190414021a465426521656152 box36647_14_gram679_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x65a0a0988096a065a0849864905460525042406190414210809686a4a96491646152 box36647_14_gram679_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x65a0a0988096a065a0849864905460525042 box36647_14_gram679_run16_eq (box36647_14_gram679_run24_eq)))

def box36647_14_gram679 : Tree 11 := .close 25 0x65a0a0988096a065a0849864905460525042406190414210809686a4a96491646152a052406190414021a465426521656152
private theorem box36647_14_gram679_checked : box36647_14_gram679.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram678_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram679_run (by decide +kernel)

private def box36647_14_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram678_right.bind (run row36647Orientation.signs 8 0x65a0a0988096a08498549054605250429041421085a940a88096a06598648564905450429041421086a4a964a052605240525042a061a46542659564))).map Grid.toRows)
private def box36647_14_gram680_run0 : Option (Grid 11) := box36647_14_gram680_run0Rows.map Grid.ofRows
private theorem box36647_14_gram680_run0_eq : (box36647_14_gram678_right.bind (run row36647Orientation.signs 8 0x65a0a0988096a08498549054605250429041421085a940a88096a06598648564905450429041421086a4a964a052605240525042a061a46542659564)) = box36647_14_gram680_run0 := by decide +kernel

private def box36647_14_gram680_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram680_run0.bind (run row36647Orientation.signs 8 0x65a0a0988096a08498549054605250429041421085a940a88096a06598648564905450429041421086a4a964))).map Grid.toRows)
private def box36647_14_gram680_run8 : Option (Grid 11) := box36647_14_gram680_run8Rows.map Grid.ofRows
private theorem box36647_14_gram680_run8_eq : (box36647_14_gram680_run0.bind (run row36647Orientation.signs 8 0x65a0a0988096a08498549054605250429041421085a940a88096a06598648564905450429041421086a4a964)) = box36647_14_gram680_run8 := by decide +kernel

private def box36647_14_gram680_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram680_run8.bind (run row36647Orientation.signs 8 0x65a0a0988096a08498549054605250429041421085a940a88096a065))).map Grid.toRows)
private def box36647_14_gram680_run16 : Option (Grid 11) := box36647_14_gram680_run16Rows.map Grid.ofRows
private theorem box36647_14_gram680_run16_eq : (box36647_14_gram680_run8.bind (run row36647Orientation.signs 8 0x65a0a0988096a08498549054605250429041421085a940a88096a065)) = box36647_14_gram680_run16 := by decide +kernel

private def box36647_14_gram680_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram680_run16.bind (run row36647Orientation.signs 6 0x65a0a0988096a08498549054))).map Grid.toRows)
private def box36647_14_gram680_run24 : Option (Grid 11) := box36647_14_gram680_run24Rows.map Grid.ofRows
private theorem box36647_14_gram680_run24_eq : (box36647_14_gram680_run16.bind (run row36647Orientation.signs 6 0x65a0a0988096a08498549054)) = box36647_14_gram680_run24 := by decide +kernel

private theorem box36647_14_gram680_run : box36647_14_gram678_right.bind (run row36647Orientation.signs 30 0x65a0a0988096a08498549054605250429041421085a940a88096a06598648564905450429041421086a4a964a052605240525042a061a46542659564) = box36647_14_gram680_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x65a0a0988096a08498549054605250429041421085a940a88096a06598648564905450429041421086a4a964a052605240525042a061a46542659564 box36647_14_gram680_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x65a0a0988096a08498549054605250429041421085a940a88096a06598648564905450429041421086a4a964 box36647_14_gram680_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x65a0a0988096a08498549054605250429041421085a940a88096a065 box36647_14_gram680_run16_eq (box36647_14_gram680_run24_eq)))

def box36647_14_gram680 : Tree 11 := .close 30 0x65a0a0988096a08498549054605250429041421085a940a88096a06598648564905450429041421086a4a964a052605240525042a061a46542659564
private theorem box36647_14_gram680_checked : box36647_14_gram680.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram678_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram680_run (by decide +kernel)

def box36647_14_gram678 : Tree 11 := .split 4 0x6194915498649564 5 6 (163680793849423) box36647_14_gram679 box36647_14_gram680
private theorem box36647_14_gram678_checked : box36647_14_gram678.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram677_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram678_run box36647_14_gram678_left_eq box36647_14_gram678_right_eq box36647_14_gram679_checked box36647_14_gram680_checked

private def box36647_14_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram677_right.bind (run row36647Orientation.signs 8 0x65a0a098a065a084a9649864905480546054645260525042406190418690421085a686a461949864916491549054615240619041869021508096a4656194986495649164905464526152605250424061214042106152406186a4619491542154605240525042a46542659564))).map Grid.toRows)
private def box36647_14_gram681_run0 : Option (Grid 11) := box36647_14_gram681_run0Rows.map Grid.ofRows
private theorem box36647_14_gram681_run0_eq : (box36647_14_gram677_right.bind (run row36647Orientation.signs 8 0x65a0a098a065a084a9649864905480546054645260525042406190418690421085a686a461949864916491549054615240619041869021508096a4656194986495649164905464526152605250424061214042106152406186a4619491542154605240525042a46542659564)) = box36647_14_gram681_run0 := by decide +kernel

private def box36647_14_gram681_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram681_run0.bind (run row36647Orientation.signs 8 0x65a0a098a065a084a9649864905480546054645260525042406190418690421085a686a461949864916491549054615240619041869021508096a4656194986495649164905464526152605250424061214042106152406186a46194))).map Grid.toRows)
private def box36647_14_gram681_run8 : Option (Grid 11) := box36647_14_gram681_run8Rows.map Grid.ofRows
private theorem box36647_14_gram681_run8_eq : (box36647_14_gram681_run0.bind (run row36647Orientation.signs 8 0x65a0a098a065a084a9649864905480546054645260525042406190418690421085a686a461949864916491549054615240619041869021508096a4656194986495649164905464526152605250424061214042106152406186a46194)) = box36647_14_gram681_run8 := by decide +kernel

private def box36647_14_gram681_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram681_run8.bind (run row36647Orientation.signs 8 0x65a0a098a065a084a9649864905480546054645260525042406190418690421085a686a461949864916491549054615240619041869021508096a46561949864956491649054645261526052))).map Grid.toRows)
private def box36647_14_gram681_run16 : Option (Grid 11) := box36647_14_gram681_run16Rows.map Grid.ofRows
private theorem box36647_14_gram681_run16_eq : (box36647_14_gram681_run8.bind (run row36647Orientation.signs 8 0x65a0a098a065a084a9649864905480546054645260525042406190418690421085a686a461949864916491549054615240619041869021508096a46561949864956491649054645261526052)) = box36647_14_gram681_run16 := by decide +kernel

private def box36647_14_gram681_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram681_run16.bind (run row36647Orientation.signs 8 0x65a0a098a065a084a9649864905480546054645260525042406190418690421085a686a461949864916491549054615240619041869021508096a465))).map Grid.toRows)
private def box36647_14_gram681_run24 : Option (Grid 11) := box36647_14_gram681_run24Rows.map Grid.ofRows
private theorem box36647_14_gram681_run24_eq : (box36647_14_gram681_run16.bind (run row36647Orientation.signs 8 0x65a0a098a065a084a9649864905480546054645260525042406190418690421085a686a461949864916491549054615240619041869021508096a465)) = box36647_14_gram681_run24 := by decide +kernel

private def box36647_14_gram681_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram681_run24.bind (run row36647Orientation.signs 8 0x65a0a098a065a084a9649864905480546054645260525042406190418690421085a686a46194986491649154))).map Grid.toRows)
private def box36647_14_gram681_run32 : Option (Grid 11) := box36647_14_gram681_run32Rows.map Grid.ofRows
private theorem box36647_14_gram681_run32_eq : (box36647_14_gram681_run24.bind (run row36647Orientation.signs 8 0x65a0a098a065a084a9649864905480546054645260525042406190418690421085a686a46194986491649154)) = box36647_14_gram681_run32 := by decide +kernel

private def box36647_14_gram681_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram681_run32.bind (run row36647Orientation.signs 8 0x65a0a098a065a084a964986490548054605464526052504240619041))).map Grid.toRows)
private def box36647_14_gram681_run40 : Option (Grid 11) := box36647_14_gram681_run40Rows.map Grid.ofRows
private theorem box36647_14_gram681_run40_eq : (box36647_14_gram681_run32.bind (run row36647Orientation.signs 8 0x65a0a098a065a084a964986490548054605464526052504240619041)) = box36647_14_gram681_run40 := by decide +kernel

private def box36647_14_gram681_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram681_run40.bind (run row36647Orientation.signs 6 0x65a0a098a065a084a9649864))).map Grid.toRows)
private def box36647_14_gram681_run48 : Option (Grid 11) := box36647_14_gram681_run48Rows.map Grid.ofRows
private theorem box36647_14_gram681_run48_eq : (box36647_14_gram681_run40.bind (run row36647Orientation.signs 6 0x65a0a098a065a084a9649864)) = box36647_14_gram681_run48 := by decide +kernel

private theorem box36647_14_gram681_run : box36647_14_gram677_right.bind (run row36647Orientation.signs 54 0x65a0a098a065a084a9649864905480546054645260525042406190418690421085a686a461949864916491549054615240619041869021508096a4656194986495649164905464526152605250424061214042106152406186a4619491542154605240525042a46542659564) = box36647_14_gram681_run48 :=
  run_from_eq row36647Orientation.signs 8 46 0x65a0a098a065a084a9649864905480546054645260525042406190418690421085a686a461949864916491549054615240619041869021508096a4656194986495649164905464526152605250424061214042106152406186a4619491542154605240525042a46542659564 box36647_14_gram681_run0_eq (run_from_eq row36647Orientation.signs 8 38 0x65a0a098a065a084a9649864905480546054645260525042406190418690421085a686a461949864916491549054615240619041869021508096a4656194986495649164905464526152605250424061214042106152406186a46194 box36647_14_gram681_run8_eq (run_from_eq row36647Orientation.signs 8 30 0x65a0a098a065a084a9649864905480546054645260525042406190418690421085a686a461949864916491549054615240619041869021508096a46561949864956491649054645261526052 box36647_14_gram681_run16_eq (run_from_eq row36647Orientation.signs 8 22 0x65a0a098a065a084a9649864905480546054645260525042406190418690421085a686a461949864916491549054615240619041869021508096a465 box36647_14_gram681_run24_eq (run_from_eq row36647Orientation.signs 8 14 0x65a0a098a065a084a9649864905480546054645260525042406190418690421085a686a46194986491649154 box36647_14_gram681_run32_eq (run_from_eq row36647Orientation.signs 8 6 0x65a0a098a065a084a964986490548054605464526052504240619041 box36647_14_gram681_run40_eq (box36647_14_gram681_run48_eq))))))

def box36647_14_gram681 : Tree 11 := .close 54 0x65a0a098a065a084a9649864905480546054645260525042406190418690421085a686a461949864916491549054615240619041869021508096a4656194986495649164905464526152605250424061214042106152406186a4619491542154605240525042a46542659564
private theorem box36647_14_gram681_checked : box36647_14_gram681.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram677_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram681_run (by decide +kernel)

def box36647_14_gram677 : Tree 11 := .split 11 0x61524052421021544052426550626052425140515041 4 6 (-139024183135517) box36647_14_gram678 box36647_14_gram681
private theorem box36647_14_gram677_checked : box36647_14_gram677.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram676_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram677_run box36647_14_gram677_left_eq box36647_14_gram677_right_eq box36647_14_gram678_checked box36647_14_gram681_checked

private def box36647_14_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram676_right.bind (run row36647Orientation.signs 4 0x5264645265424251))).map Grid.toRows)
private def box36647_14_gram682_run0 : Option (Grid 11) := box36647_14_gram682_run0Rows.map Grid.ofRows
private theorem box36647_14_gram682_run0_eq : (box36647_14_gram676_right.bind (run row36647Orientation.signs 4 0x5264645265424251)) = box36647_14_gram682_run0 := by decide +kernel

private theorem box36647_14_gram682_run : box36647_14_gram676_right.bind (run row36647Orientation.signs 4 0x5264645265424251) = box36647_14_gram682_run0 :=
  box36647_14_gram682_run0_eq

def box36647_14_gram682 : Tree 11 := .close 4 0x5264645265424251
private theorem box36647_14_gram682_checked : box36647_14_gram682.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram676_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram682_run (by decide +kernel)

def box36647_14_gram676 : Tree 11 := .split 2 0x21544265 4 5 (15741129565987) box36647_14_gram677 box36647_14_gram682
private theorem box36647_14_gram676_checked : box36647_14_gram676.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram675_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram676_run box36647_14_gram676_left_eq box36647_14_gram676_right_eq box36647_14_gram677_checked box36647_14_gram682_checked

private def box36647_14_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram675_right.bind (run row36647Orientation.signs 8 0x76a5a752427621a57495a26595647652))).map Grid.toRows)
private def box36647_14_gram683_run0 : Option (Grid 11) := box36647_14_gram683_run0Rows.map Grid.ofRows
private theorem box36647_14_gram683_run0_eq : (box36647_14_gram675_right.bind (run row36647Orientation.signs 8 0x76a5a752427621a57495a26595647652)) = box36647_14_gram683_run0 := by decide +kernel

private theorem box36647_14_gram683_run : box36647_14_gram675_right.bind (run row36647Orientation.signs 8 0x76a5a752427621a57495a26595647652) = box36647_14_gram683_run0 :=
  box36647_14_gram683_run0_eq

private def box36647_14_gram683_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram683_run0 0 0 4 5 (15741129565987) false).map Grid.toRows)
private def box36647_14_gram683_left : Option (Grid 11) := box36647_14_gram683_leftRows.map Grid.ofRows
private theorem box36647_14_gram683_left_eq : splitChild? row36647Orientation.signs box36647_14_gram683_run0 0 0 4 5 (15741129565987) false = box36647_14_gram683_left := by decide +kernel

private def box36647_14_gram683_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram683_run0 0 0 4 5 (15741129565987) true).map Grid.toRows)
private def box36647_14_gram683_right : Option (Grid 11) := box36647_14_gram683_rightRows.map Grid.ofRows
private theorem box36647_14_gram683_right_eq : splitChild? row36647Orientation.signs box36647_14_gram683_run0 0 0 4 5 (15741129565987) true = box36647_14_gram683_right := by decide +kernel

private def box36647_14_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram683_left.bind (run row36647Orientation.signs 7 0x2154506260524265425140515041))).map Grid.toRows)
private def box36647_14_gram684_run0 : Option (Grid 11) := box36647_14_gram684_run0Rows.map Grid.ofRows
private theorem box36647_14_gram684_run0_eq : (box36647_14_gram683_left.bind (run row36647Orientation.signs 7 0x2154506260524265425140515041)) = box36647_14_gram684_run0 := by decide +kernel

private theorem box36647_14_gram684_run : box36647_14_gram683_left.bind (run row36647Orientation.signs 7 0x2154506260524265425140515041) = box36647_14_gram684_run0 :=
  box36647_14_gram684_run0_eq

private def box36647_14_gram684_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram684_run0 0 0 4 6 (-139024183135517) false).map Grid.toRows)
private def box36647_14_gram684_left : Option (Grid 11) := box36647_14_gram684_leftRows.map Grid.ofRows
private theorem box36647_14_gram684_left_eq : splitChild? row36647Orientation.signs box36647_14_gram684_run0 0 0 4 6 (-139024183135517) false = box36647_14_gram684_left := by decide +kernel

private def box36647_14_gram684_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram684_run0 0 0 4 6 (-139024183135517) true).map Grid.toRows)
private def box36647_14_gram684_right : Option (Grid 11) := box36647_14_gram684_rightRows.map Grid.ofRows
private theorem box36647_14_gram684_right_eq : splitChild? row36647Orientation.signs box36647_14_gram684_run0 0 0 4 6 (-139024183135517) true = box36647_14_gram684_right := by decide +kernel

private def box36647_14_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram684_left.bind (run row36647Orientation.signs 6 0x86a4619491547154a4659564))).map Grid.toRows)
private def box36647_14_gram685_run0 : Option (Grid 11) := box36647_14_gram685_run0Rows.map Grid.ofRows
private theorem box36647_14_gram685_run0_eq : (box36647_14_gram684_left.bind (run row36647Orientation.signs 6 0x86a4619491547154a4659564)) = box36647_14_gram685_run0 := by decide +kernel

private theorem box36647_14_gram685_run : box36647_14_gram684_left.bind (run row36647Orientation.signs 6 0x86a4619491547154a4659564) = box36647_14_gram685_run0 :=
  box36647_14_gram685_run0_eq

private def box36647_14_gram685_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram685_run0 0 0 5 6 (188337404563329) false).map Grid.toRows)
private def box36647_14_gram685_left : Option (Grid 11) := box36647_14_gram685_leftRows.map Grid.ofRows
private theorem box36647_14_gram685_left_eq : splitChild? row36647Orientation.signs box36647_14_gram685_run0 0 0 5 6 (188337404563329) false = box36647_14_gram685_left := by decide +kernel

private def box36647_14_gram685_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram685_run0 0 0 5 6 (188337404563329) true).map Grid.toRows)
private def box36647_14_gram685_right : Option (Grid 11) := box36647_14_gram685_rightRows.map Grid.ofRows
private theorem box36647_14_gram685_right_eq : splitChild? row36647Orientation.signs box36647_14_gram685_run0 0 0 5 6 (188337404563329) true = box36647_14_gram685_right := by decide +kernel

private def box36647_14_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram685_left.bind (run row36647Orientation.signs 8 0x84a2a4828230421082a99854925432a14051316085a9809631766384986485646372605250429041421076a586a4a964a7526152405243a882a6a465a26542652165))).map Grid.toRows)
private def box36647_14_gram686_run0 : Option (Grid 11) := box36647_14_gram686_run0Rows.map Grid.ofRows
private theorem box36647_14_gram686_run0_eq : (box36647_14_gram685_left.bind (run row36647Orientation.signs 8 0x84a2a4828230421082a99854925432a14051316085a9809631766384986485646372605250429041421076a586a4a964a7526152405243a882a6a465a26542652165)) = box36647_14_gram686_run0 := by decide +kernel

private def box36647_14_gram686_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram686_run0.bind (run row36647Orientation.signs 8 0x84a2a4828230421082a99854925432a14051316085a9809631766384986485646372605250429041421076a586a4a964a752))).map Grid.toRows)
private def box36647_14_gram686_run8 : Option (Grid 11) := box36647_14_gram686_run8Rows.map Grid.ofRows
private theorem box36647_14_gram686_run8_eq : (box36647_14_gram686_run0.bind (run row36647Orientation.signs 8 0x84a2a4828230421082a99854925432a14051316085a9809631766384986485646372605250429041421076a586a4a964a752)) = box36647_14_gram686_run8 := by decide +kernel

private def box36647_14_gram686_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram686_run8.bind (run row36647Orientation.signs 8 0x84a2a4828230421082a99854925432a14051316085a9809631766384986485646372))).map Grid.toRows)
private def box36647_14_gram686_run16 : Option (Grid 11) := box36647_14_gram686_run16Rows.map Grid.ofRows
private theorem box36647_14_gram686_run16_eq : (box36647_14_gram686_run8.bind (run row36647Orientation.signs 8 0x84a2a4828230421082a99854925432a14051316085a9809631766384986485646372)) = box36647_14_gram686_run16 := by decide +kernel

private def box36647_14_gram686_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram686_run16.bind (run row36647Orientation.signs 8 0x84a2a4828230421082a99854925432a14051))).map Grid.toRows)
private def box36647_14_gram686_run24 : Option (Grid 11) := box36647_14_gram686_run24Rows.map Grid.ofRows
private theorem box36647_14_gram686_run24_eq : (box36647_14_gram686_run16.bind (run row36647Orientation.signs 8 0x84a2a4828230421082a99854925432a14051)) = box36647_14_gram686_run24 := by decide +kernel

private def box36647_14_gram686_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram686_run24.bind (run row36647Orientation.signs 1 0x84a2))).map Grid.toRows)
private def box36647_14_gram686_run32 : Option (Grid 11) := box36647_14_gram686_run32Rows.map Grid.ofRows
private theorem box36647_14_gram686_run32_eq : (box36647_14_gram686_run24.bind (run row36647Orientation.signs 1 0x84a2)) = box36647_14_gram686_run32 := by decide +kernel

private theorem box36647_14_gram686_run : box36647_14_gram685_left.bind (run row36647Orientation.signs 33 0x84a2a4828230421082a99854925432a14051316085a9809631766384986485646372605250429041421076a586a4a964a7526152405243a882a6a465a26542652165) = box36647_14_gram686_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x84a2a4828230421082a99854925432a14051316085a9809631766384986485646372605250429041421076a586a4a964a7526152405243a882a6a465a26542652165 box36647_14_gram686_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x84a2a4828230421082a99854925432a14051316085a9809631766384986485646372605250429041421076a586a4a964a752 box36647_14_gram686_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x84a2a4828230421082a99854925432a14051316085a9809631766384986485646372 box36647_14_gram686_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x84a2a4828230421082a99854925432a14051 box36647_14_gram686_run24_eq (box36647_14_gram686_run32_eq))))

def box36647_14_gram686 : Tree 11 := .close 33 0x84a2a4828230421082a99854925432a14051316085a9809631766384986485646372605250429041421076a586a4a964a7526152405243a882a6a465a26542652165
private theorem box36647_14_gram686_checked : box36647_14_gram686.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram685_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram686_run (by decide +kernel)

private def box36647_14_gram687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram685_right.bind (run row36647Orientation.signs 8 0xa482423132708230312043a882a78076217586a48764a372a752765232a174517041a321327082a6317676a572a5a175a765a4657465a26571657065637276526052))).map Grid.toRows)
private def box36647_14_gram687_run0 : Option (Grid 11) := box36647_14_gram687_run0Rows.map Grid.ofRows
private theorem box36647_14_gram687_run0_eq : (box36647_14_gram685_right.bind (run row36647Orientation.signs 8 0xa482423132708230312043a882a78076217586a48764a372a752765232a174517041a321327082a6317676a572a5a175a765a4657465a26571657065637276526052)) = box36647_14_gram687_run0 := by decide +kernel

private def box36647_14_gram687_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram687_run0.bind (run row36647Orientation.signs 8 0xa482423132708230312043a882a78076217586a48764a372a752765232a174517041a321327082a6317676a572a5a175a765))).map Grid.toRows)
private def box36647_14_gram687_run8 : Option (Grid 11) := box36647_14_gram687_run8Rows.map Grid.ofRows
private theorem box36647_14_gram687_run8_eq : (box36647_14_gram687_run0.bind (run row36647Orientation.signs 8 0xa482423132708230312043a882a78076217586a48764a372a752765232a174517041a321327082a6317676a572a5a175a765)) = box36647_14_gram687_run8 := by decide +kernel

private def box36647_14_gram687_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram687_run8.bind (run row36647Orientation.signs 8 0xa482423132708230312043a882a78076217586a48764a372a752765232a174517041))).map Grid.toRows)
private def box36647_14_gram687_run16 : Option (Grid 11) := box36647_14_gram687_run16Rows.map Grid.ofRows
private theorem box36647_14_gram687_run16_eq : (box36647_14_gram687_run8.bind (run row36647Orientation.signs 8 0xa482423132708230312043a882a78076217586a48764a372a752765232a174517041)) = box36647_14_gram687_run16 := by decide +kernel

private def box36647_14_gram687_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram687_run16.bind (run row36647Orientation.signs 8 0xa482423132708230312043a882a780762175))).map Grid.toRows)
private def box36647_14_gram687_run24 : Option (Grid 11) := box36647_14_gram687_run24Rows.map Grid.ofRows
private theorem box36647_14_gram687_run24_eq : (box36647_14_gram687_run16.bind (run row36647Orientation.signs 8 0xa482423132708230312043a882a780762175)) = box36647_14_gram687_run24 := by decide +kernel

private def box36647_14_gram687_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram687_run24.bind (run row36647Orientation.signs 1 0xa482))).map Grid.toRows)
private def box36647_14_gram687_run32 : Option (Grid 11) := box36647_14_gram687_run32Rows.map Grid.ofRows
private theorem box36647_14_gram687_run32_eq : (box36647_14_gram687_run24.bind (run row36647Orientation.signs 1 0xa482)) = box36647_14_gram687_run32 := by decide +kernel

private theorem box36647_14_gram687_run : box36647_14_gram685_right.bind (run row36647Orientation.signs 33 0xa482423132708230312043a882a78076217586a48764a372a752765232a174517041a321327082a6317676a572a5a175a765a4657465a26571657065637276526052) = box36647_14_gram687_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0xa482423132708230312043a882a78076217586a48764a372a752765232a174517041a321327082a6317676a572a5a175a765a4657465a26571657065637276526052 box36647_14_gram687_run0_eq (run_from_eq row36647Orientation.signs 8 17 0xa482423132708230312043a882a78076217586a48764a372a752765232a174517041a321327082a6317676a572a5a175a765 box36647_14_gram687_run8_eq (run_from_eq row36647Orientation.signs 8 9 0xa482423132708230312043a882a78076217586a48764a372a752765232a174517041 box36647_14_gram687_run16_eq (run_from_eq row36647Orientation.signs 8 1 0xa482423132708230312043a882a780762175 box36647_14_gram687_run24_eq (box36647_14_gram687_run32_eq))))

def box36647_14_gram687 : Tree 11 := .close 33 0xa482423132708230312043a882a78076217586a48764a372a752765232a174517041a321327082a6317676a572a5a175a765a4657465a26571657065637276526052
private theorem box36647_14_gram687_checked : box36647_14_gram687.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram685_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram687_run (by decide +kernel)

def box36647_14_gram685 : Tree 11 := .split 6 0x86a4619491547154a4659564 5 6 (188337404563329) box36647_14_gram686 box36647_14_gram687
private theorem box36647_14_gram685_checked : box36647_14_gram685.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram684_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram685_run box36647_14_gram685_left_eq box36647_14_gram685_right_eq box36647_14_gram686_checked box36647_14_gram687_checked

private def box36647_14_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram684_right.bind (run row36647Orientation.signs 8 0x615290413270986421547041421086a461949154715440527495a46542659564))).map Grid.toRows)
private def box36647_14_gram688_run0 : Option (Grid 11) := box36647_14_gram688_run0Rows.map Grid.ofRows
private theorem box36647_14_gram688_run0_eq : (box36647_14_gram684_right.bind (run row36647Orientation.signs 8 0x615290413270986421547041421086a461949154715440527495a46542659564)) = box36647_14_gram688_run0 := by decide +kernel

private def box36647_14_gram688_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram688_run0.bind (run row36647Orientation.signs 8 0x615290413270986421547041421086a4))).map Grid.toRows)
private def box36647_14_gram688_run8 : Option (Grid 11) := box36647_14_gram688_run8Rows.map Grid.ofRows
private theorem box36647_14_gram688_run8_eq : (box36647_14_gram688_run0.bind (run row36647Orientation.signs 8 0x615290413270986421547041421086a4)) = box36647_14_gram688_run8 := by decide +kernel

private theorem box36647_14_gram688_run : box36647_14_gram684_right.bind (run row36647Orientation.signs 16 0x615290413270986421547041421086a461949154715440527495a46542659564) = box36647_14_gram688_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x615290413270986421547041421086a461949154715440527495a46542659564 box36647_14_gram688_run0_eq (box36647_14_gram688_run8_eq)

private def box36647_14_gram688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram688_run8 0 0 5 6 (188337404563329) false).map Grid.toRows)
private def box36647_14_gram688_left : Option (Grid 11) := box36647_14_gram688_leftRows.map Grid.ofRows
private theorem box36647_14_gram688_left_eq : splitChild? row36647Orientation.signs box36647_14_gram688_run8 0 0 5 6 (188337404563329) false = box36647_14_gram688_left := by decide +kernel

private def box36647_14_gram688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram688_run8 0 0 5 6 (188337404563329) true).map Grid.toRows)
private def box36647_14_gram688_right : Option (Grid 11) := box36647_14_gram688_rightRows.map Grid.ofRows
private theorem box36647_14_gram688_right_eq : splitChild? row36647Orientation.signs box36647_14_gram688_run8 0 0 5 6 (188337404563329) true = box36647_14_gram688_right := by decide +kernel

private def box36647_14_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram688_left.bind (run row36647Orientation.signs 8 0x5462421040a88096a06586a4a0849054a05260524052504240218096a465426521656052))).map Grid.toRows)
private def box36647_14_gram689_run0 : Option (Grid 11) := box36647_14_gram689_run0Rows.map Grid.ofRows
private theorem box36647_14_gram689_run0_eq : (box36647_14_gram688_left.bind (run row36647Orientation.signs 8 0x5462421040a88096a06586a4a0849054a05260524052504240218096a465426521656052)) = box36647_14_gram689_run0 := by decide +kernel

private def box36647_14_gram689_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram689_run0.bind (run row36647Orientation.signs 8 0x5462421040a88096a06586a4a0849054a0526052))).map Grid.toRows)
private def box36647_14_gram689_run8 : Option (Grid 11) := box36647_14_gram689_run8Rows.map Grid.ofRows
private theorem box36647_14_gram689_run8_eq : (box36647_14_gram689_run0.bind (run row36647Orientation.signs 8 0x5462421040a88096a06586a4a0849054a0526052)) = box36647_14_gram689_run8 := by decide +kernel

private def box36647_14_gram689_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram689_run8.bind (run row36647Orientation.signs 2 0x54624210))).map Grid.toRows)
private def box36647_14_gram689_run16 : Option (Grid 11) := box36647_14_gram689_run16Rows.map Grid.ofRows
private theorem box36647_14_gram689_run16_eq : (box36647_14_gram689_run8.bind (run row36647Orientation.signs 2 0x54624210)) = box36647_14_gram689_run16 := by decide +kernel

private theorem box36647_14_gram689_run : box36647_14_gram688_left.bind (run row36647Orientation.signs 18 0x5462421040a88096a06586a4a0849054a05260524052504240218096a465426521656052) = box36647_14_gram689_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x5462421040a88096a06586a4a0849054a05260524052504240218096a465426521656052 box36647_14_gram689_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x5462421040a88096a06586a4a0849054a0526052 box36647_14_gram689_run8_eq (box36647_14_gram689_run16_eq))

def box36647_14_gram689 : Tree 11 := .close 18 0x5462421040a88096a06586a4a0849054a05260524052504240218096a465426521656052
private theorem box36647_14_gram689_checked : box36647_14_gram689.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram688_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram689_run (by decide +kernel)

private def box36647_14_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram688_right.bind (run row36647Orientation.signs 8 0xa782874287608230421082a7807686a4a75260524052504232a17041a321327082a63176217676a572a57495a275a175a765a465a26542657165956463727652))).map Grid.toRows)
private def box36647_14_gram690_run0 : Option (Grid 11) := box36647_14_gram690_run0Rows.map Grid.ofRows
private theorem box36647_14_gram690_run0_eq : (box36647_14_gram688_right.bind (run row36647Orientation.signs 8 0xa782874287608230421082a7807686a4a75260524052504232a17041a321327082a63176217676a572a57495a275a175a765a465a26542657165956463727652)) = box36647_14_gram690_run0 := by decide +kernel

private def box36647_14_gram690_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram690_run0.bind (run row36647Orientation.signs 8 0xa782874287608230421082a7807686a4a75260524052504232a17041a321327082a63176217676a572a57495a275a175))).map Grid.toRows)
private def box36647_14_gram690_run8 : Option (Grid 11) := box36647_14_gram690_run8Rows.map Grid.ofRows
private theorem box36647_14_gram690_run8_eq : (box36647_14_gram690_run0.bind (run row36647Orientation.signs 8 0xa782874287608230421082a7807686a4a75260524052504232a17041a321327082a63176217676a572a57495a275a175)) = box36647_14_gram690_run8 := by decide +kernel

private def box36647_14_gram690_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram690_run8.bind (run row36647Orientation.signs 8 0xa782874287608230421082a7807686a4a75260524052504232a17041a3213270))).map Grid.toRows)
private def box36647_14_gram690_run16 : Option (Grid 11) := box36647_14_gram690_run16Rows.map Grid.ofRows
private theorem box36647_14_gram690_run16_eq : (box36647_14_gram690_run8.bind (run row36647Orientation.signs 8 0xa782874287608230421082a7807686a4a75260524052504232a17041a3213270)) = box36647_14_gram690_run16 := by decide +kernel

private def box36647_14_gram690_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram690_run16.bind (run row36647Orientation.signs 8 0xa782874287608230421082a7807686a4))).map Grid.toRows)
private def box36647_14_gram690_run24 : Option (Grid 11) := box36647_14_gram690_run24Rows.map Grid.ofRows
private theorem box36647_14_gram690_run24_eq : (box36647_14_gram690_run16.bind (run row36647Orientation.signs 8 0xa782874287608230421082a7807686a4)) = box36647_14_gram690_run24 := by decide +kernel

private theorem box36647_14_gram690_run : box36647_14_gram688_right.bind (run row36647Orientation.signs 32 0xa782874287608230421082a7807686a4a75260524052504232a17041a321327082a63176217676a572a57495a275a175a765a465a26542657165956463727652) = box36647_14_gram690_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0xa782874287608230421082a7807686a4a75260524052504232a17041a321327082a63176217676a572a57495a275a175a765a465a26542657165956463727652 box36647_14_gram690_run0_eq (run_from_eq row36647Orientation.signs 8 16 0xa782874287608230421082a7807686a4a75260524052504232a17041a321327082a63176217676a572a57495a275a175 box36647_14_gram690_run8_eq (run_from_eq row36647Orientation.signs 8 8 0xa782874287608230421082a7807686a4a75260524052504232a17041a3213270 box36647_14_gram690_run16_eq (box36647_14_gram690_run24_eq)))

def box36647_14_gram690 : Tree 11 := .close 32 0xa782874287608230421082a7807686a4a75260524052504232a17041a321327082a63176217676a572a57495a275a175a765a465a26542657165956463727652
private theorem box36647_14_gram690_checked : box36647_14_gram690.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram688_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram690_run (by decide +kernel)

def box36647_14_gram688 : Tree 11 := .split 16 0x615290413270986421547041421086a461949154715440527495a46542659564 5 6 (188337404563329) box36647_14_gram689 box36647_14_gram690
private theorem box36647_14_gram688_checked : box36647_14_gram688.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram684_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram688_run box36647_14_gram688_left_eq box36647_14_gram688_right_eq box36647_14_gram689_checked box36647_14_gram690_checked

def box36647_14_gram684 : Tree 11 := .split 7 0x2154506260524265425140515041 4 6 (-139024183135517) box36647_14_gram685 box36647_14_gram688
private theorem box36647_14_gram684_checked : box36647_14_gram684.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram683_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram684_run box36647_14_gram684_left_eq box36647_14_gram684_right_eq box36647_14_gram685_checked box36647_14_gram688_checked

private def box36647_14_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram683_right.bind (run row36647Orientation.signs 8 0x429621767495716561949254915495646452615270414296217674957165619492549154645261524296217671656194956492549154645261524296217661949564925464526152425140514296217661949254915471545062615260524251746542659564506260525041))).map Grid.toRows)
private def box36647_14_gram691_run0 : Option (Grid 11) := box36647_14_gram691_run0Rows.map Grid.ofRows
private theorem box36647_14_gram691_run0_eq : (box36647_14_gram683_right.bind (run row36647Orientation.signs 8 0x429621767495716561949254915495646452615270414296217674957165619492549154645261524296217671656194956492549154645261524296217661949564925464526152425140514296217661949254915471545062615260524251746542659564506260525041)) = box36647_14_gram691_run0 := by decide +kernel

private def box36647_14_gram691_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram691_run0.bind (run row36647Orientation.signs 8 0x4296217674957165619492549154956464526152704142962176749571656194925491546452615242962176716561949564925491546452615242962176619495649254645261524251405142962176619492549154715450626152))).map Grid.toRows)
private def box36647_14_gram691_run8 : Option (Grid 11) := box36647_14_gram691_run8Rows.map Grid.ofRows
private theorem box36647_14_gram691_run8_eq : (box36647_14_gram691_run0.bind (run row36647Orientation.signs 8 0x4296217674957165619492549154956464526152704142962176749571656194925491546452615242962176716561949564925491546452615242962176619495649254645261524251405142962176619492549154715450626152)) = box36647_14_gram691_run8 := by decide +kernel

private def box36647_14_gram691_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram691_run8.bind (run row36647Orientation.signs 8 0x42962176749571656194925491549564645261527041429621767495716561949254915464526152429621767165619495649254915464526152429621766194956492546452615242514051))).map Grid.toRows)
private def box36647_14_gram691_run16 : Option (Grid 11) := box36647_14_gram691_run16Rows.map Grid.ofRows
private theorem box36647_14_gram691_run16_eq : (box36647_14_gram691_run8.bind (run row36647Orientation.signs 8 0x42962176749571656194925491549564645261527041429621767495716561949254915464526152429621767165619495649254915464526152429621766194956492546452615242514051)) = box36647_14_gram691_run16 := by decide +kernel

private def box36647_14_gram691_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram691_run16.bind (run row36647Orientation.signs 8 0x429621767495716561949254915495646452615270414296217674957165619492549154645261524296217671656194956492549154645261524296))).map Grid.toRows)
private def box36647_14_gram691_run24 : Option (Grid 11) := box36647_14_gram691_run24Rows.map Grid.ofRows
private theorem box36647_14_gram691_run24_eq : (box36647_14_gram691_run16.bind (run row36647Orientation.signs 8 0x429621767495716561949254915495646452615270414296217674957165619492549154645261524296217671656194956492549154645261524296)) = box36647_14_gram691_run24 := by decide +kernel

private def box36647_14_gram691_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram691_run24.bind (run row36647Orientation.signs 8 0x4296217674957165619492549154956464526152704142962176749571656194925491546452615242962176))).map Grid.toRows)
private def box36647_14_gram691_run32 : Option (Grid 11) := box36647_14_gram691_run32Rows.map Grid.ofRows
private theorem box36647_14_gram691_run32_eq : (box36647_14_gram691_run24.bind (run row36647Orientation.signs 8 0x4296217674957165619492549154956464526152704142962176749571656194925491546452615242962176)) = box36647_14_gram691_run32 := by decide +kernel

private def box36647_14_gram691_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram691_run32.bind (run row36647Orientation.signs 8 0x42962176749571656194925491549564645261527041429621767495))).map Grid.toRows)
private def box36647_14_gram691_run40 : Option (Grid 11) := box36647_14_gram691_run40Rows.map Grid.ofRows
private theorem box36647_14_gram691_run40_eq : (box36647_14_gram691_run32.bind (run row36647Orientation.signs 8 0x42962176749571656194925491549564645261527041429621767495)) = box36647_14_gram691_run40 := by decide +kernel

private def box36647_14_gram691_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram691_run40.bind (run row36647Orientation.signs 6 0x429621767495716561949254))).map Grid.toRows)
private def box36647_14_gram691_run48 : Option (Grid 11) := box36647_14_gram691_run48Rows.map Grid.ofRows
private theorem box36647_14_gram691_run48_eq : (box36647_14_gram691_run40.bind (run row36647Orientation.signs 6 0x429621767495716561949254)) = box36647_14_gram691_run48 := by decide +kernel

private theorem box36647_14_gram691_run : box36647_14_gram683_right.bind (run row36647Orientation.signs 54 0x429621767495716561949254915495646452615270414296217674957165619492549154645261524296217671656194956492549154645261524296217661949564925464526152425140514296217661949254915471545062615260524251746542659564506260525041) = box36647_14_gram691_run48 :=
  run_from_eq row36647Orientation.signs 8 46 0x429621767495716561949254915495646452615270414296217674957165619492549154645261524296217671656194956492549154645261524296217661949564925464526152425140514296217661949254915471545062615260524251746542659564506260525041 box36647_14_gram691_run0_eq (run_from_eq row36647Orientation.signs 8 38 0x4296217674957165619492549154956464526152704142962176749571656194925491546452615242962176716561949564925491546452615242962176619495649254645261524251405142962176619492549154715450626152 box36647_14_gram691_run8_eq (run_from_eq row36647Orientation.signs 8 30 0x42962176749571656194925491549564645261527041429621767495716561949254915464526152429621767165619495649254915464526152429621766194956492546452615242514051 box36647_14_gram691_run16_eq (run_from_eq row36647Orientation.signs 8 22 0x429621767495716561949254915495646452615270414296217674957165619492549154645261524296217671656194956492549154645261524296 box36647_14_gram691_run24_eq (run_from_eq row36647Orientation.signs 8 14 0x4296217674957165619492549154956464526152704142962176749571656194925491546452615242962176 box36647_14_gram691_run32_eq (run_from_eq row36647Orientation.signs 8 6 0x42962176749571656194925491549564645261527041429621767495 box36647_14_gram691_run40_eq (box36647_14_gram691_run48_eq))))))

private def box36647_14_gram691_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram691_run48 0 0 5 6 (188337404563329) false).map Grid.toRows)
private def box36647_14_gram691_left : Option (Grid 11) := box36647_14_gram691_leftRows.map Grid.ofRows
private theorem box36647_14_gram691_left_eq : splitChild? row36647Orientation.signs box36647_14_gram691_run48 0 0 5 6 (188337404563329) false = box36647_14_gram691_left := by decide +kernel

private def box36647_14_gram691_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram691_run48 0 0 5 6 (188337404563329) true).map Grid.toRows)
private def box36647_14_gram691_right : Option (Grid 11) := box36647_14_gram691_rightRows.map Grid.ofRows
private theorem box36647_14_gram691_right_eq : splitChild? row36647Orientation.signs box36647_14_gram691_run48 0 0 5 6 (188337404563329) true = box36647_14_gram691_right := by decide +kernel

private def box36647_14_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram691_left.bind (run row36647Orientation.signs 2 0x52646452))).map Grid.toRows)
private def box36647_14_gram692_run0 : Option (Grid 11) := box36647_14_gram692_run0Rows.map Grid.ofRows
private theorem box36647_14_gram692_run0_eq : (box36647_14_gram691_left.bind (run row36647Orientation.signs 2 0x52646452)) = box36647_14_gram692_run0 := by decide +kernel

private theorem box36647_14_gram692_run : box36647_14_gram691_left.bind (run row36647Orientation.signs 2 0x52646452) = box36647_14_gram692_run0 :=
  box36647_14_gram692_run0_eq

def box36647_14_gram692 : Tree 11 := .close 2 0x52646452
private theorem box36647_14_gram692_checked : box36647_14_gram692.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram691_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram692_run (by decide +kernel)

private def box36647_14_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram691_right.bind (run row36647Orientation.signs 8 0xa482a462a4526452823082a742969276807676a5a46586a4926492546072a7527652a4526452874232a170413270823031974296927676a582a572a57495a275a175a765a4657465a265716521656194956492549154937295626452615270413270))).map Grid.toRows)
private def box36647_14_gram693_run0 : Option (Grid 11) := box36647_14_gram693_run0Rows.map Grid.ofRows
private theorem box36647_14_gram693_run0_eq : (box36647_14_gram691_right.bind (run row36647Orientation.signs 8 0xa482a462a4526452823082a742969276807676a5a46586a4926492546072a7527652a4526452874232a170413270823031974296927676a582a572a57495a275a175a765a4657465a265716521656194956492549154937295626452615270413270)) = box36647_14_gram693_run0 := by decide +kernel

private def box36647_14_gram693_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram693_run0.bind (run row36647Orientation.signs 8 0xa482a462a4526452823082a742969276807676a5a46586a4926492546072a7527652a4526452874232a170413270823031974296927676a582a572a57495a275a175a765a4657465a2657165216561949564))).map Grid.toRows)
private def box36647_14_gram693_run8 : Option (Grid 11) := box36647_14_gram693_run8Rows.map Grid.ofRows
private theorem box36647_14_gram693_run8_eq : (box36647_14_gram693_run0.bind (run row36647Orientation.signs 8 0xa482a462a4526452823082a742969276807676a5a46586a4926492546072a7527652a4526452874232a170413270823031974296927676a582a572a57495a275a175a765a4657465a2657165216561949564)) = box36647_14_gram693_run8 := by decide +kernel

private def box36647_14_gram693_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram693_run8.bind (run row36647Orientation.signs 8 0xa482a462a4526452823082a742969276807676a5a46586a4926492546072a7527652a4526452874232a170413270823031974296927676a582a572a57495a275a175))).map Grid.toRows)
private def box36647_14_gram693_run16 : Option (Grid 11) := box36647_14_gram693_run16Rows.map Grid.ofRows
private theorem box36647_14_gram693_run16_eq : (box36647_14_gram693_run8.bind (run row36647Orientation.signs 8 0xa482a462a4526452823082a742969276807676a5a46586a4926492546072a7527652a4526452874232a170413270823031974296927676a582a572a57495a275a175)) = box36647_14_gram693_run16 := by decide +kernel

private def box36647_14_gram693_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram693_run16.bind (run row36647Orientation.signs 8 0xa482a462a4526452823082a742969276807676a5a46586a4926492546072a7527652a4526452874232a17041327082303197))).map Grid.toRows)
private def box36647_14_gram693_run24 : Option (Grid 11) := box36647_14_gram693_run24Rows.map Grid.ofRows
private theorem box36647_14_gram693_run24_eq : (box36647_14_gram693_run16.bind (run row36647Orientation.signs 8 0xa482a462a4526452823082a742969276807676a5a46586a4926492546072a7527652a4526452874232a17041327082303197)) = box36647_14_gram693_run24 := by decide +kernel

private def box36647_14_gram693_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram693_run24.bind (run row36647Orientation.signs 8 0xa482a462a4526452823082a742969276807676a5a46586a4926492546072a7527652))).map Grid.toRows)
private def box36647_14_gram693_run32 : Option (Grid 11) := box36647_14_gram693_run32Rows.map Grid.ofRows
private theorem box36647_14_gram693_run32_eq : (box36647_14_gram693_run24.bind (run row36647Orientation.signs 8 0xa482a462a4526452823082a742969276807676a5a46586a4926492546072a7527652)) = box36647_14_gram693_run32 := by decide +kernel

private def box36647_14_gram693_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram693_run32.bind (run row36647Orientation.signs 8 0xa482a462a4526452823082a7429692768076))).map Grid.toRows)
private def box36647_14_gram693_run40 : Option (Grid 11) := box36647_14_gram693_run40Rows.map Grid.ofRows
private theorem box36647_14_gram693_run40_eq : (box36647_14_gram693_run32.bind (run row36647Orientation.signs 8 0xa482a462a4526452823082a7429692768076)) = box36647_14_gram693_run40 := by decide +kernel

private def box36647_14_gram693_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram693_run40.bind (run row36647Orientation.signs 1 0xa482))).map Grid.toRows)
private def box36647_14_gram693_run48 : Option (Grid 11) := box36647_14_gram693_run48Rows.map Grid.ofRows
private theorem box36647_14_gram693_run48_eq : (box36647_14_gram693_run40.bind (run row36647Orientation.signs 1 0xa482)) = box36647_14_gram693_run48 := by decide +kernel

private theorem box36647_14_gram693_run : box36647_14_gram691_right.bind (run row36647Orientation.signs 49 0xa482a462a4526452823082a742969276807676a5a46586a4926492546072a7527652a4526452874232a170413270823031974296927676a582a572a57495a275a175a765a4657465a265716521656194956492549154937295626452615270413270) = box36647_14_gram693_run48 :=
  run_from_eq row36647Orientation.signs 8 41 0xa482a462a4526452823082a742969276807676a5a46586a4926492546072a7527652a4526452874232a170413270823031974296927676a582a572a57495a275a175a765a4657465a265716521656194956492549154937295626452615270413270 box36647_14_gram693_run0_eq (run_from_eq row36647Orientation.signs 8 33 0xa482a462a4526452823082a742969276807676a5a46586a4926492546072a7527652a4526452874232a170413270823031974296927676a582a572a57495a275a175a765a4657465a2657165216561949564 box36647_14_gram693_run8_eq (run_from_eq row36647Orientation.signs 8 25 0xa482a462a4526452823082a742969276807676a5a46586a4926492546072a7527652a4526452874232a170413270823031974296927676a582a572a57495a275a175 box36647_14_gram693_run16_eq (run_from_eq row36647Orientation.signs 8 17 0xa482a462a4526452823082a742969276807676a5a46586a4926492546072a7527652a4526452874232a17041327082303197 box36647_14_gram693_run24_eq (run_from_eq row36647Orientation.signs 8 9 0xa482a462a4526452823082a742969276807676a5a46586a4926492546072a7527652 box36647_14_gram693_run32_eq (run_from_eq row36647Orientation.signs 8 1 0xa482a462a4526452823082a7429692768076 box36647_14_gram693_run40_eq (box36647_14_gram693_run48_eq))))))

def box36647_14_gram693 : Tree 11 := .close 49 0xa482a462a4526452823082a742969276807676a5a46586a4926492546072a7527652a4526452874232a170413270823031974296927676a582a572a57495a275a175a765a4657465a265716521656194956492549154937295626452615270413270
private theorem box36647_14_gram693_checked : box36647_14_gram693.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram691_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram693_run (by decide +kernel)

def box36647_14_gram691 : Tree 11 := .split 54 0x429621767495716561949254915495646452615270414296217674957165619492549154645261524296217671656194956492549154645261524296217661949564925464526152425140514296217661949254915471545062615260524251746542659564506260525041 5 6 (188337404563329) box36647_14_gram692 box36647_14_gram693
private theorem box36647_14_gram691_checked : box36647_14_gram691.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram683_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram691_run box36647_14_gram691_left_eq box36647_14_gram691_right_eq box36647_14_gram692_checked box36647_14_gram693_checked

def box36647_14_gram683 : Tree 11 := .split 8 0x76a5a752427621a57495a26595647652 4 5 (15741129565987) box36647_14_gram684 box36647_14_gram691
private theorem box36647_14_gram683_checked : box36647_14_gram683.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram675_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram683_run box36647_14_gram683_left_eq box36647_14_gram683_right_eq box36647_14_gram684_checked box36647_14_gram691_checked

def box36647_14_gram675 : Tree 11 := .split 0 0x0 5 6 (176009099206376) box36647_14_gram676 box36647_14_gram683
private theorem box36647_14_gram675_checked : box36647_14_gram675.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram674_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram675_run box36647_14_gram675_left_eq box36647_14_gram675_right_eq box36647_14_gram676_checked box36647_14_gram683_checked

private def box36647_14_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram674_right.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_14_gram694_run0 : Option (Grid 11) := box36647_14_gram694_run0Rows.map Grid.ofRows
private theorem box36647_14_gram694_run0_eq : (box36647_14_gram674_right.bind (run row36647Orientation.signs 1 0x4296)) = box36647_14_gram694_run0 := by decide +kernel

private theorem box36647_14_gram694_run : box36647_14_gram674_right.bind (run row36647Orientation.signs 1 0x4296) = box36647_14_gram694_run0 :=
  box36647_14_gram694_run0_eq

private def box36647_14_gram694_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram694_run0 0 0 5 6 (176009099206376) false).map Grid.toRows)
private def box36647_14_gram694_left : Option (Grid 11) := box36647_14_gram694_leftRows.map Grid.ofRows
private theorem box36647_14_gram694_left_eq : splitChild? row36647Orientation.signs box36647_14_gram694_run0 0 0 5 6 (176009099206376) false = box36647_14_gram694_left := by decide +kernel

private def box36647_14_gram694_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram694_run0 0 0 5 6 (176009099206376) true).map Grid.toRows)
private def box36647_14_gram694_right : Option (Grid 11) := box36647_14_gram694_rightRows.map Grid.ofRows
private theorem box36647_14_gram694_right_eq : splitChild? row36647Orientation.signs box36647_14_gram694_run0 0 0 5 6 (176009099206376) true = box36647_14_gram694_right := by decide +kernel

private def box36647_14_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram694_left.bind (run row36647Orientation.signs 3 0x215450624265))).map Grid.toRows)
private def box36647_14_gram695_run0 : Option (Grid 11) := box36647_14_gram695_run0Rows.map Grid.ofRows
private theorem box36647_14_gram695_run0_eq : (box36647_14_gram694_left.bind (run row36647Orientation.signs 3 0x215450624265)) = box36647_14_gram695_run0 := by decide +kernel

private theorem box36647_14_gram695_run : box36647_14_gram694_left.bind (run row36647Orientation.signs 3 0x215450624265) = box36647_14_gram695_run0 :=
  box36647_14_gram695_run0_eq

private def box36647_14_gram695_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram695_run0 0 0 4 5 (15741129565987) false).map Grid.toRows)
private def box36647_14_gram695_left : Option (Grid 11) := box36647_14_gram695_leftRows.map Grid.ofRows
private theorem box36647_14_gram695_left_eq : splitChild? row36647Orientation.signs box36647_14_gram695_run0 0 0 4 5 (15741129565987) false = box36647_14_gram695_left := by decide +kernel

private def box36647_14_gram695_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram695_run0 0 0 4 5 (15741129565987) true).map Grid.toRows)
private def box36647_14_gram695_right : Option (Grid 11) := box36647_14_gram695_rightRows.map Grid.ofRows
private theorem box36647_14_gram695_right_eq : splitChild? row36647Orientation.signs box36647_14_gram695_run0 0 0 4 5 (15741129565987) true = box36647_14_gram695_right := by decide +kernel

private def box36647_14_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram695_left.bind (run row36647Orientation.signs 6 0x654242104052425140515041))).map Grid.toRows)
private def box36647_14_gram696_run0 : Option (Grid 11) := box36647_14_gram696_run0Rows.map Grid.ofRows
private theorem box36647_14_gram696_run0_eq : (box36647_14_gram695_left.bind (run row36647Orientation.signs 6 0x654242104052425140515041)) = box36647_14_gram696_run0 := by decide +kernel

private theorem box36647_14_gram696_run : box36647_14_gram695_left.bind (run row36647Orientation.signs 6 0x654242104052425140515041) = box36647_14_gram696_run0 :=
  box36647_14_gram696_run0_eq

def box36647_14_gram696 : Tree 11 := .close 6 0x654242104052425140515041
private theorem box36647_14_gram696_checked : box36647_14_gram696.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram695_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram696_run (by decide +kernel)

private def box36647_14_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram695_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_14_gram697_run0 : Option (Grid 11) := box36647_14_gram697_run0Rows.map Grid.ofRows
private theorem box36647_14_gram697_run0_eq : (box36647_14_gram695_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_14_gram697_run0 := by decide +kernel

private theorem box36647_14_gram697_run : box36647_14_gram695_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_14_gram697_run0 :=
  box36647_14_gram697_run0_eq

def box36647_14_gram697 : Tree 11 := .close 2 0x65424251
private theorem box36647_14_gram697_checked : box36647_14_gram697.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram695_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram697_run (by decide +kernel)

def box36647_14_gram695 : Tree 11 := .split 3 0x215450624265 4 5 (15741129565987) box36647_14_gram696 box36647_14_gram697
private theorem box36647_14_gram695_checked : box36647_14_gram695.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram694_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram695_run box36647_14_gram695_left_eq box36647_14_gram695_right_eq box36647_14_gram696_checked box36647_14_gram697_checked

private def box36647_14_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram694_right.bind (run row36647Orientation.signs 2 0x21544265))).map Grid.toRows)
private def box36647_14_gram698_run0 : Option (Grid 11) := box36647_14_gram698_run0Rows.map Grid.ofRows
private theorem box36647_14_gram698_run0_eq : (box36647_14_gram694_right.bind (run row36647Orientation.signs 2 0x21544265)) = box36647_14_gram698_run0 := by decide +kernel

private theorem box36647_14_gram698_run : box36647_14_gram694_right.bind (run row36647Orientation.signs 2 0x21544265) = box36647_14_gram698_run0 :=
  box36647_14_gram698_run0_eq

private def box36647_14_gram698_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram698_run0 0 0 4 5 (15741129565987) false).map Grid.toRows)
private def box36647_14_gram698_left : Option (Grid 11) := box36647_14_gram698_leftRows.map Grid.ofRows
private theorem box36647_14_gram698_left_eq : splitChild? row36647Orientation.signs box36647_14_gram698_run0 0 0 4 5 (15741129565987) false = box36647_14_gram698_left := by decide +kernel

private def box36647_14_gram698_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram698_run0 0 0 4 5 (15741129565987) true).map Grid.toRows)
private def box36647_14_gram698_right : Option (Grid 11) := box36647_14_gram698_rightRows.map Grid.ofRows
private theorem box36647_14_gram698_right_eq : splitChild? row36647Orientation.signs box36647_14_gram698_run0 0 0 4 5 (15741129565987) true = box36647_14_gram698_right := by decide +kernel

private def box36647_14_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram698_left.bind (run row36647Orientation.signs 8 0x5264645265424210405250424265215450626052425140515041))).map Grid.toRows)
private def box36647_14_gram699_run0 : Option (Grid 11) := box36647_14_gram699_run0Rows.map Grid.ofRows
private theorem box36647_14_gram699_run0_eq : (box36647_14_gram698_left.bind (run row36647Orientation.signs 8 0x5264645265424210405250424265215450626052425140515041)) = box36647_14_gram699_run0 := by decide +kernel

private def box36647_14_gram699_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram699_run0.bind (run row36647Orientation.signs 5 0x52646452654242104052))).map Grid.toRows)
private def box36647_14_gram699_run8 : Option (Grid 11) := box36647_14_gram699_run8Rows.map Grid.ofRows
private theorem box36647_14_gram699_run8_eq : (box36647_14_gram699_run0.bind (run row36647Orientation.signs 5 0x52646452654242104052)) = box36647_14_gram699_run8 := by decide +kernel

private theorem box36647_14_gram699_run : box36647_14_gram698_left.bind (run row36647Orientation.signs 13 0x5264645265424210405250424265215450626052425140515041) = box36647_14_gram699_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x5264645265424210405250424265215450626052425140515041 box36647_14_gram699_run0_eq (box36647_14_gram699_run8_eq)

def box36647_14_gram699 : Tree 11 := .close 13 0x5264645265424210405250424265215450626052425140515041
private theorem box36647_14_gram699_checked : box36647_14_gram699.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram698_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram699_run (by decide +kernel)

private def box36647_14_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram698_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_14_gram700_run0 : Option (Grid 11) := box36647_14_gram700_run0Rows.map Grid.ofRows
private theorem box36647_14_gram700_run0_eq : (box36647_14_gram698_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_14_gram700_run0 := by decide +kernel

private theorem box36647_14_gram700_run : box36647_14_gram698_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_14_gram700_run0 :=
  box36647_14_gram700_run0_eq

def box36647_14_gram700 : Tree 11 := .close 2 0x65424251
private theorem box36647_14_gram700_checked : box36647_14_gram700.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram698_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram700_run (by decide +kernel)

def box36647_14_gram698 : Tree 11 := .split 2 0x21544265 4 5 (15741129565987) box36647_14_gram699 box36647_14_gram700
private theorem box36647_14_gram698_checked : box36647_14_gram698.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram694_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram698_run box36647_14_gram698_left_eq box36647_14_gram698_right_eq box36647_14_gram699_checked box36647_14_gram700_checked

def box36647_14_gram694 : Tree 11 := .split 1 0x4296 5 6 (176009099206376) box36647_14_gram695 box36647_14_gram698
private theorem box36647_14_gram694_checked : box36647_14_gram694.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram674_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram694_run box36647_14_gram694_left_eq box36647_14_gram694_right_eq box36647_14_gram695_checked box36647_14_gram698_checked

def box36647_14_gram674 : Tree 11 := .split 0 0x0 4 6 (-126695877778564) box36647_14_gram675 box36647_14_gram694
private theorem box36647_14_gram674_checked : box36647_14_gram674.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram673_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram674_run box36647_14_gram674_left_eq box36647_14_gram674_right_eq box36647_14_gram675_checked box36647_14_gram694_checked

private theorem box36647_14_gram701_run : box36647_14_gram673_right.bind (run row36647Orientation.signs 0 0x0) = box36647_14_gram673_right :=
  run_from_zero row36647Orientation.signs 0 box36647_14_gram673_right

private def box36647_14_gram701_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram673_right 0 0 4 6 (-126695877778564) false).map Grid.toRows)
private def box36647_14_gram701_left : Option (Grid 11) := box36647_14_gram701_leftRows.map Grid.ofRows
private theorem box36647_14_gram701_left_eq : splitChild? row36647Orientation.signs box36647_14_gram673_right 0 0 4 6 (-126695877778564) false = box36647_14_gram701_left := by decide +kernel

private def box36647_14_gram701_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram673_right 0 0 4 6 (-126695877778564) true).map Grid.toRows)
private def box36647_14_gram701_right : Option (Grid 11) := box36647_14_gram701_rightRows.map Grid.ofRows
private theorem box36647_14_gram701_right_eq : splitChild? row36647Orientation.signs box36647_14_gram673_right 0 0 4 6 (-126695877778564) true = box36647_14_gram701_right := by decide +kernel

private theorem box36647_14_gram702_run : box36647_14_gram701_left.bind (run row36647Orientation.signs 0 0x0) = box36647_14_gram701_left :=
  run_from_zero row36647Orientation.signs 0 box36647_14_gram701_left

private def box36647_14_gram702_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram701_left 0 0 5 6 (176009099206376) false).map Grid.toRows)
private def box36647_14_gram702_left : Option (Grid 11) := box36647_14_gram702_leftRows.map Grid.ofRows
private theorem box36647_14_gram702_left_eq : splitChild? row36647Orientation.signs box36647_14_gram701_left 0 0 5 6 (176009099206376) false = box36647_14_gram702_left := by decide +kernel

private def box36647_14_gram702_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram701_left 0 0 5 6 (176009099206376) true).map Grid.toRows)
private def box36647_14_gram702_right : Option (Grid 11) := box36647_14_gram702_rightRows.map Grid.ofRows
private theorem box36647_14_gram702_right_eq : splitChild? row36647Orientation.signs box36647_14_gram701_left 0 0 5 6 (176009099206376) true = box36647_14_gram702_right := by decide +kernel

private def box36647_14_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram702_left.bind (run row36647Orientation.signs 8 0x526464526542425121a6619491546152956464524265425142a621a5a465a265))).map Grid.toRows)
private def box36647_14_gram703_run0 : Option (Grid 11) := box36647_14_gram703_run0Rows.map Grid.ofRows
private theorem box36647_14_gram703_run0_eq : (box36647_14_gram702_left.bind (run row36647Orientation.signs 8 0x526464526542425121a6619491546152956464524265425142a621a5a465a265)) = box36647_14_gram703_run0 := by decide +kernel

private def box36647_14_gram703_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram703_run0.bind (run row36647Orientation.signs 8 0x526464526542425121a6619491546152))).map Grid.toRows)
private def box36647_14_gram703_run8 : Option (Grid 11) := box36647_14_gram703_run8Rows.map Grid.ofRows
private theorem box36647_14_gram703_run8_eq : (box36647_14_gram703_run0.bind (run row36647Orientation.signs 8 0x526464526542425121a6619491546152)) = box36647_14_gram703_run8 := by decide +kernel

private theorem box36647_14_gram703_run : box36647_14_gram702_left.bind (run row36647Orientation.signs 16 0x526464526542425121a6619491546152956464524265425142a621a5a465a265) = box36647_14_gram703_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x526464526542425121a6619491546152956464524265425142a621a5a465a265 box36647_14_gram703_run0_eq (box36647_14_gram703_run8_eq)

def box36647_14_gram703 : Tree 11 := .close 16 0x526464526542425121a6619491546152956464524265425142a621a5a465a265
private theorem box36647_14_gram703_checked : box36647_14_gram703.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram702_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram703_run (by decide +kernel)

private def box36647_14_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram702_right.bind (run row36647Orientation.signs 8 0x52414296926421546452219542962176619491549562926492549562425142962176619492549154956261524251429621769254715495627462615242514296217692546152425192764276217676a56194915471a2a752615221a57495a7657465a2659564))).map Grid.toRows)
private def box36647_14_gram704_run0 : Option (Grid 11) := box36647_14_gram704_run0Rows.map Grid.ofRows
private theorem box36647_14_gram704_run0_eq : (box36647_14_gram702_right.bind (run row36647Orientation.signs 8 0x52414296926421546452219542962176619491549562926492549562425142962176619492549154956261524251429621769254715495627462615242514296217692546152425192764276217676a56194915471a2a752615221a57495a7657465a2659564)) = box36647_14_gram704_run0 := by decide +kernel

private def box36647_14_gram704_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram704_run0.bind (run row36647Orientation.signs 8 0x52414296926421546452219542962176619491549562926492549562425142962176619492549154956261524251429621769254715495627462615242514296217692546152425192764276217676a56194915471a2))).map Grid.toRows)
private def box36647_14_gram704_run8 : Option (Grid 11) := box36647_14_gram704_run8Rows.map Grid.ofRows
private theorem box36647_14_gram704_run8_eq : (box36647_14_gram704_run0.bind (run row36647Orientation.signs 8 0x52414296926421546452219542962176619491549562926492549562425142962176619492549154956261524251429621769254715495627462615242514296217692546152425192764276217676a56194915471a2)) = box36647_14_gram704_run8 := by decide +kernel

private def box36647_14_gram704_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram704_run8.bind (run row36647Orientation.signs 8 0x52414296926421546452219542962176619491549562926492549562425142962176619492549154956261524251429621769254715495627462615242514296217692546152))).map Grid.toRows)
private def box36647_14_gram704_run16 : Option (Grid 11) := box36647_14_gram704_run16Rows.map Grid.ofRows
private theorem box36647_14_gram704_run16_eq : (box36647_14_gram704_run8.bind (run row36647Orientation.signs 8 0x52414296926421546452219542962176619491549562926492549562425142962176619492549154956261524251429621769254715495627462615242514296217692546152)) = box36647_14_gram704_run16 := by decide +kernel

private def box36647_14_gram704_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram704_run16.bind (run row36647Orientation.signs 8 0x524142969264215464522195429621766194915495629264925495624251429621766194925491549562615242514296217692547154))).map Grid.toRows)
private def box36647_14_gram704_run24 : Option (Grid 11) := box36647_14_gram704_run24Rows.map Grid.ofRows
private theorem box36647_14_gram704_run24_eq : (box36647_14_gram704_run16.bind (run row36647Orientation.signs 8 0x524142969264215464522195429621766194915495629264925495624251429621766194925491549562615242514296217692547154)) = box36647_14_gram704_run24 := by decide +kernel

private def box36647_14_gram704_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram704_run24.bind (run row36647Orientation.signs 8 0x5241429692642154645221954296217661949154956292649254956242514296217661949254))).map Grid.toRows)
private def box36647_14_gram704_run32 : Option (Grid 11) := box36647_14_gram704_run32Rows.map Grid.ofRows
private theorem box36647_14_gram704_run32_eq : (box36647_14_gram704_run24.bind (run row36647Orientation.signs 8 0x5241429692642154645221954296217661949154956292649254956242514296217661949254)) = box36647_14_gram704_run32 := by decide +kernel

private def box36647_14_gram704_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram704_run32.bind (run row36647Orientation.signs 8 0x52414296926421546452219542962176619491549562))).map Grid.toRows)
private def box36647_14_gram704_run40 : Option (Grid 11) := box36647_14_gram704_run40Rows.map Grid.ofRows
private theorem box36647_14_gram704_run40_eq : (box36647_14_gram704_run32.bind (run row36647Orientation.signs 8 0x52414296926421546452219542962176619491549562)) = box36647_14_gram704_run40 := by decide +kernel

private def box36647_14_gram704_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram704_run40.bind (run row36647Orientation.signs 3 0x524142969264))).map Grid.toRows)
private def box36647_14_gram704_run48 : Option (Grid 11) := box36647_14_gram704_run48Rows.map Grid.ofRows
private theorem box36647_14_gram704_run48_eq : (box36647_14_gram704_run40.bind (run row36647Orientation.signs 3 0x524142969264)) = box36647_14_gram704_run48 := by decide +kernel

private theorem box36647_14_gram704_run : box36647_14_gram702_right.bind (run row36647Orientation.signs 51 0x52414296926421546452219542962176619491549562926492549562425142962176619492549154956261524251429621769254715495627462615242514296217692546152425192764276217676a56194915471a2a752615221a57495a7657465a2659564) = box36647_14_gram704_run48 :=
  run_from_eq row36647Orientation.signs 8 43 0x52414296926421546452219542962176619491549562926492549562425142962176619492549154956261524251429621769254715495627462615242514296217692546152425192764276217676a56194915471a2a752615221a57495a7657465a2659564 box36647_14_gram704_run0_eq (run_from_eq row36647Orientation.signs 8 35 0x52414296926421546452219542962176619491549562926492549562425142962176619492549154956261524251429621769254715495627462615242514296217692546152425192764276217676a56194915471a2 box36647_14_gram704_run8_eq (run_from_eq row36647Orientation.signs 8 27 0x52414296926421546452219542962176619491549562926492549562425142962176619492549154956261524251429621769254715495627462615242514296217692546152 box36647_14_gram704_run16_eq (run_from_eq row36647Orientation.signs 8 19 0x524142969264215464522195429621766194915495629264925495624251429621766194925491549562615242514296217692547154 box36647_14_gram704_run24_eq (run_from_eq row36647Orientation.signs 8 11 0x5241429692642154645221954296217661949154956292649254956242514296217661949254 box36647_14_gram704_run32_eq (run_from_eq row36647Orientation.signs 8 3 0x52414296926421546452219542962176619491549562 box36647_14_gram704_run40_eq (box36647_14_gram704_run48_eq))))))

def box36647_14_gram704 : Tree 11 := .close 51 0x52414296926421546452219542962176619491549562926492549562425142962176619492549154956261524251429621769254715495627462615242514296217692546152425192764276217676a56194915471a2a752615221a57495a7657465a2659564
private theorem box36647_14_gram704_checked : box36647_14_gram704.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram702_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram704_run (by decide +kernel)

def box36647_14_gram702 : Tree 11 := .split 0 0x0 5 6 (176009099206376) box36647_14_gram703 box36647_14_gram704
private theorem box36647_14_gram702_checked : box36647_14_gram702.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram701_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram702_run box36647_14_gram702_left_eq box36647_14_gram702_right_eq box36647_14_gram703_checked box36647_14_gram704_checked

private def box36647_14_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram701_right.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_14_gram705_run0 : Option (Grid 11) := box36647_14_gram705_run0Rows.map Grid.ofRows
private theorem box36647_14_gram705_run0_eq : (box36647_14_gram701_right.bind (run row36647Orientation.signs 1 0x4296)) = box36647_14_gram705_run0 := by decide +kernel

private theorem box36647_14_gram705_run : box36647_14_gram701_right.bind (run row36647Orientation.signs 1 0x4296) = box36647_14_gram705_run0 :=
  box36647_14_gram705_run0_eq

private def box36647_14_gram705_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram705_run0 0 0 5 6 (176009099206376) false).map Grid.toRows)
private def box36647_14_gram705_left : Option (Grid 11) := box36647_14_gram705_leftRows.map Grid.ofRows
private theorem box36647_14_gram705_left_eq : splitChild? row36647Orientation.signs box36647_14_gram705_run0 0 0 5 6 (176009099206376) false = box36647_14_gram705_left := by decide +kernel

private def box36647_14_gram705_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram705_run0 0 0 5 6 (176009099206376) true).map Grid.toRows)
private def box36647_14_gram705_right : Option (Grid 11) := box36647_14_gram705_rightRows.map Grid.ofRows
private theorem box36647_14_gram705_right_eq : splitChild? row36647Orientation.signs box36647_14_gram705_run0 0 0 5 6 (176009099206376) true = box36647_14_gram705_right := by decide +kernel

private def box36647_14_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram705_left.bind (run row36647Orientation.signs 5 0x6542425121a5a2654265))).map Grid.toRows)
private def box36647_14_gram706_run0 : Option (Grid 11) := box36647_14_gram706_run0Rows.map Grid.ofRows
private theorem box36647_14_gram706_run0_eq : (box36647_14_gram705_left.bind (run row36647Orientation.signs 5 0x6542425121a5a2654265)) = box36647_14_gram706_run0 := by decide +kernel

private theorem box36647_14_gram706_run : box36647_14_gram705_left.bind (run row36647Orientation.signs 5 0x6542425121a5a2654265) = box36647_14_gram706_run0 :=
  box36647_14_gram706_run0_eq

def box36647_14_gram706 : Tree 11 := .close 5 0x6542425121a5a2654265
private theorem box36647_14_gram706_checked : box36647_14_gram706.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram705_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram706_run (by decide +kernel)

private def box36647_14_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram705_right.bind (run row36647Orientation.signs 8 0x6254546265424251427621a57495a26595647652))).map Grid.toRows)
private def box36647_14_gram707_run0 : Option (Grid 11) := box36647_14_gram707_run0Rows.map Grid.ofRows
private theorem box36647_14_gram707_run0_eq : (box36647_14_gram705_right.bind (run row36647Orientation.signs 8 0x6254546265424251427621a57495a26595647652)) = box36647_14_gram707_run0 := by decide +kernel

private def box36647_14_gram707_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram707_run0.bind (run row36647Orientation.signs 2 0x62545462))).map Grid.toRows)
private def box36647_14_gram707_run8 : Option (Grid 11) := box36647_14_gram707_run8Rows.map Grid.ofRows
private theorem box36647_14_gram707_run8_eq : (box36647_14_gram707_run0.bind (run row36647Orientation.signs 2 0x62545462)) = box36647_14_gram707_run8 := by decide +kernel

private theorem box36647_14_gram707_run : box36647_14_gram705_right.bind (run row36647Orientation.signs 10 0x6254546265424251427621a57495a26595647652) = box36647_14_gram707_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x6254546265424251427621a57495a26595647652 box36647_14_gram707_run0_eq (box36647_14_gram707_run8_eq)

def box36647_14_gram707 : Tree 11 := .close 10 0x6254546265424251427621a57495a26595647652
private theorem box36647_14_gram707_checked : box36647_14_gram707.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram705_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram707_run (by decide +kernel)

def box36647_14_gram705 : Tree 11 := .split 1 0x4296 5 6 (176009099206376) box36647_14_gram706 box36647_14_gram707
private theorem box36647_14_gram705_checked : box36647_14_gram705.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram701_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram705_run box36647_14_gram705_left_eq box36647_14_gram705_right_eq box36647_14_gram706_checked box36647_14_gram707_checked

def box36647_14_gram701 : Tree 11 := .split 0 0x0 4 6 (-126695877778564) box36647_14_gram702 box36647_14_gram705
private theorem box36647_14_gram701_checked : box36647_14_gram701.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram673_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram701_run box36647_14_gram701_left_eq box36647_14_gram701_right_eq box36647_14_gram702_checked box36647_14_gram705_checked

def box36647_14_gram673 : Tree 11 := .split 2 0x42969276 4 5 (28069434922940) box36647_14_gram674 box36647_14_gram701
theorem box36647_14_gram673_checked : box36647_14_gram673.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram647_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram673_run box36647_14_gram673_left_eq box36647_14_gram673_right_eq box36647_14_gram674_checked box36647_14_gram701_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
