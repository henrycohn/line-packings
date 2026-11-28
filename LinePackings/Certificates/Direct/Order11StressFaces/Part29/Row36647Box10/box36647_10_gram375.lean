module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.Bounds

/-! # Gram checks for row 36647 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_10_gram375_run : box36647_10_gram199_right.bind (run row36647Orientation.signs 0 0x0) = box36647_10_gram199_right :=
  run_from_zero row36647Orientation.signs 0 box36647_10_gram199_right

private def box36647_10_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram199_right 0 0 5 6 (148844954453673) false).map Grid.toRows)
private def box36647_10_gram375_left : Option (Grid 11) := box36647_10_gram375_leftRows.map Grid.ofRows
private theorem box36647_10_gram375_left_eq : splitChild? row36647Orientation.signs box36647_10_gram199_right 0 0 5 6 (148844954453673) false = box36647_10_gram375_left := by decide +kernel

private def box36647_10_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram199_right 0 0 5 6 (148844954453673) true).map Grid.toRows)
private def box36647_10_gram375_right : Option (Grid 11) := box36647_10_gram375_rightRows.map Grid.ofRows
private theorem box36647_10_gram375_right_eq : splitChild? row36647Orientation.signs box36647_10_gram199_right 0 0 5 6 (148844954453673) true = box36647_10_gram375_right := by decide +kernel

private def box36647_10_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram375_left.bind (run row36647Orientation.signs 3 0x615221a5a265))).map Grid.toRows)
private def box36647_10_gram376_run0 : Option (Grid 11) := box36647_10_gram376_run0Rows.map Grid.ofRows
private theorem box36647_10_gram376_run0_eq : (box36647_10_gram375_left.bind (run row36647Orientation.signs 3 0x615221a5a265)) = box36647_10_gram376_run0 := by decide +kernel

private theorem box36647_10_gram376_run : box36647_10_gram375_left.bind (run row36647Orientation.signs 3 0x615221a5a265) = box36647_10_gram376_run0 :=
  box36647_10_gram376_run0_eq

private def box36647_10_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram376_run0 0 0 4 6 (-123794306852361) false).map Grid.toRows)
private def box36647_10_gram376_left : Option (Grid 11) := box36647_10_gram376_leftRows.map Grid.ofRows
private theorem box36647_10_gram376_left_eq : splitChild? row36647Orientation.signs box36647_10_gram376_run0 0 0 4 6 (-123794306852361) false = box36647_10_gram376_left := by decide +kernel

private def box36647_10_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram376_run0 0 0 4 6 (-123794306852361) true).map Grid.toRows)
private def box36647_10_gram376_right : Option (Grid 11) := box36647_10_gram376_rightRows.map Grid.ofRows
private theorem box36647_10_gram376_right_eq : splitChild? row36647Orientation.signs box36647_10_gram376_run0 0 0 4 6 (-123794306852361) true = box36647_10_gram376_right := by decide +kernel

private def box36647_10_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram376_left.bind (run row36647Orientation.signs 8 0x615221a64265615242a621a661949564))).map Grid.toRows)
private def box36647_10_gram377_run0 : Option (Grid 11) := box36647_10_gram377_run0Rows.map Grid.ofRows
private theorem box36647_10_gram377_run0_eq : (box36647_10_gram376_left.bind (run row36647Orientation.signs 8 0x615221a64265615242a621a661949564)) = box36647_10_gram377_run0 := by decide +kernel

private theorem box36647_10_gram377_run : box36647_10_gram376_left.bind (run row36647Orientation.signs 8 0x615221a64265615242a621a661949564) = box36647_10_gram377_run0 :=
  box36647_10_gram377_run0_eq

private def box36647_10_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram377_run0 0 0 4 5 (23591716447107) false).map Grid.toRows)
private def box36647_10_gram377_left : Option (Grid 11) := box36647_10_gram377_leftRows.map Grid.ofRows
private theorem box36647_10_gram377_left_eq : splitChild? row36647Orientation.signs box36647_10_gram377_run0 0 0 4 5 (23591716447107) false = box36647_10_gram377_left := by decide +kernel

private def box36647_10_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram377_run0 0 0 4 5 (23591716447107) true).map Grid.toRows)
private def box36647_10_gram377_right : Option (Grid 11) := box36647_10_gram377_rightRows.map Grid.ofRows
private theorem box36647_10_gram377_right_eq : splitChild? row36647Orientation.signs box36647_10_gram377_run0 0 0 4 5 (23591716447107) true = box36647_10_gram377_right := by decide +kernel

private def box36647_10_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram377_left.bind (run row36647Orientation.signs 8 0x86a481949864216561949164615221a6a46561949154a4514251))).map Grid.toRows)
private def box36647_10_gram378_run0 : Option (Grid 11) := box36647_10_gram378_run0Rows.map Grid.ofRows
private theorem box36647_10_gram378_run0_eq : (box36647_10_gram377_left.bind (run row36647Orientation.signs 8 0x86a481949864216561949164615221a6a46561949154a4514251)) = box36647_10_gram378_run0 := by decide +kernel

private def box36647_10_gram378_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram378_run0.bind (run row36647Orientation.signs 5 0x86a48194986421656194))).map Grid.toRows)
private def box36647_10_gram378_run8 : Option (Grid 11) := box36647_10_gram378_run8Rows.map Grid.ofRows
private theorem box36647_10_gram378_run8_eq : (box36647_10_gram378_run0.bind (run row36647Orientation.signs 5 0x86a48194986421656194)) = box36647_10_gram378_run8 := by decide +kernel

private theorem box36647_10_gram378_run : box36647_10_gram377_left.bind (run row36647Orientation.signs 13 0x86a481949864216561949164615221a6a46561949154a4514251) = box36647_10_gram378_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x86a481949864216561949164615221a6a46561949154a4514251 box36647_10_gram378_run0_eq (box36647_10_gram378_run8_eq)

private def box36647_10_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram378_run8 0 0 5 6 (123794306852360) false).map Grid.toRows)
private def box36647_10_gram378_left : Option (Grid 11) := box36647_10_gram378_leftRows.map Grid.ofRows
private theorem box36647_10_gram378_left_eq : splitChild? row36647Orientation.signs box36647_10_gram378_run8 0 0 5 6 (123794306852360) false = box36647_10_gram378_left := by decide +kernel

private def box36647_10_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram378_run8 0 0 5 6 (123794306852360) true).map Grid.toRows)
private def box36647_10_gram378_right : Option (Grid 11) := box36647_10_gram378_rightRows.map Grid.ofRows
private theorem box36647_10_gram378_right_eq : splitChild? row36647Orientation.signs box36647_10_gram378_run8 0 0 5 6 (123794306852360) true = box36647_10_gram378_right := by decide +kernel

private def box36647_10_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram378_left.bind (run row36647Orientation.signs 8 0x604186a14051502143a882a5a265a165216581646152))).map Grid.toRows)
private def box36647_10_gram379_run0 : Option (Grid 11) := box36647_10_gram379_run0Rows.map Grid.ofRows
private theorem box36647_10_gram379_run0_eq : (box36647_10_gram378_left.bind (run row36647Orientation.signs 8 0x604186a14051502143a882a5a265a165216581646152)) = box36647_10_gram379_run0 := by decide +kernel

private def box36647_10_gram379_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram379_run0.bind (run row36647Orientation.signs 3 0x604186a14051))).map Grid.toRows)
private def box36647_10_gram379_run8 : Option (Grid 11) := box36647_10_gram379_run8Rows.map Grid.ofRows
private theorem box36647_10_gram379_run8_eq : (box36647_10_gram379_run0.bind (run row36647Orientation.signs 3 0x604186a14051)) = box36647_10_gram379_run8 := by decide +kernel

private theorem box36647_10_gram379_run : box36647_10_gram378_left.bind (run row36647Orientation.signs 11 0x604186a14051502143a882a5a265a165216581646152) = box36647_10_gram379_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x604186a14051502143a882a5a265a165216581646152 box36647_10_gram379_run0_eq (box36647_10_gram379_run8_eq)

private def box36647_10_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram379_run8 0 0 4 5 (11066392646450) false).map Grid.toRows)
private def box36647_10_gram379_left : Option (Grid 11) := box36647_10_gram379_leftRows.map Grid.ofRows
private theorem box36647_10_gram379_left_eq : splitChild? row36647Orientation.signs box36647_10_gram379_run8 0 0 4 5 (11066392646450) false = box36647_10_gram379_left := by decide +kernel

private def box36647_10_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram379_run8 0 0 4 5 (11066392646450) true).map Grid.toRows)
private def box36647_10_gram379_right : Option (Grid 11) := box36647_10_gram379_rightRows.map Grid.ofRows
private theorem box36647_10_gram379_right_eq : splitChild? row36647Orientation.signs box36647_10_gram379_run8 0 0 4 5 (11066392646450) true = box36647_10_gram379_right := by decide +kernel

private def box36647_10_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram379_left.bind (run row36647Orientation.signs 8 0x90414210a08480614061a465426560525041))).map Grid.toRows)
private def box36647_10_gram380_run0 : Option (Grid 11) := box36647_10_gram380_run0Rows.map Grid.ofRows
private theorem box36647_10_gram380_run0_eq : (box36647_10_gram379_left.bind (run row36647Orientation.signs 8 0x90414210a08480614061a465426560525041)) = box36647_10_gram380_run0 := by decide +kernel

private def box36647_10_gram380_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram380_run0.bind (run row36647Orientation.signs 1 0x9041))).map Grid.toRows)
private def box36647_10_gram380_run8 : Option (Grid 11) := box36647_10_gram380_run8Rows.map Grid.ofRows
private theorem box36647_10_gram380_run8_eq : (box36647_10_gram380_run0.bind (run row36647Orientation.signs 1 0x9041)) = box36647_10_gram380_run8 := by decide +kernel

private theorem box36647_10_gram380_run : box36647_10_gram379_left.bind (run row36647Orientation.signs 9 0x90414210a08480614061a465426560525041) = box36647_10_gram380_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x90414210a08480614061a465426560525041 box36647_10_gram380_run0_eq (box36647_10_gram380_run8_eq)

private def box36647_10_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram380_run8 0 0 4 6 (-136319630653018) false).map Grid.toRows)
private def box36647_10_gram380_left : Option (Grid 11) := box36647_10_gram380_leftRows.map Grid.ofRows
private theorem box36647_10_gram380_left_eq : splitChild? row36647Orientation.signs box36647_10_gram380_run8 0 0 4 6 (-136319630653018) false = box36647_10_gram380_left := by decide +kernel

private def box36647_10_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram380_run8 0 0 4 6 (-136319630653018) true).map Grid.toRows)
private def box36647_10_gram380_right : Option (Grid 11) := box36647_10_gram380_rightRows.map Grid.ofRows
private theorem box36647_10_gram380_right_eq : splitChild? row36647Orientation.signs box36647_10_gram380_run8 0 0 4 6 (-136319630653018) true = box36647_10_gram380_right := by decide +kernel

private def box36647_10_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram380_left.bind (run row36647Orientation.signs 8 0xa120a098907570838073a0625062874260a18290a2108210421082a980a9a098a964986492547254a06286a14061904160417495a465a1656194956491648164))).map Grid.toRows)
private def box36647_10_gram381_run0 : Option (Grid 11) := box36647_10_gram381_run0Rows.map Grid.ofRows
private theorem box36647_10_gram381_run0_eq : (box36647_10_gram380_left.bind (run row36647Orientation.signs 8 0xa120a098907570838073a0625062874260a18290a2108210421082a980a9a098a964986492547254a06286a14061904160417495a465a1656194956491648164)) = box36647_10_gram381_run0 := by decide +kernel

private def box36647_10_gram381_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram381_run0.bind (run row36647Orientation.signs 8 0xa120a098907570838073a0625062874260a18290a2108210421082a980a9a098a964986492547254a06286a140619041))).map Grid.toRows)
private def box36647_10_gram381_run8 : Option (Grid 11) := box36647_10_gram381_run8Rows.map Grid.ofRows
private theorem box36647_10_gram381_run8_eq : (box36647_10_gram381_run0.bind (run row36647Orientation.signs 8 0xa120a098907570838073a0625062874260a18290a2108210421082a980a9a098a964986492547254a06286a140619041)) = box36647_10_gram381_run8 := by decide +kernel

private def box36647_10_gram381_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram381_run8.bind (run row36647Orientation.signs 8 0xa120a098907570838073a0625062874260a18290a2108210421082a980a9a098))).map Grid.toRows)
private def box36647_10_gram381_run16 : Option (Grid 11) := box36647_10_gram381_run16Rows.map Grid.ofRows
private theorem box36647_10_gram381_run16_eq : (box36647_10_gram381_run8.bind (run row36647Orientation.signs 8 0xa120a098907570838073a0625062874260a18290a2108210421082a980a9a098)) = box36647_10_gram381_run16 := by decide +kernel

private def box36647_10_gram381_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram381_run16.bind (run row36647Orientation.signs 8 0xa120a098907570838073a06250628742))).map Grid.toRows)
private def box36647_10_gram381_run24 : Option (Grid 11) := box36647_10_gram381_run24Rows.map Grid.ofRows
private theorem box36647_10_gram381_run24_eq : (box36647_10_gram381_run16.bind (run row36647Orientation.signs 8 0xa120a098907570838073a06250628742)) = box36647_10_gram381_run24 := by decide +kernel

private theorem box36647_10_gram381_run : box36647_10_gram380_left.bind (run row36647Orientation.signs 32 0xa120a098907570838073a0625062874260a18290a2108210421082a980a9a098a964986492547254a06286a14061904160417495a465a1656194956491648164) = box36647_10_gram381_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0xa120a098907570838073a0625062874260a18290a2108210421082a980a9a098a964986492547254a06286a14061904160417495a465a1656194956491648164 box36647_10_gram381_run0_eq (run_from_eq row36647Orientation.signs 8 16 0xa120a098907570838073a0625062874260a18290a2108210421082a980a9a098a964986492547254a06286a140619041 box36647_10_gram381_run8_eq (run_from_eq row36647Orientation.signs 8 8 0xa120a098907570838073a0625062874260a18290a2108210421082a980a9a098 box36647_10_gram381_run16_eq (box36647_10_gram381_run24_eq)))

def box36647_10_gram381 : Tree 11 := .close 32 0xa120a098907570838073a0625062874260a18290a2108210421082a980a9a098a964986492547254a06286a14061904160417495a465a1656194956491648164
private theorem box36647_10_gram381_checked : box36647_10_gram381.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram380_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram381_run (by decide +kernel)

private def box36647_10_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram380_right.bind (run row36647Orientation.signs 8 0xa381a36131a0a390639093708160a0989075a165a38498649564816470547083a062506260528742654286a150619041604131404310421082a980a9a09892a682a57495a4654265a1656194a084a96498649564856491648164a06240616041))).map Grid.toRows)
private def box36647_10_gram382_run0 : Option (Grid 11) := box36647_10_gram382_run0Rows.map Grid.ofRows
private theorem box36647_10_gram382_run0_eq : (box36647_10_gram380_right.bind (run row36647Orientation.signs 8 0xa381a36131a0a390639093708160a0989075a165a38498649564816470547083a062506260528742654286a150619041604131404310421082a980a9a09892a682a57495a4654265a1656194a084a96498649564856491648164a06240616041)) = box36647_10_gram382_run0 := by decide +kernel

private def box36647_10_gram382_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram382_run0.bind (run row36647Orientation.signs 8 0xa381a36131a0a390639093708160a0989075a165a38498649564816470547083a062506260528742654286a150619041604131404310421082a980a9a09892a682a57495a4654265a1656194a084a964))).map Grid.toRows)
private def box36647_10_gram382_run8 : Option (Grid 11) := box36647_10_gram382_run8Rows.map Grid.ofRows
private theorem box36647_10_gram382_run8_eq : (box36647_10_gram382_run0.bind (run row36647Orientation.signs 8 0xa381a36131a0a390639093708160a0989075a165a38498649564816470547083a062506260528742654286a150619041604131404310421082a980a9a09892a682a57495a4654265a1656194a084a964)) = box36647_10_gram382_run8 := by decide +kernel

private def box36647_10_gram382_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram382_run8.bind (run row36647Orientation.signs 8 0xa381a36131a0a390639093708160a0989075a165a38498649564816470547083a062506260528742654286a150619041604131404310421082a980a9a09892a6))).map Grid.toRows)
private def box36647_10_gram382_run16 : Option (Grid 11) := box36647_10_gram382_run16Rows.map Grid.ofRows
private theorem box36647_10_gram382_run16_eq : (box36647_10_gram382_run8.bind (run row36647Orientation.signs 8 0xa381a36131a0a390639093708160a0989075a165a38498649564816470547083a062506260528742654286a150619041604131404310421082a980a9a09892a6)) = box36647_10_gram382_run16 := by decide +kernel

private def box36647_10_gram382_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram382_run16.bind (run row36647Orientation.signs 8 0xa381a36131a0a390639093708160a0989075a165a38498649564816470547083a062506260528742654286a150619041))).map Grid.toRows)
private def box36647_10_gram382_run24 : Option (Grid 11) := box36647_10_gram382_run24Rows.map Grid.ofRows
private theorem box36647_10_gram382_run24_eq : (box36647_10_gram382_run16.bind (run row36647Orientation.signs 8 0xa381a36131a0a390639093708160a0989075a165a38498649564816470547083a062506260528742654286a150619041)) = box36647_10_gram382_run24 := by decide +kernel

private def box36647_10_gram382_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram382_run24.bind (run row36647Orientation.signs 8 0xa381a36131a0a390639093708160a0989075a165a38498649564816470547083))).map Grid.toRows)
private def box36647_10_gram382_run32 : Option (Grid 11) := box36647_10_gram382_run32Rows.map Grid.ofRows
private theorem box36647_10_gram382_run32_eq : (box36647_10_gram382_run24.bind (run row36647Orientation.signs 8 0xa381a36131a0a390639093708160a0989075a165a38498649564816470547083)) = box36647_10_gram382_run32 := by decide +kernel

private def box36647_10_gram382_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram382_run32.bind (run row36647Orientation.signs 8 0xa381a36131a0a390639093708160a098))).map Grid.toRows)
private def box36647_10_gram382_run40 : Option (Grid 11) := box36647_10_gram382_run40Rows.map Grid.ofRows
private theorem box36647_10_gram382_run40_eq : (box36647_10_gram382_run32.bind (run row36647Orientation.signs 8 0xa381a36131a0a390639093708160a098)) = box36647_10_gram382_run40 := by decide +kernel

private theorem box36647_10_gram382_run : box36647_10_gram380_right.bind (run row36647Orientation.signs 48 0xa381a36131a0a390639093708160a0989075a165a38498649564816470547083a062506260528742654286a150619041604131404310421082a980a9a09892a682a57495a4654265a1656194a084a96498649564856491648164a06240616041) = box36647_10_gram382_run40 :=
  run_from_eq row36647Orientation.signs 8 40 0xa381a36131a0a390639093708160a0989075a165a38498649564816470547083a062506260528742654286a150619041604131404310421082a980a9a09892a682a57495a4654265a1656194a084a96498649564856491648164a06240616041 box36647_10_gram382_run0_eq (run_from_eq row36647Orientation.signs 8 32 0xa381a36131a0a390639093708160a0989075a165a38498649564816470547083a062506260528742654286a150619041604131404310421082a980a9a09892a682a57495a4654265a1656194a084a964 box36647_10_gram382_run8_eq (run_from_eq row36647Orientation.signs 8 24 0xa381a36131a0a390639093708160a0989075a165a38498649564816470547083a062506260528742654286a150619041604131404310421082a980a9a09892a6 box36647_10_gram382_run16_eq (run_from_eq row36647Orientation.signs 8 16 0xa381a36131a0a390639093708160a0989075a165a38498649564816470547083a062506260528742654286a150619041 box36647_10_gram382_run24_eq (run_from_eq row36647Orientation.signs 8 8 0xa381a36131a0a390639093708160a0989075a165a38498649564816470547083 box36647_10_gram382_run32_eq (box36647_10_gram382_run40_eq)))))

def box36647_10_gram382 : Tree 11 := .close 48 0xa381a36131a0a390639093708160a0989075a165a38498649564816470547083a062506260528742654286a150619041604131404310421082a980a9a09892a682a57495a4654265a1656194a084a96498649564856491648164a06240616041
private theorem box36647_10_gram382_checked : box36647_10_gram382.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram380_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram382_run (by decide +kernel)

def box36647_10_gram380 : Tree 11 := .split 9 0x90414210a08480614061a465426560525041 4 6 (-136319630653018) box36647_10_gram381 box36647_10_gram382
private theorem box36647_10_gram380_checked : box36647_10_gram380.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram379_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram380_run box36647_10_gram380_left_eq box36647_10_gram380_right_eq box36647_10_gram381_checked box36647_10_gram382_checked

private def box36647_10_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram379_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_10_gram383_run0 : Option (Grid 11) := box36647_10_gram383_run0Rows.map Grid.ofRows
private theorem box36647_10_gram383_run0_eq : (box36647_10_gram379_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_10_gram383_run0 := by decide +kernel

private theorem box36647_10_gram383_run : box36647_10_gram379_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_10_gram383_run0 :=
  box36647_10_gram383_run0_eq

def box36647_10_gram383 : Tree 11 := .close 2 0x65424251
private theorem box36647_10_gram383_checked : box36647_10_gram383.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram379_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram383_run (by decide +kernel)

def box36647_10_gram379 : Tree 11 := .split 11 0x604186a14051502143a882a5a265a165216581646152 4 5 (11066392646450) box36647_10_gram380 box36647_10_gram383
private theorem box36647_10_gram379_checked : box36647_10_gram379.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram378_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram379_run box36647_10_gram379_left_eq box36647_10_gram379_right_eq box36647_10_gram380_checked box36647_10_gram383_checked

private def box36647_10_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram378_right.bind (run row36647Orientation.signs 8 0xa25121a0a120a210a0982165a065a9649864a0625062645286a1904160414210a46561949164645240614210a084605280615061406160414065605250616041405286a15061406581646152605250615021a465a265426521656152))).map Grid.toRows)
private def box36647_10_gram384_run0 : Option (Grid 11) := box36647_10_gram384_run0Rows.map Grid.ofRows
private theorem box36647_10_gram384_run0_eq : (box36647_10_gram378_right.bind (run row36647Orientation.signs 8 0xa25121a0a120a210a0982165a065a9649864a0625062645286a1904160414210a46561949164645240614210a084605280615061406160414065605250616041405286a15061406581646152605250615021a465a265426521656152)) = box36647_10_gram384_run0 := by decide +kernel

private def box36647_10_gram384_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram384_run0.bind (run row36647Orientation.signs 8 0xa25121a0a120a210a0982165a065a9649864a0625062645286a1904160414210a46561949164645240614210a084605280615061406160414065605250616041405286a15061406581646152))).map Grid.toRows)
private def box36647_10_gram384_run8 : Option (Grid 11) := box36647_10_gram384_run8Rows.map Grid.ofRows
private theorem box36647_10_gram384_run8_eq : (box36647_10_gram384_run0.bind (run row36647Orientation.signs 8 0xa25121a0a120a210a0982165a065a9649864a0625062645286a1904160414210a46561949164645240614210a084605280615061406160414065605250616041405286a15061406581646152)) = box36647_10_gram384_run8 := by decide +kernel

private def box36647_10_gram384_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram384_run8.bind (run row36647Orientation.signs 8 0xa25121a0a120a210a0982165a065a9649864a0625062645286a1904160414210a46561949164645240614210a0846052806150614061604140656052))).map Grid.toRows)
private def box36647_10_gram384_run16 : Option (Grid 11) := box36647_10_gram384_run16Rows.map Grid.ofRows
private theorem box36647_10_gram384_run16_eq : (box36647_10_gram384_run8.bind (run row36647Orientation.signs 8 0xa25121a0a120a210a0982165a065a9649864a0625062645286a1904160414210a46561949164645240614210a0846052806150614061604140656052)) = box36647_10_gram384_run16 := by decide +kernel

private def box36647_10_gram384_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram384_run16.bind (run row36647Orientation.signs 8 0xa25121a0a120a210a0982165a065a9649864a0625062645286a1904160414210a46561949164645240614210))).map Grid.toRows)
private def box36647_10_gram384_run24 : Option (Grid 11) := box36647_10_gram384_run24Rows.map Grid.ofRows
private theorem box36647_10_gram384_run24_eq : (box36647_10_gram384_run16.bind (run row36647Orientation.signs 8 0xa25121a0a120a210a0982165a065a9649864a0625062645286a1904160414210a46561949164645240614210)) = box36647_10_gram384_run24 := by decide +kernel

private def box36647_10_gram384_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram384_run24.bind (run row36647Orientation.signs 8 0xa25121a0a120a210a0982165a065a9649864a0625062645286a19041))).map Grid.toRows)
private def box36647_10_gram384_run32 : Option (Grid 11) := box36647_10_gram384_run32Rows.map Grid.ofRows
private theorem box36647_10_gram384_run32_eq : (box36647_10_gram384_run24.bind (run row36647Orientation.signs 8 0xa25121a0a120a210a0982165a065a9649864a0625062645286a19041)) = box36647_10_gram384_run32 := by decide +kernel

private def box36647_10_gram384_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram384_run32.bind (run row36647Orientation.signs 6 0xa25121a0a120a210a0982165))).map Grid.toRows)
private def box36647_10_gram384_run40 : Option (Grid 11) := box36647_10_gram384_run40Rows.map Grid.ofRows
private theorem box36647_10_gram384_run40_eq : (box36647_10_gram384_run32.bind (run row36647Orientation.signs 6 0xa25121a0a120a210a0982165)) = box36647_10_gram384_run40 := by decide +kernel

private theorem box36647_10_gram384_run : box36647_10_gram378_right.bind (run row36647Orientation.signs 46 0xa25121a0a120a210a0982165a065a9649864a0625062645286a1904160414210a46561949164645240614210a084605280615061406160414065605250616041405286a15061406581646152605250615021a465a265426521656152) = box36647_10_gram384_run40 :=
  run_from_eq row36647Orientation.signs 8 38 0xa25121a0a120a210a0982165a065a9649864a0625062645286a1904160414210a46561949164645240614210a084605280615061406160414065605250616041405286a15061406581646152605250615021a465a265426521656152 box36647_10_gram384_run0_eq (run_from_eq row36647Orientation.signs 8 30 0xa25121a0a120a210a0982165a065a9649864a0625062645286a1904160414210a46561949164645240614210a084605280615061406160414065605250616041405286a15061406581646152 box36647_10_gram384_run8_eq (run_from_eq row36647Orientation.signs 8 22 0xa25121a0a120a210a0982165a065a9649864a0625062645286a1904160414210a46561949164645240614210a0846052806150614061604140656052 box36647_10_gram384_run16_eq (run_from_eq row36647Orientation.signs 8 14 0xa25121a0a120a210a0982165a065a9649864a0625062645286a1904160414210a46561949164645240614210 box36647_10_gram384_run24_eq (run_from_eq row36647Orientation.signs 8 6 0xa25121a0a120a210a0982165a065a9649864a0625062645286a19041 box36647_10_gram384_run32_eq (box36647_10_gram384_run40_eq)))))

def box36647_10_gram384 : Tree 11 := .close 46 0xa25121a0a120a210a0982165a065a9649864a0625062645286a1904160414210a46561949164645240614210a084605280615061406160414065605250616041405286a15061406581646152605250615021a465a265426521656152
private theorem box36647_10_gram384_checked : box36647_10_gram384.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram378_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram384_run (by decide +kernel)

def box36647_10_gram378 : Tree 11 := .split 13 0x86a481949864216561949164615221a6a46561949154a4514251 5 6 (123794306852360) box36647_10_gram379 box36647_10_gram384
private theorem box36647_10_gram378_checked : box36647_10_gram378.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram377_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram378_run box36647_10_gram378_left_eq box36647_10_gram378_right_eq box36647_10_gram379_checked box36647_10_gram384_checked

private def box36647_10_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram377_right.bind (run row36647Orientation.signs 8 0x6542425121a642656194915464524251))).map Grid.toRows)
private def box36647_10_gram385_run0 : Option (Grid 11) := box36647_10_gram385_run0Rows.map Grid.ofRows
private theorem box36647_10_gram385_run0_eq : (box36647_10_gram377_right.bind (run row36647Orientation.signs 8 0x6542425121a642656194915464524251)) = box36647_10_gram385_run0 := by decide +kernel

private theorem box36647_10_gram385_run : box36647_10_gram377_right.bind (run row36647Orientation.signs 8 0x6542425121a642656194915464524251) = box36647_10_gram385_run0 :=
  box36647_10_gram385_run0_eq

def box36647_10_gram385 : Tree 11 := .close 8 0x6542425121a642656194915464524251
private theorem box36647_10_gram385_checked : box36647_10_gram385.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram377_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram385_run (by decide +kernel)

def box36647_10_gram377 : Tree 11 := .split 8 0x615221a64265615242a621a661949564 4 5 (23591716447107) box36647_10_gram378 box36647_10_gram385
private theorem box36647_10_gram377_checked : box36647_10_gram377.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram376_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram377_run box36647_10_gram377_left_eq box36647_10_gram377_right_eq box36647_10_gram378_checked box36647_10_gram385_checked

private def box36647_10_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram376_right.bind (run row36647Orientation.signs 4 0x615242a621a66194))).map Grid.toRows)
private def box36647_10_gram386_run0 : Option (Grid 11) := box36647_10_gram386_run0Rows.map Grid.ofRows
private theorem box36647_10_gram386_run0_eq : (box36647_10_gram376_right.bind (run row36647Orientation.signs 4 0x615242a621a66194)) = box36647_10_gram386_run0 := by decide +kernel

private theorem box36647_10_gram386_run : box36647_10_gram376_right.bind (run row36647Orientation.signs 4 0x615242a621a66194) = box36647_10_gram386_run0 :=
  box36647_10_gram386_run0_eq

private def box36647_10_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram386_run0 0 0 4 5 (23591716447107) false).map Grid.toRows)
private def box36647_10_gram386_left : Option (Grid 11) := box36647_10_gram386_leftRows.map Grid.ofRows
private theorem box36647_10_gram386_left_eq : splitChild? row36647Orientation.signs box36647_10_gram386_run0 0 0 4 5 (23591716447107) false = box36647_10_gram386_left := by decide +kernel

private def box36647_10_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram386_run0 0 0 4 5 (23591716447107) true).map Grid.toRows)
private def box36647_10_gram386_right : Option (Grid 11) := box36647_10_gram386_rightRows.map Grid.ofRows
private theorem box36647_10_gram386_right_eq : splitChild? row36647Orientation.signs box36647_10_gram386_run0 0 0 4 5 (23591716447107) true = box36647_10_gram386_right := by decide +kernel

private def box36647_10_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram386_left.bind (run row36647Orientation.signs 8 0x6152216561949164615221a6619491544251))).map Grid.toRows)
private def box36647_10_gram387_run0 : Option (Grid 11) := box36647_10_gram387_run0Rows.map Grid.ofRows
private theorem box36647_10_gram387_run0_eq : (box36647_10_gram386_left.bind (run row36647Orientation.signs 8 0x6152216561949164615221a6619491544251)) = box36647_10_gram387_run0 := by decide +kernel

private def box36647_10_gram387_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram387_run0.bind (run row36647Orientation.signs 1 0x6152))).map Grid.toRows)
private def box36647_10_gram387_run8 : Option (Grid 11) := box36647_10_gram387_run8Rows.map Grid.ofRows
private theorem box36647_10_gram387_run8_eq : (box36647_10_gram387_run0.bind (run row36647Orientation.signs 1 0x6152)) = box36647_10_gram387_run8 := by decide +kernel

private theorem box36647_10_gram387_run : box36647_10_gram386_left.bind (run row36647Orientation.signs 9 0x6152216561949164615221a6619491544251) = box36647_10_gram387_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x6152216561949164615221a6619491544251 box36647_10_gram387_run0_eq (box36647_10_gram387_run8_eq)

private def box36647_10_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram387_run8 0 0 5 6 (123794306852360) false).map Grid.toRows)
private def box36647_10_gram387_left : Option (Grid 11) := box36647_10_gram387_leftRows.map Grid.ofRows
private theorem box36647_10_gram387_left_eq : splitChild? row36647Orientation.signs box36647_10_gram387_run8 0 0 5 6 (123794306852360) false = box36647_10_gram387_left := by decide +kernel

private def box36647_10_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram387_run8 0 0 5 6 (123794306852360) true).map Grid.toRows)
private def box36647_10_gram387_right : Option (Grid 11) := box36647_10_gram387_rightRows.map Grid.ofRows
private theorem box36647_10_gram387_right_eq : splitChild? row36647Orientation.signs box36647_10_gram387_run8 0 0 5 6 (123794306852360) true = box36647_10_gram387_right := by decide +kernel

private def box36647_10_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram387_left.bind (run row36647Orientation.signs 8 0x65424210406550626052506160414051502121656152))).map Grid.toRows)
private def box36647_10_gram388_run0 : Option (Grid 11) := box36647_10_gram388_run0Rows.map Grid.ofRows
private theorem box36647_10_gram388_run0_eq : (box36647_10_gram387_left.bind (run row36647Orientation.signs 8 0x65424210406550626052506160414051502121656152)) = box36647_10_gram388_run0 := by decide +kernel

private def box36647_10_gram388_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram388_run0.bind (run row36647Orientation.signs 3 0x654242104065))).map Grid.toRows)
private def box36647_10_gram388_run8 : Option (Grid 11) := box36647_10_gram388_run8Rows.map Grid.ofRows
private theorem box36647_10_gram388_run8_eq : (box36647_10_gram388_run0.bind (run row36647Orientation.signs 3 0x654242104065)) = box36647_10_gram388_run8 := by decide +kernel

private theorem box36647_10_gram388_run : box36647_10_gram387_left.bind (run row36647Orientation.signs 11 0x65424210406550626052506160414051502121656152) = box36647_10_gram388_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x65424210406550626052506160414051502121656152 box36647_10_gram388_run0_eq (box36647_10_gram388_run8_eq)

def box36647_10_gram388 : Tree 11 := .close 11 0x65424210406550626052506160414051502121656152
private theorem box36647_10_gram388_checked : box36647_10_gram388.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram387_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram388_run (by decide +kernel)

private def box36647_10_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram387_right.bind (run row36647Orientation.signs 8 0x1064605450626452605250614061604142104065619450626452615260525061))).map Grid.toRows)
private def box36647_10_gram389_run0 : Option (Grid 11) := box36647_10_gram389_run0Rows.map Grid.ofRows
private theorem box36647_10_gram389_run0_eq : (box36647_10_gram387_right.bind (run row36647Orientation.signs 8 0x1064605450626452605250614061604142104065619450626452615260525061)) = box36647_10_gram389_run0 := by decide +kernel

private def box36647_10_gram389_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram389_run0.bind (run row36647Orientation.signs 8 0x10646054506264526052506140616041))).map Grid.toRows)
private def box36647_10_gram389_run8 : Option (Grid 11) := box36647_10_gram389_run8Rows.map Grid.ofRows
private theorem box36647_10_gram389_run8_eq : (box36647_10_gram389_run0.bind (run row36647Orientation.signs 8 0x10646054506264526052506140616041)) = box36647_10_gram389_run8 := by decide +kernel

private theorem box36647_10_gram389_run : box36647_10_gram387_right.bind (run row36647Orientation.signs 16 0x1064605450626452605250614061604142104065619450626452615260525061) = box36647_10_gram389_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x1064605450626452605250614061604142104065619450626452615260525061 box36647_10_gram389_run0_eq (box36647_10_gram389_run8_eq)

def box36647_10_gram389 : Tree 11 := .close 16 0x1064605450626452605250614061604142104065619450626452615260525061
private theorem box36647_10_gram389_checked : box36647_10_gram389.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram387_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram389_run (by decide +kernel)

def box36647_10_gram387 : Tree 11 := .split 9 0x6152216561949164615221a6619491544251 5 6 (123794306852360) box36647_10_gram388 box36647_10_gram389
private theorem box36647_10_gram387_checked : box36647_10_gram387.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram386_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram387_run box36647_10_gram387_left_eq box36647_10_gram387_right_eq box36647_10_gram388_checked box36647_10_gram389_checked

private def box36647_10_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram386_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_10_gram390_run0 : Option (Grid 11) := box36647_10_gram390_run0Rows.map Grid.ofRows
private theorem box36647_10_gram390_run0_eq : (box36647_10_gram386_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_10_gram390_run0 := by decide +kernel

private theorem box36647_10_gram390_run : box36647_10_gram386_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_10_gram390_run0 :=
  box36647_10_gram390_run0_eq

def box36647_10_gram390 : Tree 11 := .close 2 0x65424251
private theorem box36647_10_gram390_checked : box36647_10_gram390.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram386_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram390_run (by decide +kernel)

def box36647_10_gram386 : Tree 11 := .split 4 0x615242a621a66194 4 5 (23591716447107) box36647_10_gram387 box36647_10_gram390
private theorem box36647_10_gram386_checked : box36647_10_gram386.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram376_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram386_run box36647_10_gram386_left_eq box36647_10_gram386_right_eq box36647_10_gram387_checked box36647_10_gram390_checked

def box36647_10_gram376 : Tree 11 := .split 3 0x615221a5a265 4 6 (-123794306852361) box36647_10_gram377 box36647_10_gram386
private theorem box36647_10_gram376_checked : box36647_10_gram376.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram375_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram376_run box36647_10_gram376_left_eq box36647_10_gram376_right_eq box36647_10_gram377_checked box36647_10_gram386_checked

private theorem box36647_10_gram391_run : box36647_10_gram375_right.bind (run row36647Orientation.signs 0 0x0) = box36647_10_gram375_right :=
  run_from_zero row36647Orientation.signs 0 box36647_10_gram375_right

private def box36647_10_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram375_right 0 0 4 6 (-123794306852361) false).map Grid.toRows)
private def box36647_10_gram391_left : Option (Grid 11) := box36647_10_gram391_leftRows.map Grid.ofRows
private theorem box36647_10_gram391_left_eq : splitChild? row36647Orientation.signs box36647_10_gram375_right 0 0 4 6 (-123794306852361) false = box36647_10_gram391_left := by decide +kernel

private def box36647_10_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram375_right 0 0 4 6 (-123794306852361) true).map Grid.toRows)
private def box36647_10_gram391_right : Option (Grid 11) := box36647_10_gram391_rightRows.map Grid.ofRows
private theorem box36647_10_gram391_right_eq : splitChild? row36647Orientation.signs box36647_10_gram375_right 0 0 4 6 (-123794306852361) true = box36647_10_gram391_right := by decide +kernel

private theorem box36647_10_gram392_run : box36647_10_gram391_left.bind (run row36647Orientation.signs 0 0x0) = box36647_10_gram391_left :=
  run_from_zero row36647Orientation.signs 0 box36647_10_gram391_left

private def box36647_10_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram391_left 0 0 5 6 (173895602054986) false).map Grid.toRows)
private def box36647_10_gram392_left : Option (Grid 11) := box36647_10_gram392_leftRows.map Grid.ofRows
private theorem box36647_10_gram392_left_eq : splitChild? row36647Orientation.signs box36647_10_gram391_left 0 0 5 6 (173895602054986) false = box36647_10_gram392_left := by decide +kernel

private def box36647_10_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram391_left 0 0 5 6 (173895602054986) true).map Grid.toRows)
private def box36647_10_gram392_right : Option (Grid 11) := box36647_10_gram392_rightRows.map Grid.ofRows
private theorem box36647_10_gram392_right_eq : splitChild? row36647Orientation.signs box36647_10_gram391_left 0 0 5 6 (173895602054986) true = box36647_10_gram392_right := by decide +kernel

private def box36647_10_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram392_left.bind (run row36647Orientation.signs 3 0x42a621a5a265))).map Grid.toRows)
private def box36647_10_gram393_run0 : Option (Grid 11) := box36647_10_gram393_run0Rows.map Grid.ofRows
private theorem box36647_10_gram393_run0_eq : (box36647_10_gram392_left.bind (run row36647Orientation.signs 3 0x42a621a5a265)) = box36647_10_gram393_run0 := by decide +kernel

private theorem box36647_10_gram393_run : box36647_10_gram392_left.bind (run row36647Orientation.signs 3 0x42a621a5a265) = box36647_10_gram393_run0 :=
  box36647_10_gram393_run0_eq

private def box36647_10_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram393_run0 0 0 4 5 (23591716447107) false).map Grid.toRows)
private def box36647_10_gram393_left : Option (Grid 11) := box36647_10_gram393_leftRows.map Grid.ofRows
private theorem box36647_10_gram393_left_eq : splitChild? row36647Orientation.signs box36647_10_gram393_run0 0 0 4 5 (23591716447107) false = box36647_10_gram393_left := by decide +kernel

private def box36647_10_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram393_run0 0 0 4 5 (23591716447107) true).map Grid.toRows)
private def box36647_10_gram393_right : Option (Grid 11) := box36647_10_gram393_rightRows.map Grid.ofRows
private theorem box36647_10_gram393_right_eq : splitChild? row36647Orientation.signs box36647_10_gram393_run0 0 0 4 5 (23591716447107) true = box36647_10_gram393_right := by decide +kernel

private def box36647_10_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram393_left.bind (run row36647Orientation.signs 2 0x50624265))).map Grid.toRows)
private def box36647_10_gram394_run0 : Option (Grid 11) := box36647_10_gram394_run0Rows.map Grid.ofRows
private theorem box36647_10_gram394_run0_eq : (box36647_10_gram393_left.bind (run row36647Orientation.signs 2 0x50624265)) = box36647_10_gram394_run0 := by decide +kernel

private theorem box36647_10_gram394_run : box36647_10_gram393_left.bind (run row36647Orientation.signs 2 0x50624265) = box36647_10_gram394_run0 :=
  box36647_10_gram394_run0_eq

private def box36647_10_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram394_run0 0 0 4 5 (11066392646450) false).map Grid.toRows)
private def box36647_10_gram394_left : Option (Grid 11) := box36647_10_gram394_leftRows.map Grid.ofRows
private theorem box36647_10_gram394_left_eq : splitChild? row36647Orientation.signs box36647_10_gram394_run0 0 0 4 5 (11066392646450) false = box36647_10_gram394_left := by decide +kernel

private def box36647_10_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram394_run0 0 0 4 5 (11066392646450) true).map Grid.toRows)
private def box36647_10_gram394_right : Option (Grid 11) := box36647_10_gram394_rightRows.map Grid.ofRows
private theorem box36647_10_gram394_right_eq : splitChild? row36647Orientation.signs box36647_10_gram394_run0 0 0 4 5 (11066392646450) true = box36647_10_gram394_right := by decide +kernel

private def box36647_10_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram394_left.bind (run row36647Orientation.signs 8 0x65a0a098a084a964985490548054504285a68096a465904186909864956490546054645240619041421086a495649164645261525042406121504210a46561946452615260525042406121504210615250424061405121504210615260524052504242104265619491542154a062506260524052425140515041))).map Grid.toRows)
private def box36647_10_gram395_run0 : Option (Grid 11) := box36647_10_gram395_run0Rows.map Grid.ofRows
private theorem box36647_10_gram395_run0_eq : (box36647_10_gram394_left.bind (run row36647Orientation.signs 8 0x65a0a098a084a964985490548054504285a68096a465904186909864956490546054645240619041421086a495649164645261525042406121504210a46561946452615260525042406121504210615250424061405121504210615260524052504242104265619491542154a062506260524052425140515041)) = box36647_10_gram395_run0 := by decide +kernel

private def box36647_10_gram395_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram395_run0.bind (run row36647Orientation.signs 8 0x65a0a098a084a964985490548054504285a68096a465904186909864956490546054645240619041421086a495649164645261525042406121504210a4656194645261526052504240612150421061525042406140512150421061526052405250424210426561949154))).map Grid.toRows)
private def box36647_10_gram395_run8 : Option (Grid 11) := box36647_10_gram395_run8Rows.map Grid.ofRows
private theorem box36647_10_gram395_run8_eq : (box36647_10_gram395_run0.bind (run row36647Orientation.signs 8 0x65a0a098a084a964985490548054504285a68096a465904186909864956490546054645240619041421086a495649164645261525042406121504210a4656194645261526052504240612150421061525042406140512150421061526052405250424210426561949154)) = box36647_10_gram395_run8 := by decide +kernel

private def box36647_10_gram395_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram395_run8.bind (run row36647Orientation.signs 8 0x65a0a098a084a964985490548054504285a68096a465904186909864956490546054645240619041421086a495649164645261525042406121504210a46561946452615260525042406121504210615250424061405121504210))).map Grid.toRows)
private def box36647_10_gram395_run16 : Option (Grid 11) := box36647_10_gram395_run16Rows.map Grid.ofRows
private theorem box36647_10_gram395_run16_eq : (box36647_10_gram395_run8.bind (run row36647Orientation.signs 8 0x65a0a098a084a964985490548054504285a68096a465904186909864956490546054645240619041421086a495649164645261525042406121504210a46561946452615260525042406121504210615250424061405121504210)) = box36647_10_gram395_run16 := by decide +kernel

private def box36647_10_gram395_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram395_run16.bind (run row36647Orientation.signs 8 0x65a0a098a084a964985490548054504285a68096a465904186909864956490546054645240619041421086a495649164645261525042406121504210a465619464526152605250424061))).map Grid.toRows)
private def box36647_10_gram395_run24 : Option (Grid 11) := box36647_10_gram395_run24Rows.map Grid.ofRows
private theorem box36647_10_gram395_run24_eq : (box36647_10_gram395_run16.bind (run row36647Orientation.signs 8 0x65a0a098a084a964985490548054504285a68096a465904186909864956490546054645240619041421086a495649164645261525042406121504210a465619464526152605250424061)) = box36647_10_gram395_run24 := by decide +kernel

private def box36647_10_gram395_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram395_run24.bind (run row36647Orientation.signs 8 0x65a0a098a084a964985490548054504285a68096a465904186909864956490546054645240619041421086a49564916464526152504240612150))).map Grid.toRows)
private def box36647_10_gram395_run32 : Option (Grid 11) := box36647_10_gram395_run32Rows.map Grid.ofRows
private theorem box36647_10_gram395_run32_eq : (box36647_10_gram395_run24.bind (run row36647Orientation.signs 8 0x65a0a098a084a964985490548054504285a68096a465904186909864956490546054645240619041421086a49564916464526152504240612150)) = box36647_10_gram395_run32 := by decide +kernel

private def box36647_10_gram395_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram395_run32.bind (run row36647Orientation.signs 8 0x65a0a098a084a964985490548054504285a68096a4659041869098649564905460546452406190414210))).map Grid.toRows)
private def box36647_10_gram395_run40 : Option (Grid 11) := box36647_10_gram395_run40Rows.map Grid.ofRows
private theorem box36647_10_gram395_run40_eq : (box36647_10_gram395_run32.bind (run row36647Orientation.signs 8 0x65a0a098a084a964985490548054504285a68096a4659041869098649564905460546452406190414210)) = box36647_10_gram395_run40 := by decide +kernel

private def box36647_10_gram395_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram395_run40.bind (run row36647Orientation.signs 8 0x65a0a098a084a964985490548054504285a68096a46590418690))).map Grid.toRows)
private def box36647_10_gram395_run48 : Option (Grid 11) := box36647_10_gram395_run48Rows.map Grid.ofRows
private theorem box36647_10_gram395_run48_eq : (box36647_10_gram395_run40.bind (run row36647Orientation.signs 8 0x65a0a098a084a964985490548054504285a68096a46590418690)) = box36647_10_gram395_run48 := by decide +kernel

private def box36647_10_gram395_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram395_run48.bind (run row36647Orientation.signs 5 0x65a0a098a084a9649854))).map Grid.toRows)
private def box36647_10_gram395_run56 : Option (Grid 11) := box36647_10_gram395_run56Rows.map Grid.ofRows
private theorem box36647_10_gram395_run56_eq : (box36647_10_gram395_run48.bind (run row36647Orientation.signs 5 0x65a0a098a084a9649854)) = box36647_10_gram395_run56 := by decide +kernel

private theorem box36647_10_gram395_run : box36647_10_gram394_left.bind (run row36647Orientation.signs 61 0x65a0a098a084a964985490548054504285a68096a465904186909864956490546054645240619041421086a495649164645261525042406121504210a46561946452615260525042406121504210615250424061405121504210615260524052504242104265619491542154a062506260524052425140515041) = box36647_10_gram395_run56 :=
  run_from_eq row36647Orientation.signs 8 53 0x65a0a098a084a964985490548054504285a68096a465904186909864956490546054645240619041421086a495649164645261525042406121504210a46561946452615260525042406121504210615250424061405121504210615260524052504242104265619491542154a062506260524052425140515041 box36647_10_gram395_run0_eq (run_from_eq row36647Orientation.signs 8 45 0x65a0a098a084a964985490548054504285a68096a465904186909864956490546054645240619041421086a495649164645261525042406121504210a4656194645261526052504240612150421061525042406140512150421061526052405250424210426561949154 box36647_10_gram395_run8_eq (run_from_eq row36647Orientation.signs 8 37 0x65a0a098a084a964985490548054504285a68096a465904186909864956490546054645240619041421086a495649164645261525042406121504210a46561946452615260525042406121504210615250424061405121504210 box36647_10_gram395_run16_eq (run_from_eq row36647Orientation.signs 8 29 0x65a0a098a084a964985490548054504285a68096a465904186909864956490546054645240619041421086a495649164645261525042406121504210a465619464526152605250424061 box36647_10_gram395_run24_eq (run_from_eq row36647Orientation.signs 8 21 0x65a0a098a084a964985490548054504285a68096a465904186909864956490546054645240619041421086a49564916464526152504240612150 box36647_10_gram395_run32_eq (run_from_eq row36647Orientation.signs 8 13 0x65a0a098a084a964985490548054504285a68096a4659041869098649564905460546452406190414210 box36647_10_gram395_run40_eq (run_from_eq row36647Orientation.signs 8 5 0x65a0a098a084a964985490548054504285a68096a46590418690 box36647_10_gram395_run48_eq (box36647_10_gram395_run56_eq)))))))

def box36647_10_gram395 : Tree 11 := .close 61 0x65a0a098a084a964985490548054504285a68096a465904186909864956490546054645240619041421086a495649164645261525042406121504210a46561946452615260525042406121504210615250424061405121504210615260524052504242104265619491542154a062506260524052425140515041
private theorem box36647_10_gram395_checked : box36647_10_gram395.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram394_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram395_run (by decide +kernel)

private def box36647_10_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram394_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_10_gram396_run0 : Option (Grid 11) := box36647_10_gram396_run0Rows.map Grid.ofRows
private theorem box36647_10_gram396_run0_eq : (box36647_10_gram394_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_10_gram396_run0 := by decide +kernel

private theorem box36647_10_gram396_run : box36647_10_gram394_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_10_gram396_run0 :=
  box36647_10_gram396_run0_eq

def box36647_10_gram396 : Tree 11 := .close 2 0x65424251
private theorem box36647_10_gram396_checked : box36647_10_gram396.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram394_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram396_run (by decide +kernel)

def box36647_10_gram394 : Tree 11 := .split 2 0x50624265 4 5 (11066392646450) box36647_10_gram395 box36647_10_gram396
private theorem box36647_10_gram394_checked : box36647_10_gram394.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram393_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram394_run box36647_10_gram394_left_eq box36647_10_gram394_right_eq box36647_10_gram395_checked box36647_10_gram396_checked

private def box36647_10_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram393_right.bind (run row36647Orientation.signs 3 0x645242654251))).map Grid.toRows)
private def box36647_10_gram397_run0 : Option (Grid 11) := box36647_10_gram397_run0Rows.map Grid.ofRows
private theorem box36647_10_gram397_run0_eq : (box36647_10_gram393_right.bind (run row36647Orientation.signs 3 0x645242654251)) = box36647_10_gram397_run0 := by decide +kernel

private theorem box36647_10_gram397_run : box36647_10_gram393_right.bind (run row36647Orientation.signs 3 0x645242654251) = box36647_10_gram397_run0 :=
  box36647_10_gram397_run0_eq

def box36647_10_gram397 : Tree 11 := .close 3 0x645242654251
private theorem box36647_10_gram397_checked : box36647_10_gram397.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram393_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram397_run (by decide +kernel)

def box36647_10_gram393 : Tree 11 := .split 3 0x42a621a5a265 4 5 (23591716447107) box36647_10_gram394 box36647_10_gram397
private theorem box36647_10_gram393_checked : box36647_10_gram393.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram392_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram393_run box36647_10_gram393_left_eq box36647_10_gram393_right_eq box36647_10_gram394_checked box36647_10_gram397_checked

private def box36647_10_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram392_right.bind (run row36647Orientation.signs 5 0x429676a5a75221a5a265))).map Grid.toRows)
private def box36647_10_gram398_run0 : Option (Grid 11) := box36647_10_gram398_run0Rows.map Grid.ofRows
private theorem box36647_10_gram398_run0_eq : (box36647_10_gram392_right.bind (run row36647Orientation.signs 5 0x429676a5a75221a5a265)) = box36647_10_gram398_run0 := by decide +kernel

private theorem box36647_10_gram398_run : box36647_10_gram392_right.bind (run row36647Orientation.signs 5 0x429676a5a75221a5a265) = box36647_10_gram398_run0 :=
  box36647_10_gram398_run0_eq

private def box36647_10_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram398_run0 0 0 4 5 (23591716447107) false).map Grid.toRows)
private def box36647_10_gram398_left : Option (Grid 11) := box36647_10_gram398_leftRows.map Grid.ofRows
private theorem box36647_10_gram398_left_eq : splitChild? row36647Orientation.signs box36647_10_gram398_run0 0 0 4 5 (23591716447107) false = box36647_10_gram398_left := by decide +kernel

private def box36647_10_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram398_run0 0 0 4 5 (23591716447107) true).map Grid.toRows)
private def box36647_10_gram398_right : Option (Grid 11) := box36647_10_gram398_rightRows.map Grid.ofRows
private theorem box36647_10_gram398_right_eq : splitChild? row36647Orientation.signs box36647_10_gram398_run0 0 0 4 5 (23591716447107) true = box36647_10_gram398_right := by decide +kernel

private def box36647_10_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram398_left.bind (run row36647Orientation.signs 3 0x904195644051))).map Grid.toRows)
private def box36647_10_gram399_run0 : Option (Grid 11) := box36647_10_gram399_run0Rows.map Grid.ofRows
private theorem box36647_10_gram399_run0_eq : (box36647_10_gram398_left.bind (run row36647Orientation.signs 3 0x904195644051)) = box36647_10_gram399_run0 := by decide +kernel

private theorem box36647_10_gram399_run : box36647_10_gram398_left.bind (run row36647Orientation.signs 3 0x904195644051) = box36647_10_gram399_run0 :=
  box36647_10_gram399_run0_eq

private def box36647_10_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram399_run0 0 0 5 6 (186420925855643) false).map Grid.toRows)
private def box36647_10_gram399_left : Option (Grid 11) := box36647_10_gram399_leftRows.map Grid.ofRows
private theorem box36647_10_gram399_left_eq : splitChild? row36647Orientation.signs box36647_10_gram399_run0 0 0 5 6 (186420925855643) false = box36647_10_gram399_left := by decide +kernel

private def box36647_10_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram399_run0 0 0 5 6 (186420925855643) true).map Grid.toRows)
private def box36647_10_gram399_right : Option (Grid 11) := box36647_10_gram399_rightRows.map Grid.ofRows
private theorem box36647_10_gram399_right_eq : splitChild? row36647Orientation.signs box36647_10_gram399_run0 0 0 5 6 (186420925855643) true = box36647_10_gram399_right := by decide +kernel

private def box36647_10_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram399_left.bind (run row36647Orientation.signs 6 0x98645062605286a4a4654265))).map Grid.toRows)
private def box36647_10_gram400_run0 : Option (Grid 11) := box36647_10_gram400_run0Rows.map Grid.ofRows
private theorem box36647_10_gram400_run0_eq : (box36647_10_gram399_left.bind (run row36647Orientation.signs 6 0x98645062605286a4a4654265)) = box36647_10_gram400_run0 := by decide +kernel

private theorem box36647_10_gram400_run : box36647_10_gram399_left.bind (run row36647Orientation.signs 6 0x98645062605286a4a4654265) = box36647_10_gram400_run0 :=
  box36647_10_gram400_run0_eq

private def box36647_10_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram400_run0 0 0 4 5 (11066392646450) false).map Grid.toRows)
private def box36647_10_gram400_left : Option (Grid 11) := box36647_10_gram400_leftRows.map Grid.ofRows
private theorem box36647_10_gram400_left_eq : splitChild? row36647Orientation.signs box36647_10_gram400_run0 0 0 4 5 (11066392646450) false = box36647_10_gram400_left := by decide +kernel

private def box36647_10_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram400_run0 0 0 4 5 (11066392646450) true).map Grid.toRows)
private def box36647_10_gram400_right : Option (Grid 11) := box36647_10_gram400_rightRows.map Grid.ofRows
private theorem box36647_10_gram400_right_eq : splitChild? row36647Orientation.signs box36647_10_gram400_run0 0 0 4 5 (11066392646450) true = box36647_10_gram400_right := by decide +kernel

private def box36647_10_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram400_left.bind (run row36647Orientation.signs 8 0xa0988096a964986490546452421090a840a88096a06586a4a084a9649054a05260524052504242108096a4654265956421549054506260524052425140515041))).map Grid.toRows)
private def box36647_10_gram401_run0 : Option (Grid 11) := box36647_10_gram401_run0Rows.map Grid.ofRows
private theorem box36647_10_gram401_run0_eq : (box36647_10_gram400_left.bind (run row36647Orientation.signs 8 0xa0988096a964986490546452421090a840a88096a06586a4a084a9649054a05260524052504242108096a4654265956421549054506260524052425140515041)) = box36647_10_gram401_run0 := by decide +kernel

private def box36647_10_gram401_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram401_run0.bind (run row36647Orientation.signs 8 0xa0988096a964986490546452421090a840a88096a06586a4a084a9649054a05260524052504242108096a46542659564))).map Grid.toRows)
private def box36647_10_gram401_run8 : Option (Grid 11) := box36647_10_gram401_run8Rows.map Grid.ofRows
private theorem box36647_10_gram401_run8_eq : (box36647_10_gram401_run0.bind (run row36647Orientation.signs 8 0xa0988096a964986490546452421090a840a88096a06586a4a084a9649054a05260524052504242108096a46542659564)) = box36647_10_gram401_run8 := by decide +kernel

private def box36647_10_gram401_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram401_run8.bind (run row36647Orientation.signs 8 0xa0988096a964986490546452421090a840a88096a06586a4a084a9649054a052))).map Grid.toRows)
private def box36647_10_gram401_run16 : Option (Grid 11) := box36647_10_gram401_run16Rows.map Grid.ofRows
private theorem box36647_10_gram401_run16_eq : (box36647_10_gram401_run8.bind (run row36647Orientation.signs 8 0xa0988096a964986490546452421090a840a88096a06586a4a084a9649054a052)) = box36647_10_gram401_run16 := by decide +kernel

private def box36647_10_gram401_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram401_run16.bind (run row36647Orientation.signs 8 0xa0988096a964986490546452421090a8))).map Grid.toRows)
private def box36647_10_gram401_run24 : Option (Grid 11) := box36647_10_gram401_run24Rows.map Grid.ofRows
private theorem box36647_10_gram401_run24_eq : (box36647_10_gram401_run16.bind (run row36647Orientation.signs 8 0xa0988096a964986490546452421090a8)) = box36647_10_gram401_run24 := by decide +kernel

private theorem box36647_10_gram401_run : box36647_10_gram400_left.bind (run row36647Orientation.signs 32 0xa0988096a964986490546452421090a840a88096a06586a4a084a9649054a05260524052504242108096a4654265956421549054506260524052425140515041) = box36647_10_gram401_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0xa0988096a964986490546452421090a840a88096a06586a4a084a9649054a05260524052504242108096a4654265956421549054506260524052425140515041 box36647_10_gram401_run0_eq (run_from_eq row36647Orientation.signs 8 16 0xa0988096a964986490546452421090a840a88096a06586a4a084a9649054a05260524052504242108096a46542659564 box36647_10_gram401_run8_eq (run_from_eq row36647Orientation.signs 8 8 0xa0988096a964986490546452421090a840a88096a06586a4a084a9649054a052 box36647_10_gram401_run16_eq (box36647_10_gram401_run24_eq)))

def box36647_10_gram401 : Tree 11 := .close 32 0xa0988096a964986490546452421090a840a88096a06586a4a084a9649054a05260524052504242108096a4654265956421549054506260524052425140515041
private theorem box36647_10_gram401_checked : box36647_10_gram401.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram400_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram401_run (by decide +kernel)

private def box36647_10_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram400_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_10_gram402_run0 : Option (Grid 11) := box36647_10_gram402_run0Rows.map Grid.ofRows
private theorem box36647_10_gram402_run0_eq : (box36647_10_gram400_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_10_gram402_run0 := by decide +kernel

private theorem box36647_10_gram402_run : box36647_10_gram400_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_10_gram402_run0 :=
  box36647_10_gram402_run0_eq

def box36647_10_gram402 : Tree 11 := .close 2 0x65424251
private theorem box36647_10_gram402_checked : box36647_10_gram402.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram400_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram402_run (by decide +kernel)

def box36647_10_gram400 : Tree 11 := .split 6 0x98645062605286a4a4654265 4 5 (11066392646450) box36647_10_gram401 box36647_10_gram402
private theorem box36647_10_gram400_checked : box36647_10_gram400.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram399_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram400_run box36647_10_gram400_left_eq box36647_10_gram400_right_eq box36647_10_gram401_checked box36647_10_gram402_checked

private def box36647_10_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram399_right.bind (run row36647Orientation.signs 8 0x327043a87041a321327031767495a1756175716598646372615276a521a5a17571a2a75272a5a765a465a2654265))).map Grid.toRows)
private def box36647_10_gram403_run0 : Option (Grid 11) := box36647_10_gram403_run0Rows.map Grid.ofRows
private theorem box36647_10_gram403_run0_eq : (box36647_10_gram399_right.bind (run row36647Orientation.signs 8 0x327043a87041a321327031767495a1756175716598646372615276a521a5a17571a2a75272a5a765a465a2654265)) = box36647_10_gram403_run0 := by decide +kernel

private def box36647_10_gram403_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram403_run0.bind (run row36647Orientation.signs 8 0x327043a87041a321327031767495a1756175716598646372615276a521a5))).map Grid.toRows)
private def box36647_10_gram403_run8 : Option (Grid 11) := box36647_10_gram403_run8Rows.map Grid.ofRows
private theorem box36647_10_gram403_run8_eq : (box36647_10_gram403_run0.bind (run row36647Orientation.signs 8 0x327043a87041a321327031767495a1756175716598646372615276a521a5)) = box36647_10_gram403_run8 := by decide +kernel

private def box36647_10_gram403_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram403_run8.bind (run row36647Orientation.signs 7 0x327043a87041a321327031767495))).map Grid.toRows)
private def box36647_10_gram403_run16 : Option (Grid 11) := box36647_10_gram403_run16Rows.map Grid.ofRows
private theorem box36647_10_gram403_run16_eq : (box36647_10_gram403_run8.bind (run row36647Orientation.signs 7 0x327043a87041a321327031767495)) = box36647_10_gram403_run16 := by decide +kernel

private theorem box36647_10_gram403_run : box36647_10_gram399_right.bind (run row36647Orientation.signs 23 0x327043a87041a321327031767495a1756175716598646372615276a521a5a17571a2a75272a5a765a465a2654265) = box36647_10_gram403_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x327043a87041a321327031767495a1756175716598646372615276a521a5a17571a2a75272a5a765a465a2654265 box36647_10_gram403_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x327043a87041a321327031767495a1756175716598646372615276a521a5 box36647_10_gram403_run8_eq (box36647_10_gram403_run16_eq))

private def box36647_10_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram403_run16 0 0 4 5 (11066392646450) false).map Grid.toRows)
private def box36647_10_gram403_left : Option (Grid 11) := box36647_10_gram403_leftRows.map Grid.ofRows
private theorem box36647_10_gram403_left_eq : splitChild? row36647Orientation.signs box36647_10_gram403_run16 0 0 4 5 (11066392646450) false = box36647_10_gram403_left := by decide +kernel

private def box36647_10_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram403_run16 0 0 4 5 (11066392646450) true).map Grid.toRows)
private def box36647_10_gram403_right : Option (Grid 11) := box36647_10_gram403_rightRows.map Grid.ofRows
private theorem box36647_10_gram403_right_eq : splitChild? row36647Orientation.signs box36647_10_gram403_run16 0 0 4 5 (11066392646450) true = box36647_10_gram403_right := by decide +kernel

private def box36647_10_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram403_left.bind (run row36647Orientation.signs 8 0xa4828230421082a982a6807686a4a9649254804360524052504232a170614210a465426531545062605240525342425140515041))).map Grid.toRows)
private def box36647_10_gram404_run0 : Option (Grid 11) := box36647_10_gram404_run0Rows.map Grid.ofRows
private theorem box36647_10_gram404_run0_eq : (box36647_10_gram403_left.bind (run row36647Orientation.signs 8 0xa4828230421082a982a6807686a4a9649254804360524052504232a170614210a465426531545062605240525342425140515041)) = box36647_10_gram404_run0 := by decide +kernel

private def box36647_10_gram404_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram404_run0.bind (run row36647Orientation.signs 8 0xa4828230421082a982a6807686a4a9649254804360524052504232a170614210a4654265))).map Grid.toRows)
private def box36647_10_gram404_run8 : Option (Grid 11) := box36647_10_gram404_run8Rows.map Grid.ofRows
private theorem box36647_10_gram404_run8_eq : (box36647_10_gram404_run0.bind (run row36647Orientation.signs 8 0xa4828230421082a982a6807686a4a9649254804360524052504232a170614210a4654265)) = box36647_10_gram404_run8 := by decide +kernel

private def box36647_10_gram404_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram404_run8.bind (run row36647Orientation.signs 8 0xa4828230421082a982a6807686a4a96492548043))).map Grid.toRows)
private def box36647_10_gram404_run16 : Option (Grid 11) := box36647_10_gram404_run16Rows.map Grid.ofRows
private theorem box36647_10_gram404_run16_eq : (box36647_10_gram404_run8.bind (run row36647Orientation.signs 8 0xa4828230421082a982a6807686a4a96492548043)) = box36647_10_gram404_run16 := by decide +kernel

private def box36647_10_gram404_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram404_run16.bind (run row36647Orientation.signs 2 0xa4828230))).map Grid.toRows)
private def box36647_10_gram404_run24 : Option (Grid 11) := box36647_10_gram404_run24Rows.map Grid.ofRows
private theorem box36647_10_gram404_run24_eq : (box36647_10_gram404_run16.bind (run row36647Orientation.signs 2 0xa4828230)) = box36647_10_gram404_run24 := by decide +kernel

private theorem box36647_10_gram404_run : box36647_10_gram403_left.bind (run row36647Orientation.signs 26 0xa4828230421082a982a6807686a4a9649254804360524052504232a170614210a465426531545062605240525342425140515041) = box36647_10_gram404_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0xa4828230421082a982a6807686a4a9649254804360524052504232a170614210a465426531545062605240525342425140515041 box36647_10_gram404_run0_eq (run_from_eq row36647Orientation.signs 8 10 0xa4828230421082a982a6807686a4a9649254804360524052504232a170614210a4654265 box36647_10_gram404_run8_eq (run_from_eq row36647Orientation.signs 8 2 0xa4828230421082a982a6807686a4a96492548043 box36647_10_gram404_run16_eq (box36647_10_gram404_run24_eq)))

def box36647_10_gram404 : Tree 11 := .close 26 0xa4828230421082a982a6807686a4a9649254804360524052504232a170614210a465426531545062605240525342425140515041
private theorem box36647_10_gram404_checked : box36647_10_gram404.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram403_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram404_run (by decide +kernel)

private def box36647_10_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram403_right.bind (run row36647Orientation.signs 2 0x52644251))).map Grid.toRows)
private def box36647_10_gram405_run0 : Option (Grid 11) := box36647_10_gram405_run0Rows.map Grid.ofRows
private theorem box36647_10_gram405_run0_eq : (box36647_10_gram403_right.bind (run row36647Orientation.signs 2 0x52644251)) = box36647_10_gram405_run0 := by decide +kernel

private theorem box36647_10_gram405_run : box36647_10_gram403_right.bind (run row36647Orientation.signs 2 0x52644251) = box36647_10_gram405_run0 :=
  box36647_10_gram405_run0_eq

def box36647_10_gram405 : Tree 11 := .close 2 0x52644251
private theorem box36647_10_gram405_checked : box36647_10_gram405.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram403_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram405_run (by decide +kernel)

def box36647_10_gram403 : Tree 11 := .split 23 0x327043a87041a321327031767495a1756175716598646372615276a521a5a17571a2a75272a5a765a465a2654265 4 5 (11066392646450) box36647_10_gram404 box36647_10_gram405
private theorem box36647_10_gram403_checked : box36647_10_gram403.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram399_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram403_run box36647_10_gram403_left_eq box36647_10_gram403_right_eq box36647_10_gram404_checked box36647_10_gram405_checked

def box36647_10_gram399 : Tree 11 := .split 3 0x904195644051 5 6 (186420925855643) box36647_10_gram400 box36647_10_gram403
private theorem box36647_10_gram399_checked : box36647_10_gram399.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram398_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram399_run box36647_10_gram399_left_eq box36647_10_gram399_right_eq box36647_10_gram400_checked box36647_10_gram403_checked

private def box36647_10_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram398_right.bind (run row36647Orientation.signs 8 0x964242519276217692649254645261524296217661949254915461524251427674959564))).map Grid.toRows)
private def box36647_10_gram406_run0 : Option (Grid 11) := box36647_10_gram406_run0Rows.map Grid.ofRows
private theorem box36647_10_gram406_run0_eq : (box36647_10_gram398_right.bind (run row36647Orientation.signs 8 0x964242519276217692649254645261524296217661949254915461524251427674959564)) = box36647_10_gram406_run0 := by decide +kernel

private def box36647_10_gram406_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram406_run0.bind (run row36647Orientation.signs 8 0x9642425192762176926492546452615242962176))).map Grid.toRows)
private def box36647_10_gram406_run8 : Option (Grid 11) := box36647_10_gram406_run8Rows.map Grid.ofRows
private theorem box36647_10_gram406_run8_eq : (box36647_10_gram406_run0.bind (run row36647Orientation.signs 8 0x9642425192762176926492546452615242962176)) = box36647_10_gram406_run8 := by decide +kernel

private def box36647_10_gram406_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram406_run8.bind (run row36647Orientation.signs 2 0x96424251))).map Grid.toRows)
private def box36647_10_gram406_run16 : Option (Grid 11) := box36647_10_gram406_run16Rows.map Grid.ofRows
private theorem box36647_10_gram406_run16_eq : (box36647_10_gram406_run8.bind (run row36647Orientation.signs 2 0x96424251)) = box36647_10_gram406_run16 := by decide +kernel

private theorem box36647_10_gram406_run : box36647_10_gram398_right.bind (run row36647Orientation.signs 18 0x964242519276217692649254645261524296217661949254915461524251427674959564) = box36647_10_gram406_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x964242519276217692649254645261524296217661949254915461524251427674959564 box36647_10_gram406_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x9642425192762176926492546452615242962176 box36647_10_gram406_run8_eq (box36647_10_gram406_run16_eq))

def box36647_10_gram406 : Tree 11 := .close 18 0x964242519276217692649254645261524296217661949254915461524251427674959564
private theorem box36647_10_gram406_checked : box36647_10_gram406.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram398_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram406_run (by decide +kernel)

def box36647_10_gram398 : Tree 11 := .split 5 0x429676a5a75221a5a265 4 5 (23591716447107) box36647_10_gram399 box36647_10_gram406
private theorem box36647_10_gram398_checked : box36647_10_gram398.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram392_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram398_run box36647_10_gram398_left_eq box36647_10_gram398_right_eq box36647_10_gram399_checked box36647_10_gram406_checked

def box36647_10_gram392 : Tree 11 := .split 0 0x0 5 6 (173895602054986) box36647_10_gram393 box36647_10_gram398
private theorem box36647_10_gram392_checked : box36647_10_gram392.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram391_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram392_run box36647_10_gram392_left_eq box36647_10_gram392_right_eq box36647_10_gram393_checked box36647_10_gram398_checked

private def box36647_10_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram391_right.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_10_gram407_run0 : Option (Grid 11) := box36647_10_gram407_run0Rows.map Grid.ofRows
private theorem box36647_10_gram407_run0_eq : (box36647_10_gram391_right.bind (run row36647Orientation.signs 1 0x4296)) = box36647_10_gram407_run0 := by decide +kernel

private theorem box36647_10_gram407_run : box36647_10_gram391_right.bind (run row36647Orientation.signs 1 0x4296) = box36647_10_gram407_run0 :=
  box36647_10_gram407_run0_eq

private def box36647_10_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram407_run0 0 0 5 6 (173895602054986) false).map Grid.toRows)
private def box36647_10_gram407_left : Option (Grid 11) := box36647_10_gram407_leftRows.map Grid.ofRows
private theorem box36647_10_gram407_left_eq : splitChild? row36647Orientation.signs box36647_10_gram407_run0 0 0 5 6 (173895602054986) false = box36647_10_gram407_left := by decide +kernel

private def box36647_10_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram407_run0 0 0 5 6 (173895602054986) true).map Grid.toRows)
private def box36647_10_gram407_right : Option (Grid 11) := box36647_10_gram407_rightRows.map Grid.ofRows
private theorem box36647_10_gram407_right_eq : splitChild? row36647Orientation.signs box36647_10_gram407_run0 0 0 5 6 (173895602054986) true = box36647_10_gram407_right := by decide +kernel

private def box36647_10_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram407_left.bind (run row36647Orientation.signs 3 0x21a5a2654265))).map Grid.toRows)
private def box36647_10_gram408_run0 : Option (Grid 11) := box36647_10_gram408_run0Rows.map Grid.ofRows
private theorem box36647_10_gram408_run0_eq : (box36647_10_gram407_left.bind (run row36647Orientation.signs 3 0x21a5a2654265)) = box36647_10_gram408_run0 := by decide +kernel

private theorem box36647_10_gram408_run : box36647_10_gram407_left.bind (run row36647Orientation.signs 3 0x21a5a2654265) = box36647_10_gram408_run0 :=
  box36647_10_gram408_run0_eq

private def box36647_10_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram408_run0 0 0 4 5 (23591716447107) false).map Grid.toRows)
private def box36647_10_gram408_left : Option (Grid 11) := box36647_10_gram408_leftRows.map Grid.ofRows
private theorem box36647_10_gram408_left_eq : splitChild? row36647Orientation.signs box36647_10_gram408_run0 0 0 4 5 (23591716447107) false = box36647_10_gram408_left := by decide +kernel

private def box36647_10_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram408_run0 0 0 4 5 (23591716447107) true).map Grid.toRows)
private def box36647_10_gram408_right : Option (Grid 11) := box36647_10_gram408_rightRows.map Grid.ofRows
private theorem box36647_10_gram408_right_eq : splitChild? row36647Orientation.signs box36647_10_gram408_run0 0 0 4 5 (23591716447107) true = box36647_10_gram408_right := by decide +kernel

private def box36647_10_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram408_left.bind (run row36647Orientation.signs 8 0x654242104051215050424265506260524251))).map Grid.toRows)
private def box36647_10_gram409_run0 : Option (Grid 11) := box36647_10_gram409_run0Rows.map Grid.ofRows
private theorem box36647_10_gram409_run0_eq : (box36647_10_gram408_left.bind (run row36647Orientation.signs 8 0x654242104051215050424265506260524251)) = box36647_10_gram409_run0 := by decide +kernel

private def box36647_10_gram409_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram409_run0.bind (run row36647Orientation.signs 1 0x6542))).map Grid.toRows)
private def box36647_10_gram409_run8 : Option (Grid 11) := box36647_10_gram409_run8Rows.map Grid.ofRows
private theorem box36647_10_gram409_run8_eq : (box36647_10_gram409_run0.bind (run row36647Orientation.signs 1 0x6542)) = box36647_10_gram409_run8 := by decide +kernel

private theorem box36647_10_gram409_run : box36647_10_gram408_left.bind (run row36647Orientation.signs 9 0x654242104051215050424265506260524251) = box36647_10_gram409_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x654242104051215050424265506260524251 box36647_10_gram409_run0_eq (box36647_10_gram409_run8_eq)

def box36647_10_gram409 : Tree 11 := .close 9 0x654242104051215050424265506260524251
private theorem box36647_10_gram409_checked : box36647_10_gram409.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram408_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram409_run (by decide +kernel)

private def box36647_10_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram408_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_10_gram410_run0 : Option (Grid 11) := box36647_10_gram410_run0Rows.map Grid.ofRows
private theorem box36647_10_gram410_run0_eq : (box36647_10_gram408_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_10_gram410_run0 := by decide +kernel

private theorem box36647_10_gram410_run : box36647_10_gram408_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_10_gram410_run0 :=
  box36647_10_gram410_run0_eq

def box36647_10_gram410 : Tree 11 := .close 2 0x65424251
private theorem box36647_10_gram410_checked : box36647_10_gram410.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram408_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram410_run (by decide +kernel)

def box36647_10_gram408 : Tree 11 := .split 3 0x21a5a2654265 4 5 (23591716447107) box36647_10_gram409 box36647_10_gram410
private theorem box36647_10_gram408_checked : box36647_10_gram408.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram407_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram408_run box36647_10_gram408_left_eq box36647_10_gram408_right_eq box36647_10_gram409_checked box36647_10_gram410_checked

private def box36647_10_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram407_right.bind (run row36647Orientation.signs 6 0x427621a57495a26595647652))).map Grid.toRows)
private def box36647_10_gram411_run0 : Option (Grid 11) := box36647_10_gram411_run0Rows.map Grid.ofRows
private theorem box36647_10_gram411_run0_eq : (box36647_10_gram407_right.bind (run row36647Orientation.signs 6 0x427621a57495a26595647652)) = box36647_10_gram411_run0 := by decide +kernel

private theorem box36647_10_gram411_run : box36647_10_gram407_right.bind (run row36647Orientation.signs 6 0x427621a57495a26595647652) = box36647_10_gram411_run0 :=
  box36647_10_gram411_run0_eq

private def box36647_10_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram411_run0 0 0 4 5 (23591716447107) false).map Grid.toRows)
private def box36647_10_gram411_left : Option (Grid 11) := box36647_10_gram411_leftRows.map Grid.ofRows
private theorem box36647_10_gram411_left_eq : splitChild? row36647Orientation.signs box36647_10_gram411_run0 0 0 4 5 (23591716447107) false = box36647_10_gram411_left := by decide +kernel

private def box36647_10_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram411_run0 0 0 4 5 (23591716447107) true).map Grid.toRows)
private def box36647_10_gram411_right : Option (Grid 11) := box36647_10_gram411_rightRows.map Grid.ofRows
private theorem box36647_10_gram411_right_eq : splitChild? row36647Orientation.signs box36647_10_gram411_run0 0 0 4 5 (23591716447107) true = box36647_10_gram411_right := by decide +kernel

private def box36647_10_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram411_left.bind (run row36647Orientation.signs 4 0x4051215442654251))).map Grid.toRows)
private def box36647_10_gram412_run0 : Option (Grid 11) := box36647_10_gram412_run0Rows.map Grid.ofRows
private theorem box36647_10_gram412_run0_eq : (box36647_10_gram411_left.bind (run row36647Orientation.signs 4 0x4051215442654251)) = box36647_10_gram412_run0 := by decide +kernel

private theorem box36647_10_gram412_run : box36647_10_gram411_left.bind (run row36647Orientation.signs 4 0x4051215442654251) = box36647_10_gram412_run0 :=
  box36647_10_gram412_run0_eq

private def box36647_10_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram412_run0 0 0 4 6 (-111268983051704) false).map Grid.toRows)
private def box36647_10_gram412_left : Option (Grid 11) := box36647_10_gram412_leftRows.map Grid.ofRows
private theorem box36647_10_gram412_left_eq : splitChild? row36647Orientation.signs box36647_10_gram412_run0 0 0 4 6 (-111268983051704) false = box36647_10_gram412_left := by decide +kernel

private def box36647_10_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram412_run0 0 0 4 6 (-111268983051704) true).map Grid.toRows)
private def box36647_10_gram412_right : Option (Grid 11) := box36647_10_gram412_rightRows.map Grid.ofRows
private theorem box36647_10_gram412_right_eq : splitChild? row36647Orientation.signs box36647_10_gram412_run0 0 0 4 6 (-111268983051704) true = box36647_10_gram412_right := by decide +kernel

private def box36647_10_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram412_left.bind (run row36647Orientation.signs 3 0x619491549564))).map Grid.toRows)
private def box36647_10_gram413_run0 : Option (Grid 11) := box36647_10_gram413_run0Rows.map Grid.ofRows
private theorem box36647_10_gram413_run0_eq : (box36647_10_gram412_left.bind (run row36647Orientation.signs 3 0x619491549564)) = box36647_10_gram413_run0 := by decide +kernel

private theorem box36647_10_gram413_run : box36647_10_gram412_left.bind (run row36647Orientation.signs 3 0x619491549564) = box36647_10_gram413_run0 :=
  box36647_10_gram413_run0_eq

private def box36647_10_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram413_run0 0 0 5 6 (186420925855643) false).map Grid.toRows)
private def box36647_10_gram413_left : Option (Grid 11) := box36647_10_gram413_leftRows.map Grid.ofRows
private theorem box36647_10_gram413_left_eq : splitChild? row36647Orientation.signs box36647_10_gram413_run0 0 0 5 6 (186420925855643) false = box36647_10_gram413_left := by decide +kernel

private def box36647_10_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram413_run0 0 0 5 6 (186420925855643) true).map Grid.toRows)
private def box36647_10_gram413_right : Option (Grid 11) := box36647_10_gram413_rightRows.map Grid.ofRows
private theorem box36647_10_gram413_right_eq : splitChild? row36647Orientation.signs box36647_10_gram413_run0 0 0 5 6 (186420925855643) true = box36647_10_gram413_right := by decide +kernel

private def box36647_10_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram413_left.bind (run row36647Orientation.signs 8 0x6052506160414021409561525042905140519041502142652165619491646152))).map Grid.toRows)
private def box36647_10_gram414_run0 : Option (Grid 11) := box36647_10_gram414_run0Rows.map Grid.ofRows
private theorem box36647_10_gram414_run0_eq : (box36647_10_gram413_left.bind (run row36647Orientation.signs 8 0x6052506160414021409561525042905140519041502142652165619491646152)) = box36647_10_gram414_run0 := by decide +kernel

private def box36647_10_gram414_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram414_run0.bind (run row36647Orientation.signs 8 0x60525061604140214095615250429051))).map Grid.toRows)
private def box36647_10_gram414_run8 : Option (Grid 11) := box36647_10_gram414_run8Rows.map Grid.ofRows
private theorem box36647_10_gram414_run8_eq : (box36647_10_gram414_run0.bind (run row36647Orientation.signs 8 0x60525061604140214095615250429051)) = box36647_10_gram414_run8 := by decide +kernel

private theorem box36647_10_gram414_run : box36647_10_gram413_left.bind (run row36647Orientation.signs 16 0x6052506160414021409561525042905140519041502142652165619491646152) = box36647_10_gram414_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x6052506160414021409561525042905140519041502142652165619491646152 box36647_10_gram414_run0_eq (box36647_10_gram414_run8_eq)

def box36647_10_gram414 : Tree 11 := .close 16 0x6052506160414021409561525042905140519041502142652165619491646152
private theorem box36647_10_gram414_checked : box36647_10_gram414.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram413_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram414_run (by decide +kernel)

private def box36647_10_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram413_right.bind (run row36647Orientation.signs 8 0x54624210405150424051426550626052))).map Grid.toRows)
private def box36647_10_gram415_run0 : Option (Grid 11) := box36647_10_gram415_run0Rows.map Grid.ofRows
private theorem box36647_10_gram415_run0_eq : (box36647_10_gram413_right.bind (run row36647Orientation.signs 8 0x54624210405150424051426550626052)) = box36647_10_gram415_run0 := by decide +kernel

private theorem box36647_10_gram415_run : box36647_10_gram413_right.bind (run row36647Orientation.signs 8 0x54624210405150424051426550626052) = box36647_10_gram415_run0 :=
  box36647_10_gram415_run0_eq

def box36647_10_gram415 : Tree 11 := .close 8 0x54624210405150424051426550626052
private theorem box36647_10_gram415_checked : box36647_10_gram415.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram413_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram415_run (by decide +kernel)

def box36647_10_gram413 : Tree 11 := .split 3 0x619491549564 5 6 (186420925855643) box36647_10_gram414 box36647_10_gram415
private theorem box36647_10_gram413_checked : box36647_10_gram413.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram412_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram413_run box36647_10_gram413_left_eq box36647_10_gram413_right_eq box36647_10_gram414_checked box36647_10_gram415_checked

private def box36647_10_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram412_right.bind (run row36647Orientation.signs 4 0x4251426554626542))).map Grid.toRows)
private def box36647_10_gram416_run0 : Option (Grid 11) := box36647_10_gram416_run0Rows.map Grid.ofRows
private theorem box36647_10_gram416_run0_eq : (box36647_10_gram412_right.bind (run row36647Orientation.signs 4 0x4251426554626542)) = box36647_10_gram416_run0 := by decide +kernel

private theorem box36647_10_gram416_run : box36647_10_gram412_right.bind (run row36647Orientation.signs 4 0x4251426554626542) = box36647_10_gram416_run0 :=
  box36647_10_gram416_run0_eq

def box36647_10_gram416 : Tree 11 := .close 4 0x4251426554626542
private theorem box36647_10_gram416_checked : box36647_10_gram416.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram412_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram416_run (by decide +kernel)

def box36647_10_gram412 : Tree 11 := .split 4 0x4051215442654251 4 6 (-111268983051704) box36647_10_gram413 box36647_10_gram416
private theorem box36647_10_gram412_checked : box36647_10_gram412.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram411_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram412_run box36647_10_gram412_left_eq box36647_10_gram412_right_eq box36647_10_gram413_checked box36647_10_gram416_checked

private def box36647_10_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram411_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_10_gram417_run0 : Option (Grid 11) := box36647_10_gram417_run0Rows.map Grid.ofRows
private theorem box36647_10_gram417_run0_eq : (box36647_10_gram411_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_10_gram417_run0 := by decide +kernel

private theorem box36647_10_gram417_run : box36647_10_gram411_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_10_gram417_run0 :=
  box36647_10_gram417_run0_eq

def box36647_10_gram417 : Tree 11 := .close 2 0x65424251
private theorem box36647_10_gram417_checked : box36647_10_gram417.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram411_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram417_run (by decide +kernel)

def box36647_10_gram411 : Tree 11 := .split 6 0x427621a57495a26595647652 4 5 (23591716447107) box36647_10_gram412 box36647_10_gram417
private theorem box36647_10_gram411_checked : box36647_10_gram411.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram407_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram411_run box36647_10_gram411_left_eq box36647_10_gram411_right_eq box36647_10_gram412_checked box36647_10_gram417_checked

def box36647_10_gram407 : Tree 11 := .split 1 0x4296 5 6 (173895602054986) box36647_10_gram408 box36647_10_gram411
private theorem box36647_10_gram407_checked : box36647_10_gram407.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram391_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram407_run box36647_10_gram407_left_eq box36647_10_gram407_right_eq box36647_10_gram408_checked box36647_10_gram411_checked

def box36647_10_gram391 : Tree 11 := .split 0 0x0 4 6 (-123794306852361) box36647_10_gram392 box36647_10_gram407
private theorem box36647_10_gram391_checked : box36647_10_gram391.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram375_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram391_run box36647_10_gram391_left_eq box36647_10_gram391_right_eq box36647_10_gram392_checked box36647_10_gram407_checked

def box36647_10_gram375 : Tree 11 := .split 0 0x0 5 6 (148844954453673) box36647_10_gram376 box36647_10_gram391
theorem box36647_10_gram375_checked : box36647_10_gram375.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram199_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram375_run box36647_10_gram375_left_eq box36647_10_gram375_right_eq box36647_10_gram376_checked box36647_10_gram391_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
