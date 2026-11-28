module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.Bounds

/-! # Gram checks for row 36647 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_8_gram425_run : box36647_8_gram1_right.bind (run row36647Orientation.signs 0 0x0) = box36647_8_gram1_right :=
  run_from_zero row36647Orientation.signs 0 box36647_8_gram1_right

private def box36647_8_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram1_right 0 0 5 6 (97103733158908) false).map Grid.toRows)
private def box36647_8_gram425_left : Option (Grid 11) := box36647_8_gram425_leftRows.map Grid.ofRows
private theorem box36647_8_gram425_left_eq : splitChild? row36647Orientation.signs box36647_8_gram1_right 0 0 5 6 (97103733158908) false = box36647_8_gram425_left := by decide +kernel

private def box36647_8_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram1_right 0 0 5 6 (97103733158908) true).map Grid.toRows)
private def box36647_8_gram425_right : Option (Grid 11) := box36647_8_gram425_rightRows.map Grid.ofRows
private theorem box36647_8_gram425_right_eq : splitChild? row36647Orientation.signs box36647_8_gram1_right 0 0 5 6 (97103733158908) true = box36647_8_gram425_right := by decide +kernel

private def box36647_8_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram425_left.bind (run row36647Orientation.signs 2 0x61a5a265))).map Grid.toRows)
private def box36647_8_gram426_run0 : Option (Grid 11) := box36647_8_gram426_run0Rows.map Grid.ofRows
private theorem box36647_8_gram426_run0_eq : (box36647_8_gram425_left.bind (run row36647Orientation.signs 2 0x61a5a265)) = box36647_8_gram426_run0 := by decide +kernel

private theorem box36647_8_gram426_run : box36647_8_gram425_left.bind (run row36647Orientation.signs 2 0x61a5a265) = box36647_8_gram426_run0 :=
  box36647_8_gram426_run0_eq

private def box36647_8_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram426_run0 0 0 4 5 (46612339976207) false).map Grid.toRows)
private def box36647_8_gram426_left : Option (Grid 11) := box36647_8_gram426_leftRows.map Grid.ofRows
private theorem box36647_8_gram426_left_eq : splitChild? row36647Orientation.signs box36647_8_gram426_run0 0 0 4 5 (46612339976207) false = box36647_8_gram426_left := by decide +kernel

private def box36647_8_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram426_run0 0 0 4 5 (46612339976207) true).map Grid.toRows)
private def box36647_8_gram426_right : Option (Grid 11) := box36647_8_gram426_rightRows.map Grid.ofRows
private theorem box36647_8_gram426_right_eq : splitChild? row36647Orientation.signs box36647_8_gram426_run0 0 0 4 5 (46612339976207) true = box36647_8_gram426_right := by decide +kernel

private def box36647_8_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram426_left.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_8_gram427_run0 : Option (Grid 11) := box36647_8_gram427_run0Rows.map Grid.ofRows
private theorem box36647_8_gram427_run0_eq : (box36647_8_gram426_left.bind (run row36647Orientation.signs 1 0x4251)) = box36647_8_gram427_run0 := by decide +kernel

private theorem box36647_8_gram427_run : box36647_8_gram426_left.bind (run row36647Orientation.signs 1 0x4251) = box36647_8_gram427_run0 :=
  box36647_8_gram427_run0_eq

private def box36647_8_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram427_run0 0 0 4 6 (-46612339976207) false).map Grid.toRows)
private def box36647_8_gram427_left : Option (Grid 11) := box36647_8_gram427_leftRows.map Grid.ofRows
private theorem box36647_8_gram427_left_eq : splitChild? row36647Orientation.signs box36647_8_gram427_run0 0 0 4 6 (-46612339976207) false = box36647_8_gram427_left := by decide +kernel

private def box36647_8_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram427_run0 0 0 4 6 (-46612339976207) true).map Grid.toRows)
private def box36647_8_gram427_right : Option (Grid 11) := box36647_8_gram427_rightRows.map Grid.ofRows
private theorem box36647_8_gram427_right_eq : splitChild? row36647Orientation.signs box36647_8_gram427_run0 0 0 4 6 (-46612339976207) true = box36647_8_gram427_right := by decide +kernel

private def box36647_8_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram427_left.bind (run row36647Orientation.signs 5 0x42a621a6619491549564))).map Grid.toRows)
private def box36647_8_gram428_run0 : Option (Grid 11) := box36647_8_gram428_run0Rows.map Grid.ofRows
private theorem box36647_8_gram428_run0_eq : (box36647_8_gram427_left.bind (run row36647Orientation.signs 5 0x42a621a6619491549564)) = box36647_8_gram428_run0 := by decide +kernel

private theorem box36647_8_gram428_run : box36647_8_gram427_left.bind (run row36647Orientation.signs 5 0x42a621a6619491549564) = box36647_8_gram428_run0 :=
  box36647_8_gram428_run0_eq

private def box36647_8_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram428_run0 0 0 5 6 (46612339976207) false).map Grid.toRows)
private def box36647_8_gram428_left : Option (Grid 11) := box36647_8_gram428_leftRows.map Grid.ofRows
private theorem box36647_8_gram428_left_eq : splitChild? row36647Orientation.signs box36647_8_gram428_run0 0 0 5 6 (46612339976207) false = box36647_8_gram428_left := by decide +kernel

private def box36647_8_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram428_run0 0 0 5 6 (46612339976207) true).map Grid.toRows)
private def box36647_8_gram428_right : Option (Grid 11) := box36647_8_gram428_rightRows.map Grid.ofRows
private theorem box36647_8_gram428_right_eq : splitChild? row36647Orientation.signs box36647_8_gram428_run0 0 0 5 6 (46612339976207) true = box36647_8_gram428_right := by decide +kernel

private def box36647_8_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram428_left.bind (run row36647Orientation.signs 8 0x70547083807387927492709280625062984286a160a19041421072969286918682a5986485648164765460547492506286a150614021421092a6a16521654065a9648164605465a2a962a0625062605254615061604192a686a5a965a465a265426540656194a964956485649154605465a2a4615461502186a5a465a265216561948564915465a2546161a5a2659564))).map Grid.toRows)
private def box36647_8_gram429_run0 : Option (Grid 11) := box36647_8_gram429_run0Rows.map Grid.ofRows
private theorem box36647_8_gram429_run0_eq : (box36647_8_gram428_left.bind (run row36647Orientation.signs 8 0x70547083807387927492709280625062984286a160a19041421072969286918682a5986485648164765460547492506286a150614021421092a6a16521654065a9648164605465a2a962a0625062605254615061604192a686a5a965a465a265426540656194a964956485649154605465a2a4615461502186a5a465a265216561948564915465a2546161a5a2659564)) = box36647_8_gram429_run0 := by decide +kernel

private def box36647_8_gram429_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram429_run0.bind (run row36647Orientation.signs 8 0x70547083807387927492709280625062984286a160a19041421072969286918682a5986485648164765460547492506286a150614021421092a6a16521654065a9648164605465a2a962a0625062605254615061604192a686a5a965a465a265426540656194a964956485649154605465a2a4615461502186a5a465a2652165))).map Grid.toRows)
private def box36647_8_gram429_run8 : Option (Grid 11) := box36647_8_gram429_run8Rows.map Grid.ofRows
private theorem box36647_8_gram429_run8_eq : (box36647_8_gram429_run0.bind (run row36647Orientation.signs 8 0x70547083807387927492709280625062984286a160a19041421072969286918682a5986485648164765460547492506286a150614021421092a6a16521654065a9648164605465a2a962a0625062605254615061604192a686a5a965a465a265426540656194a964956485649154605465a2a4615461502186a5a465a2652165)) = box36647_8_gram429_run8 := by decide +kernel

private def box36647_8_gram429_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram429_run8.bind (run row36647Orientation.signs 8 0x70547083807387927492709280625062984286a160a19041421072969286918682a5986485648164765460547492506286a150614021421092a6a16521654065a9648164605465a2a962a0625062605254615061604192a686a5a965a465a265426540656194a9649564856491546054))).map Grid.toRows)
private def box36647_8_gram429_run16 : Option (Grid 11) := box36647_8_gram429_run16Rows.map Grid.ofRows
private theorem box36647_8_gram429_run16_eq : (box36647_8_gram429_run8.bind (run row36647Orientation.signs 8 0x70547083807387927492709280625062984286a160a19041421072969286918682a5986485648164765460547492506286a150614021421092a6a16521654065a9648164605465a2a962a0625062605254615061604192a686a5a965a465a265426540656194a9649564856491546054)) = box36647_8_gram429_run16 := by decide +kernel

private def box36647_8_gram429_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram429_run16.bind (run row36647Orientation.signs 8 0x70547083807387927492709280625062984286a160a19041421072969286918682a5986485648164765460547492506286a150614021421092a6a16521654065a9648164605465a2a962a0625062605254615061604192a686a5a965a465a265))).map Grid.toRows)
private def box36647_8_gram429_run24 : Option (Grid 11) := box36647_8_gram429_run24Rows.map Grid.ofRows
private theorem box36647_8_gram429_run24_eq : (box36647_8_gram429_run16.bind (run row36647Orientation.signs 8 0x70547083807387927492709280625062984286a160a19041421072969286918682a5986485648164765460547492506286a150614021421092a6a16521654065a9648164605465a2a962a0625062605254615061604192a686a5a965a465a265)) = box36647_8_gram429_run24 := by decide +kernel

private def box36647_8_gram429_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram429_run24.bind (run row36647Orientation.signs 8 0x70547083807387927492709280625062984286a160a19041421072969286918682a5986485648164765460547492506286a150614021421092a6a16521654065a9648164605465a2a962a06250626052))).map Grid.toRows)
private def box36647_8_gram429_run32 : Option (Grid 11) := box36647_8_gram429_run32Rows.map Grid.ofRows
private theorem box36647_8_gram429_run32_eq : (box36647_8_gram429_run24.bind (run row36647Orientation.signs 8 0x70547083807387927492709280625062984286a160a19041421072969286918682a5986485648164765460547492506286a150614021421092a6a16521654065a9648164605465a2a962a06250626052)) = box36647_8_gram429_run32 := by decide +kernel

private def box36647_8_gram429_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram429_run32.bind (run row36647Orientation.signs 8 0x70547083807387927492709280625062984286a160a19041421072969286918682a5986485648164765460547492506286a150614021421092a6a16521654065))).map Grid.toRows)
private def box36647_8_gram429_run40 : Option (Grid 11) := box36647_8_gram429_run40Rows.map Grid.ofRows
private theorem box36647_8_gram429_run40_eq : (box36647_8_gram429_run32.bind (run row36647Orientation.signs 8 0x70547083807387927492709280625062984286a160a19041421072969286918682a5986485648164765460547492506286a150614021421092a6a16521654065)) = box36647_8_gram429_run40 := by decide +kernel

private def box36647_8_gram429_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram429_run40.bind (run row36647Orientation.signs 8 0x70547083807387927492709280625062984286a160a19041421072969286918682a59864856481647654605474925062))).map Grid.toRows)
private def box36647_8_gram429_run48 : Option (Grid 11) := box36647_8_gram429_run48Rows.map Grid.ofRows
private theorem box36647_8_gram429_run48_eq : (box36647_8_gram429_run40.bind (run row36647Orientation.signs 8 0x70547083807387927492709280625062984286a160a19041421072969286918682a59864856481647654605474925062)) = box36647_8_gram429_run48 := by decide +kernel

private def box36647_8_gram429_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram429_run48.bind (run row36647Orientation.signs 8 0x70547083807387927492709280625062984286a160a190414210729692869186))).map Grid.toRows)
private def box36647_8_gram429_run56 : Option (Grid 11) := box36647_8_gram429_run56Rows.map Grid.ofRows
private theorem box36647_8_gram429_run56_eq : (box36647_8_gram429_run48.bind (run row36647Orientation.signs 8 0x70547083807387927492709280625062984286a160a190414210729692869186)) = box36647_8_gram429_run56 := by decide +kernel

private def box36647_8_gram429_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram429_run56.bind (run row36647Orientation.signs 8 0x70547083807387927492709280625062))).map Grid.toRows)
private def box36647_8_gram429_run64 : Option (Grid 11) := box36647_8_gram429_run64Rows.map Grid.ofRows
private theorem box36647_8_gram429_run64_eq : (box36647_8_gram429_run56.bind (run row36647Orientation.signs 8 0x70547083807387927492709280625062)) = box36647_8_gram429_run64 := by decide +kernel

private theorem box36647_8_gram429_run : box36647_8_gram428_left.bind (run row36647Orientation.signs 72 0x70547083807387927492709280625062984286a160a19041421072969286918682a5986485648164765460547492506286a150614021421092a6a16521654065a9648164605465a2a962a0625062605254615061604192a686a5a965a465a265426540656194a964956485649154605465a2a4615461502186a5a465a265216561948564915465a2546161a5a2659564) = box36647_8_gram429_run64 :=
  run_from_eq row36647Orientation.signs 8 64 0x70547083807387927492709280625062984286a160a19041421072969286918682a5986485648164765460547492506286a150614021421092a6a16521654065a9648164605465a2a962a0625062605254615061604192a686a5a965a465a265426540656194a964956485649154605465a2a4615461502186a5a465a265216561948564915465a2546161a5a2659564 box36647_8_gram429_run0_eq (run_from_eq row36647Orientation.signs 8 56 0x70547083807387927492709280625062984286a160a19041421072969286918682a5986485648164765460547492506286a150614021421092a6a16521654065a9648164605465a2a962a0625062605254615061604192a686a5a965a465a265426540656194a964956485649154605465a2a4615461502186a5a465a2652165 box36647_8_gram429_run8_eq (run_from_eq row36647Orientation.signs 8 48 0x70547083807387927492709280625062984286a160a19041421072969286918682a5986485648164765460547492506286a150614021421092a6a16521654065a9648164605465a2a962a0625062605254615061604192a686a5a965a465a265426540656194a9649564856491546054 box36647_8_gram429_run16_eq (run_from_eq row36647Orientation.signs 8 40 0x70547083807387927492709280625062984286a160a19041421072969286918682a5986485648164765460547492506286a150614021421092a6a16521654065a9648164605465a2a962a0625062605254615061604192a686a5a965a465a265 box36647_8_gram429_run24_eq (run_from_eq row36647Orientation.signs 8 32 0x70547083807387927492709280625062984286a160a19041421072969286918682a5986485648164765460547492506286a150614021421092a6a16521654065a9648164605465a2a962a06250626052 box36647_8_gram429_run32_eq (run_from_eq row36647Orientation.signs 8 24 0x70547083807387927492709280625062984286a160a19041421072969286918682a5986485648164765460547492506286a150614021421092a6a16521654065 box36647_8_gram429_run40_eq (run_from_eq row36647Orientation.signs 8 16 0x70547083807387927492709280625062984286a160a19041421072969286918682a59864856481647654605474925062 box36647_8_gram429_run48_eq (run_from_eq row36647Orientation.signs 8 8 0x70547083807387927492709280625062984286a160a190414210729692869186 box36647_8_gram429_run56_eq (box36647_8_gram429_run64_eq))))))))

def box36647_8_gram429 : Tree 11 := .close 72 0x70547083807387927492709280625062984286a160a19041421072969286918682a5986485648164765460547492506286a150614021421092a6a16521654065a9648164605465a2a962a0625062605254615061604192a686a5a965a465a265426540656194a964956485649154605465a2a4615461502186a5a465a265216561948564915465a2546161a5a2659564
private theorem box36647_8_gram429_checked : box36647_8_gram429.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram428_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram429_run (by decide +kernel)

private def box36647_8_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram428_right.bind (run row36647Orientation.signs 2 0xa2656152))).map Grid.toRows)
private def box36647_8_gram430_run0 : Option (Grid 11) := box36647_8_gram430_run0Rows.map Grid.ofRows
private theorem box36647_8_gram430_run0_eq : (box36647_8_gram428_right.bind (run row36647Orientation.signs 2 0xa2656152)) = box36647_8_gram430_run0 := by decide +kernel

private theorem box36647_8_gram430_run : box36647_8_gram428_right.bind (run row36647Orientation.signs 2 0xa2656152) = box36647_8_gram430_run0 :=
  box36647_8_gram430_run0_eq

private def box36647_8_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram430_run0 0 0 4 5 (21366643384856) false).map Grid.toRows)
private def box36647_8_gram430_left : Option (Grid 11) := box36647_8_gram430_leftRows.map Grid.ofRows
private theorem box36647_8_gram430_left_eq : splitChild? row36647Orientation.signs box36647_8_gram430_run0 0 0 4 5 (21366643384856) false = box36647_8_gram430_left := by decide +kernel

private def box36647_8_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram430_run0 0 0 4 5 (21366643384856) true).map Grid.toRows)
private def box36647_8_gram430_right : Option (Grid 11) := box36647_8_gram430_rightRows.map Grid.ofRows
private theorem box36647_8_gram430_right_eq : splitChild? row36647Orientation.signs box36647_8_gram430_run0 0 0 4 5 (21366643384856) true = box36647_8_gram430_right := by decide +kernel

private def box36647_8_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram430_left.bind (run row36647Orientation.signs 8 0x7054708380738792749270928062506286a190414210829692869186619498648264605464526052654286a150614051421082a5a2654265856481645062615260526542405142106054506286a150614051605450625061816460545062506186a5856481546054506286a5856460545062604186a5856460544051502121a686a561948564915495645041))).map Grid.toRows)
private def box36647_8_gram431_run0 : Option (Grid 11) := box36647_8_gram431_run0Rows.map Grid.ofRows
private theorem box36647_8_gram431_run0_eq : (box36647_8_gram430_left.bind (run row36647Orientation.signs 8 0x7054708380738792749270928062506286a190414210829692869186619498648264605464526052654286a150614051421082a5a2654265856481645062615260526542405142106054506286a150614051605450625061816460545062506186a5856481546054506286a5856460545062604186a5856460544051502121a686a561948564915495645041)) = box36647_8_gram431_run0 := by decide +kernel

private def box36647_8_gram431_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram431_run0.bind (run row36647Orientation.signs 8 0x7054708380738792749270928062506286a190414210829692869186619498648264605464526052654286a150614051421082a5a2654265856481645062615260526542405142106054506286a150614051605450625061816460545062506186a5856481546054506286a5856460545062604186a5856460544051))).map Grid.toRows)
private def box36647_8_gram431_run8 : Option (Grid 11) := box36647_8_gram431_run8Rows.map Grid.ofRows
private theorem box36647_8_gram431_run8_eq : (box36647_8_gram431_run0.bind (run row36647Orientation.signs 8 0x7054708380738792749270928062506286a190414210829692869186619498648264605464526052654286a150614051421082a5a2654265856481645062615260526542405142106054506286a150614051605450625061816460545062506186a5856481546054506286a5856460545062604186a5856460544051)) = box36647_8_gram431_run8 := by decide +kernel

private def box36647_8_gram431_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram431_run8.bind (run row36647Orientation.signs 8 0x7054708380738792749270928062506286a190414210829692869186619498648264605464526052654286a150614051421082a5a2654265856481645062615260526542405142106054506286a150614051605450625061816460545062506186a5856481546054506286a5))).map Grid.toRows)
private def box36647_8_gram431_run16 : Option (Grid 11) := box36647_8_gram431_run16Rows.map Grid.ofRows
private theorem box36647_8_gram431_run16_eq : (box36647_8_gram431_run8.bind (run row36647Orientation.signs 8 0x7054708380738792749270928062506286a190414210829692869186619498648264605464526052654286a150614051421082a5a2654265856481645062615260526542405142106054506286a150614051605450625061816460545062506186a5856481546054506286a5)) = box36647_8_gram431_run16 := by decide +kernel

private def box36647_8_gram431_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram431_run16.bind (run row36647Orientation.signs 8 0x7054708380738792749270928062506286a190414210829692869186619498648264605464526052654286a150614051421082a5a2654265856481645062615260526542405142106054506286a15061405160545062506181646054))).map Grid.toRows)
private def box36647_8_gram431_run24 : Option (Grid 11) := box36647_8_gram431_run24Rows.map Grid.ofRows
private theorem box36647_8_gram431_run24_eq : (box36647_8_gram431_run16.bind (run row36647Orientation.signs 8 0x7054708380738792749270928062506286a190414210829692869186619498648264605464526052654286a150614051421082a5a2654265856481645062615260526542405142106054506286a15061405160545062506181646054)) = box36647_8_gram431_run24 := by decide +kernel

private def box36647_8_gram431_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram431_run24.bind (run row36647Orientation.signs 8 0x7054708380738792749270928062506286a190414210829692869186619498648264605464526052654286a150614051421082a5a26542658564816450626152605265424051421060545062))).map Grid.toRows)
private def box36647_8_gram431_run32 : Option (Grid 11) := box36647_8_gram431_run32Rows.map Grid.ofRows
private theorem box36647_8_gram431_run32_eq : (box36647_8_gram431_run24.bind (run row36647Orientation.signs 8 0x7054708380738792749270928062506286a190414210829692869186619498648264605464526052654286a150614051421082a5a26542658564816450626152605265424051421060545062)) = box36647_8_gram431_run32 := by decide +kernel

private def box36647_8_gram431_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram431_run32.bind (run row36647Orientation.signs 8 0x7054708380738792749270928062506286a190414210829692869186619498648264605464526052654286a150614051421082a5a265426585648164))).map Grid.toRows)
private def box36647_8_gram431_run40 : Option (Grid 11) := box36647_8_gram431_run40Rows.map Grid.ofRows
private theorem box36647_8_gram431_run40_eq : (box36647_8_gram431_run32.bind (run row36647Orientation.signs 8 0x7054708380738792749270928062506286a190414210829692869186619498648264605464526052654286a150614051421082a5a265426585648164)) = box36647_8_gram431_run40 := by decide +kernel

private def box36647_8_gram431_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram431_run40.bind (run row36647Orientation.signs 8 0x7054708380738792749270928062506286a190414210829692869186619498648264605464526052654286a1))).map Grid.toRows)
private def box36647_8_gram431_run48 : Option (Grid 11) := box36647_8_gram431_run48Rows.map Grid.ofRows
private theorem box36647_8_gram431_run48_eq : (box36647_8_gram431_run40.bind (run row36647Orientation.signs 8 0x7054708380738792749270928062506286a190414210829692869186619498648264605464526052654286a1)) = box36647_8_gram431_run48 := by decide +kernel

private def box36647_8_gram431_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram431_run48.bind (run row36647Orientation.signs 8 0x7054708380738792749270928062506286a190414210829692869186))).map Grid.toRows)
private def box36647_8_gram431_run56 : Option (Grid 11) := box36647_8_gram431_run56Rows.map Grid.ofRows
private theorem box36647_8_gram431_run56_eq : (box36647_8_gram431_run48.bind (run row36647Orientation.signs 8 0x7054708380738792749270928062506286a190414210829692869186)) = box36647_8_gram431_run56 := by decide +kernel

private def box36647_8_gram431_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram431_run56.bind (run row36647Orientation.signs 6 0x705470838073879274927092))).map Grid.toRows)
private def box36647_8_gram431_run64 : Option (Grid 11) := box36647_8_gram431_run64Rows.map Grid.ofRows
private theorem box36647_8_gram431_run64_eq : (box36647_8_gram431_run56.bind (run row36647Orientation.signs 6 0x705470838073879274927092)) = box36647_8_gram431_run64 := by decide +kernel

private theorem box36647_8_gram431_run : box36647_8_gram430_left.bind (run row36647Orientation.signs 70 0x7054708380738792749270928062506286a190414210829692869186619498648264605464526052654286a150614051421082a5a2654265856481645062615260526542405142106054506286a150614051605450625061816460545062506186a5856481546054506286a5856460545062604186a5856460544051502121a686a561948564915495645041) = box36647_8_gram431_run64 :=
  run_from_eq row36647Orientation.signs 8 62 0x7054708380738792749270928062506286a190414210829692869186619498648264605464526052654286a150614051421082a5a2654265856481645062615260526542405142106054506286a150614051605450625061816460545062506186a5856481546054506286a5856460545062604186a5856460544051502121a686a561948564915495645041 box36647_8_gram431_run0_eq (run_from_eq row36647Orientation.signs 8 54 0x7054708380738792749270928062506286a190414210829692869186619498648264605464526052654286a150614051421082a5a2654265856481645062615260526542405142106054506286a150614051605450625061816460545062506186a5856481546054506286a5856460545062604186a5856460544051 box36647_8_gram431_run8_eq (run_from_eq row36647Orientation.signs 8 46 0x7054708380738792749270928062506286a190414210829692869186619498648264605464526052654286a150614051421082a5a2654265856481645062615260526542405142106054506286a150614051605450625061816460545062506186a5856481546054506286a5 box36647_8_gram431_run16_eq (run_from_eq row36647Orientation.signs 8 38 0x7054708380738792749270928062506286a190414210829692869186619498648264605464526052654286a150614051421082a5a2654265856481645062615260526542405142106054506286a15061405160545062506181646054 box36647_8_gram431_run24_eq (run_from_eq row36647Orientation.signs 8 30 0x7054708380738792749270928062506286a190414210829692869186619498648264605464526052654286a150614051421082a5a26542658564816450626152605265424051421060545062 box36647_8_gram431_run32_eq (run_from_eq row36647Orientation.signs 8 22 0x7054708380738792749270928062506286a190414210829692869186619498648264605464526052654286a150614051421082a5a265426585648164 box36647_8_gram431_run40_eq (run_from_eq row36647Orientation.signs 8 14 0x7054708380738792749270928062506286a190414210829692869186619498648264605464526052654286a1 box36647_8_gram431_run48_eq (run_from_eq row36647Orientation.signs 8 6 0x7054708380738792749270928062506286a190414210829692869186 box36647_8_gram431_run56_eq (box36647_8_gram431_run64_eq))))))))

def box36647_8_gram431 : Tree 11 := .close 70 0x7054708380738792749270928062506286a190414210829692869186619498648264605464526052654286a150614051421082a5a2654265856481645062615260526542405142106054506286a150614051605450625061816460545062506186a5856481546054506286a5856460545062604186a5856460544051502121a686a561948564915495645041
private theorem box36647_8_gram431_checked : box36647_8_gram431.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram430_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram431_run (by decide +kernel)

private def box36647_8_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram430_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_8_gram432_run0 : Option (Grid 11) := box36647_8_gram432_run0Rows.map Grid.ofRows
private theorem box36647_8_gram432_run0_eq : (box36647_8_gram430_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_8_gram432_run0 := by decide +kernel

private theorem box36647_8_gram432_run : box36647_8_gram430_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_8_gram432_run0 :=
  box36647_8_gram432_run0_eq

def box36647_8_gram432 : Tree 11 := .close 2 0x65424251
private theorem box36647_8_gram432_checked : box36647_8_gram432.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram430_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram432_run (by decide +kernel)

def box36647_8_gram430 : Tree 11 := .split 2 0xa2656152 4 5 (21366643384856) box36647_8_gram431 box36647_8_gram432
private theorem box36647_8_gram430_checked : box36647_8_gram430.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram428_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram430_run box36647_8_gram430_left_eq box36647_8_gram430_right_eq box36647_8_gram431_checked box36647_8_gram432_checked

def box36647_8_gram428 : Tree 11 := .split 5 0x42a621a6619491549564 5 6 (46612339976207) box36647_8_gram429 box36647_8_gram430
private theorem box36647_8_gram428_checked : box36647_8_gram428.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram427_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram428_run box36647_8_gram428_left_eq box36647_8_gram428_right_eq box36647_8_gram429_checked box36647_8_gram430_checked

private def box36647_8_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram427_right.bind (run row36647Orientation.signs 8 0x42104065504250214296219492a691a6429661a5a964a962a45292a64296a2656184a964a452654292a64296a2658194a96491549562a462654292a64296a964a462a45292a64296a9649864))).map Grid.toRows)
private def box36647_8_gram433_run0 : Option (Grid 11) := box36647_8_gram433_run0Rows.map Grid.ofRows
private theorem box36647_8_gram433_run0_eq : (box36647_8_gram427_right.bind (run row36647Orientation.signs 8 0x42104065504250214296219492a691a6429661a5a964a962a45292a64296a2656184a964a452654292a64296a2658194a96491549562a462654292a64296a964a462a45292a64296a9649864)) = box36647_8_gram433_run0 := by decide +kernel

private def box36647_8_gram433_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram433_run0.bind (run row36647Orientation.signs 8 0x42104065504250214296219492a691a6429661a5a964a962a45292a64296a2656184a964a452654292a64296a2658194a96491549562a462654292a6))).map Grid.toRows)
private def box36647_8_gram433_run8 : Option (Grid 11) := box36647_8_gram433_run8Rows.map Grid.ofRows
private theorem box36647_8_gram433_run8_eq : (box36647_8_gram433_run0.bind (run row36647Orientation.signs 8 0x42104065504250214296219492a691a6429661a5a964a962a45292a64296a2656184a964a452654292a64296a2658194a96491549562a462654292a6)) = box36647_8_gram433_run8 := by decide +kernel

private def box36647_8_gram433_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram433_run8.bind (run row36647Orientation.signs 8 0x42104065504250214296219492a691a6429661a5a964a962a45292a64296a2656184a964a452654292a64296))).map Grid.toRows)
private def box36647_8_gram433_run16 : Option (Grid 11) := box36647_8_gram433_run16Rows.map Grid.ofRows
private theorem box36647_8_gram433_run16_eq : (box36647_8_gram433_run8.bind (run row36647Orientation.signs 8 0x42104065504250214296219492a691a6429661a5a964a962a45292a64296a2656184a964a452654292a64296)) = box36647_8_gram433_run16 := by decide +kernel

private def box36647_8_gram433_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram433_run16.bind (run row36647Orientation.signs 8 0x42104065504250214296219492a691a6429661a5a964a962a45292a6))).map Grid.toRows)
private def box36647_8_gram433_run24 : Option (Grid 11) := box36647_8_gram433_run24Rows.map Grid.ofRows
private theorem box36647_8_gram433_run24_eq : (box36647_8_gram433_run16.bind (run row36647Orientation.signs 8 0x42104065504250214296219492a691a6429661a5a964a962a45292a6)) = box36647_8_gram433_run24 := by decide +kernel

private def box36647_8_gram433_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram433_run24.bind (run row36647Orientation.signs 6 0x421040655042502142962194))).map Grid.toRows)
private def box36647_8_gram433_run32 : Option (Grid 11) := box36647_8_gram433_run32Rows.map Grid.ofRows
private theorem box36647_8_gram433_run32_eq : (box36647_8_gram433_run24.bind (run row36647Orientation.signs 6 0x421040655042502142962194)) = box36647_8_gram433_run32 := by decide +kernel

private theorem box36647_8_gram433_run : box36647_8_gram427_right.bind (run row36647Orientation.signs 38 0x42104065504250214296219492a691a6429661a5a964a962a45292a64296a2656184a964a452654292a64296a2658194a96491549562a462654292a64296a964a462a45292a64296a9649864) = box36647_8_gram433_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x42104065504250214296219492a691a6429661a5a964a962a45292a64296a2656184a964a452654292a64296a2658194a96491549562a462654292a64296a964a462a45292a64296a9649864 box36647_8_gram433_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x42104065504250214296219492a691a6429661a5a964a962a45292a64296a2656184a964a452654292a64296a2658194a96491549562a462654292a6 box36647_8_gram433_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x42104065504250214296219492a691a6429661a5a964a962a45292a64296a2656184a964a452654292a64296 box36647_8_gram433_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x42104065504250214296219492a691a6429661a5a964a962a45292a6 box36647_8_gram433_run24_eq (box36647_8_gram433_run32_eq))))

def box36647_8_gram433 : Tree 11 := .close 38 0x42104065504250214296219492a691a6429661a5a964a962a45292a64296a2656184a964a452654292a64296a2658194a96491549562a462654292a64296a964a462a45292a64296a9649864
private theorem box36647_8_gram433_checked : box36647_8_gram433.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram427_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram433_run (by decide +kernel)

def box36647_8_gram427 : Tree 11 := .split 1 0x4251 4 6 (-46612339976207) box36647_8_gram428 box36647_8_gram433
private theorem box36647_8_gram427_checked : box36647_8_gram427.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram426_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram427_run box36647_8_gram427_left_eq box36647_8_gram427_right_eq box36647_8_gram428_checked box36647_8_gram433_checked

private theorem box36647_8_gram434_run : box36647_8_gram426_right.bind (run row36647Orientation.signs 0 0x0) = box36647_8_gram426_right :=
  run_from_zero row36647Orientation.signs 0 box36647_8_gram426_right

private def box36647_8_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram426_right 0 0 4 6 (-46612339976207) false).map Grid.toRows)
private def box36647_8_gram434_left : Option (Grid 11) := box36647_8_gram434_leftRows.map Grid.ofRows
private theorem box36647_8_gram434_left_eq : splitChild? row36647Orientation.signs box36647_8_gram426_right 0 0 4 6 (-46612339976207) false = box36647_8_gram434_left := by decide +kernel

private def box36647_8_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram426_right 0 0 4 6 (-46612339976207) true).map Grid.toRows)
private def box36647_8_gram434_right : Option (Grid 11) := box36647_8_gram434_rightRows.map Grid.ofRows
private theorem box36647_8_gram434_right_eq : splitChild? row36647Orientation.signs box36647_8_gram426_right 0 0 4 6 (-46612339976207) true = box36647_8_gram434_right := by decide +kernel

private theorem box36647_8_gram435_run : box36647_8_gram434_left.bind (run row36647Orientation.signs 0 0x0) = box36647_8_gram434_left :=
  run_from_zero row36647Orientation.signs 0 box36647_8_gram434_left

private def box36647_8_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram434_left 0 0 5 6 (46612339976207) false).map Grid.toRows)
private def box36647_8_gram435_left : Option (Grid 11) := box36647_8_gram435_leftRows.map Grid.ofRows
private theorem box36647_8_gram435_left_eq : splitChild? row36647Orientation.signs box36647_8_gram434_left 0 0 5 6 (46612339976207) false = box36647_8_gram435_left := by decide +kernel

private def box36647_8_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram434_left 0 0 5 6 (46612339976207) true).map Grid.toRows)
private def box36647_8_gram435_right : Option (Grid 11) := box36647_8_gram435_rightRows.map Grid.ofRows
private theorem box36647_8_gram435_right_eq : splitChild? row36647Orientation.signs box36647_8_gram434_left 0 0 5 6 (46612339976207) true = box36647_8_gram435_right := by decide +kernel

private def box36647_8_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram435_left.bind (run row36647Orientation.signs 5 0x65416194915461a59564))).map Grid.toRows)
private def box36647_8_gram436_run0 : Option (Grid 11) := box36647_8_gram436_run0Rows.map Grid.ofRows
private theorem box36647_8_gram436_run0_eq : (box36647_8_gram435_left.bind (run row36647Orientation.signs 5 0x65416194915461a59564)) = box36647_8_gram436_run0 := by decide +kernel

private theorem box36647_8_gram436_run : box36647_8_gram435_left.bind (run row36647Orientation.signs 5 0x65416194915461a59564) = box36647_8_gram436_run0 :=
  box36647_8_gram436_run0_eq

def box36647_8_gram436 : Tree 11 := .close 5 0x65416194915461a59564
private theorem box36647_8_gram436_checked : box36647_8_gram436.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram435_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram436_run (by decide +kernel)

private def box36647_8_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram435_right.bind (run row36647Orientation.signs 1 0x42a6))).map Grid.toRows)
private def box36647_8_gram437_run0 : Option (Grid 11) := box36647_8_gram437_run0Rows.map Grid.ofRows
private theorem box36647_8_gram437_run0_eq : (box36647_8_gram435_right.bind (run row36647Orientation.signs 1 0x42a6)) = box36647_8_gram437_run0 := by decide +kernel

private theorem box36647_8_gram437_run : box36647_8_gram435_right.bind (run row36647Orientation.signs 1 0x42a6) = box36647_8_gram437_run0 :=
  box36647_8_gram437_run0_eq

private def box36647_8_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram437_run0 0 0 4 5 (71858036567557) false).map Grid.toRows)
private def box36647_8_gram437_left : Option (Grid 11) := box36647_8_gram437_leftRows.map Grid.ofRows
private theorem box36647_8_gram437_left_eq : splitChild? row36647Orientation.signs box36647_8_gram437_run0 0 0 4 5 (71858036567557) false = box36647_8_gram437_left := by decide +kernel

private def box36647_8_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram437_run0 0 0 4 5 (71858036567557) true).map Grid.toRows)
private def box36647_8_gram437_right : Option (Grid 11) := box36647_8_gram437_rightRows.map Grid.ofRows
private theorem box36647_8_gram437_right_eq : splitChild? row36647Orientation.signs box36647_8_gram437_run0 0 0 4 5 (71858036567557) true = box36647_8_gram437_right := by decide +kernel

private def box36647_8_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram437_left.bind (run row36647Orientation.signs 7 0x425121a642656194915465424251))).map Grid.toRows)
private def box36647_8_gram438_run0 : Option (Grid 11) := box36647_8_gram438_run0Rows.map Grid.ofRows
private theorem box36647_8_gram438_run0_eq : (box36647_8_gram437_left.bind (run row36647Orientation.signs 7 0x425121a642656194915465424251)) = box36647_8_gram438_run0 := by decide +kernel

private theorem box36647_8_gram438_run : box36647_8_gram437_left.bind (run row36647Orientation.signs 7 0x425121a642656194915465424251) = box36647_8_gram438_run0 :=
  box36647_8_gram438_run0_eq

def box36647_8_gram438 : Tree 11 := .close 7 0x425121a642656194915465424251
private theorem box36647_8_gram438_checked : box36647_8_gram438.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram437_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram438_run (by decide +kernel)

private def box36647_8_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram437_right.bind (run row36647Orientation.signs 8 0x6542425142a621a661a5a46561949154645265424251))).map Grid.toRows)
private def box36647_8_gram439_run0 : Option (Grid 11) := box36647_8_gram439_run0Rows.map Grid.ofRows
private theorem box36647_8_gram439_run0_eq : (box36647_8_gram437_right.bind (run row36647Orientation.signs 8 0x6542425142a621a661a5a46561949154645265424251)) = box36647_8_gram439_run0 := by decide +kernel

private def box36647_8_gram439_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram439_run0.bind (run row36647Orientation.signs 3 0x6542425142a6))).map Grid.toRows)
private def box36647_8_gram439_run8 : Option (Grid 11) := box36647_8_gram439_run8Rows.map Grid.ofRows
private theorem box36647_8_gram439_run8_eq : (box36647_8_gram439_run0.bind (run row36647Orientation.signs 3 0x6542425142a6)) = box36647_8_gram439_run8 := by decide +kernel

private theorem box36647_8_gram439_run : box36647_8_gram437_right.bind (run row36647Orientation.signs 11 0x6542425142a621a661a5a46561949154645265424251) = box36647_8_gram439_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x6542425142a621a661a5a46561949154645265424251 box36647_8_gram439_run0_eq (box36647_8_gram439_run8_eq)

def box36647_8_gram439 : Tree 11 := .close 11 0x6542425142a621a661a5a46561949154645265424251
private theorem box36647_8_gram439_checked : box36647_8_gram439.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram437_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram439_run (by decide +kernel)

def box36647_8_gram437 : Tree 11 := .split 1 0x42a6 4 5 (71858036567557) box36647_8_gram438 box36647_8_gram439
private theorem box36647_8_gram437_checked : box36647_8_gram437.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram435_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram437_run box36647_8_gram437_left_eq box36647_8_gram437_right_eq box36647_8_gram438_checked box36647_8_gram439_checked

def box36647_8_gram435 : Tree 11 := .split 0 0x0 5 6 (46612339976207) box36647_8_gram436 box36647_8_gram437
private theorem box36647_8_gram435_checked : box36647_8_gram435.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram434_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram435_run box36647_8_gram435_left_eq box36647_8_gram435_right_eq box36647_8_gram436_checked box36647_8_gram437_checked

private def box36647_8_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram434_right.bind (run row36647Orientation.signs 8 0x416565a4617471647654715476927492a4626542425192a621a6429661a5a265a964a4626542425192a621a642966184a964))).map Grid.toRows)
private def box36647_8_gram440_run0 : Option (Grid 11) := box36647_8_gram440_run0Rows.map Grid.ofRows
private theorem box36647_8_gram440_run0_eq : (box36647_8_gram434_right.bind (run row36647Orientation.signs 8 0x416565a4617471647654715476927492a4626542425192a621a6429661a5a265a964a4626542425192a621a642966184a964)) = box36647_8_gram440_run0 := by decide +kernel

private def box36647_8_gram440_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram440_run0.bind (run row36647Orientation.signs 8 0x416565a4617471647654715476927492a4626542425192a621a6429661a5a265a964))).map Grid.toRows)
private def box36647_8_gram440_run8 : Option (Grid 11) := box36647_8_gram440_run8Rows.map Grid.ofRows
private theorem box36647_8_gram440_run8_eq : (box36647_8_gram440_run0.bind (run row36647Orientation.signs 8 0x416565a4617471647654715476927492a4626542425192a621a6429661a5a265a964)) = box36647_8_gram440_run8 := by decide +kernel

private def box36647_8_gram440_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram440_run8.bind (run row36647Orientation.signs 8 0x416565a4617471647654715476927492a462))).map Grid.toRows)
private def box36647_8_gram440_run16 : Option (Grid 11) := box36647_8_gram440_run16Rows.map Grid.ofRows
private theorem box36647_8_gram440_run16_eq : (box36647_8_gram440_run8.bind (run row36647Orientation.signs 8 0x416565a4617471647654715476927492a462)) = box36647_8_gram440_run16 := by decide +kernel

private def box36647_8_gram440_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram440_run16.bind (run row36647Orientation.signs 1 0x4165))).map Grid.toRows)
private def box36647_8_gram440_run24 : Option (Grid 11) := box36647_8_gram440_run24Rows.map Grid.ofRows
private theorem box36647_8_gram440_run24_eq : (box36647_8_gram440_run16.bind (run row36647Orientation.signs 1 0x4165)) = box36647_8_gram440_run24 := by decide +kernel

private theorem box36647_8_gram440_run : box36647_8_gram434_right.bind (run row36647Orientation.signs 25 0x416565a4617471647654715476927492a4626542425192a621a6429661a5a265a964a4626542425192a621a642966184a964) = box36647_8_gram440_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x416565a4617471647654715476927492a4626542425192a621a6429661a5a265a964a4626542425192a621a642966184a964 box36647_8_gram440_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x416565a4617471647654715476927492a4626542425192a621a6429661a5a265a964 box36647_8_gram440_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x416565a4617471647654715476927492a462 box36647_8_gram440_run16_eq (box36647_8_gram440_run24_eq)))

def box36647_8_gram440 : Tree 11 := .close 25 0x416565a4617471647654715476927492a4626542425192a621a6429661a5a265a964a4626542425192a621a642966184a964
private theorem box36647_8_gram440_checked : box36647_8_gram440.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram434_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram440_run (by decide +kernel)

def box36647_8_gram434 : Tree 11 := .split 0 0x0 4 6 (-46612339976207) box36647_8_gram435 box36647_8_gram440
private theorem box36647_8_gram434_checked : box36647_8_gram434.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram426_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram434_run box36647_8_gram434_left_eq box36647_8_gram434_right_eq box36647_8_gram435_checked box36647_8_gram440_checked

def box36647_8_gram426 : Tree 11 := .split 2 0x61a5a265 4 5 (46612339976207) box36647_8_gram427 box36647_8_gram434
private theorem box36647_8_gram426_checked : box36647_8_gram426.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram425_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram426_run box36647_8_gram426_left_eq box36647_8_gram426_right_eq box36647_8_gram427_checked box36647_8_gram434_checked

private def box36647_8_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram425_right.bind (run row36647Orientation.signs 2 0x92767652))).map Grid.toRows)
private def box36647_8_gram441_run0 : Option (Grid 11) := box36647_8_gram441_run0Rows.map Grid.ofRows
private theorem box36647_8_gram441_run0_eq : (box36647_8_gram425_right.bind (run row36647Orientation.signs 2 0x92767652)) = box36647_8_gram441_run0 := by decide +kernel

private theorem box36647_8_gram441_run : box36647_8_gram425_right.bind (run row36647Orientation.signs 2 0x92767652) = box36647_8_gram441_run0 :=
  box36647_8_gram441_run0_eq

private def box36647_8_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram441_run0 0 0 4 5 (46612339976207) false).map Grid.toRows)
private def box36647_8_gram441_left : Option (Grid 11) := box36647_8_gram441_leftRows.map Grid.ofRows
private theorem box36647_8_gram441_left_eq : splitChild? row36647Orientation.signs box36647_8_gram441_run0 0 0 4 5 (46612339976207) false = box36647_8_gram441_left := by decide +kernel

private def box36647_8_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram441_run0 0 0 4 5 (46612339976207) true).map Grid.toRows)
private def box36647_8_gram441_right : Option (Grid 11) := box36647_8_gram441_rightRows.map Grid.ofRows
private theorem box36647_8_gram441_right_eq : splitChild? row36647Orientation.signs box36647_8_gram441_run0 0 0 4 5 (46612339976207) true = box36647_8_gram441_right := by decide +kernel

private def box36647_8_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram441_left.bind (run row36647Orientation.signs 4 0x4296645242964251))).map Grid.toRows)
private def box36647_8_gram442_run0 : Option (Grid 11) := box36647_8_gram442_run0Rows.map Grid.ofRows
private theorem box36647_8_gram442_run0_eq : (box36647_8_gram441_left.bind (run row36647Orientation.signs 4 0x4296645242964251)) = box36647_8_gram442_run0 := by decide +kernel

private theorem box36647_8_gram442_run : box36647_8_gram441_left.bind (run row36647Orientation.signs 4 0x4296645242964251) = box36647_8_gram442_run0 :=
  box36647_8_gram442_run0_eq

private def box36647_8_gram442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram442_run0 0 0 5 6 (147595126341609) false).map Grid.toRows)
private def box36647_8_gram442_left : Option (Grid 11) := box36647_8_gram442_leftRows.map Grid.ofRows
private theorem box36647_8_gram442_left_eq : splitChild? row36647Orientation.signs box36647_8_gram442_run0 0 0 5 6 (147595126341609) false = box36647_8_gram442_left := by decide +kernel

private def box36647_8_gram442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram442_run0 0 0 5 6 (147595126341609) true).map Grid.toRows)
private def box36647_8_gram442_right : Option (Grid 11) := box36647_8_gram442_rightRows.map Grid.ofRows
private theorem box36647_8_gram442_right_eq : splitChild? row36647Orientation.signs box36647_8_gram442_run0 0 0 5 6 (147595126341609) true = box36647_8_gram442_right := by decide +kernel

private def box36647_8_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram442_left.bind (run row36647Orientation.signs 8 0x64106054506260524052546150614251405160415021216540656194916454626052654250614251502191a6216561945462645261526542425191a621a642656194a96491545462645261526542425121a6a465a265619495649154546264526152654221a5a26542656452))).map Grid.toRows)
private def box36647_8_gram443_run0 : Option (Grid 11) := box36647_8_gram443_run0Rows.map Grid.ofRows
private theorem box36647_8_gram443_run0_eq : (box36647_8_gram442_left.bind (run row36647Orientation.signs 8 0x64106054506260524052546150614251405160415021216540656194916454626052654250614251502191a6216561945462645261526542425191a621a642656194a96491545462645261526542425121a6a465a265619495649154546264526152654221a5a26542656452)) = box36647_8_gram443_run0 := by decide +kernel

private def box36647_8_gram443_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram443_run0.bind (run row36647Orientation.signs 8 0x64106054506260524052546150614251405160415021216540656194916454626052654250614251502191a6216561945462645261526542425191a621a642656194a96491545462645261526542425121a6a465a265619495649154))).map Grid.toRows)
private def box36647_8_gram443_run8 : Option (Grid 11) := box36647_8_gram443_run8Rows.map Grid.ofRows
private theorem box36647_8_gram443_run8_eq : (box36647_8_gram443_run0.bind (run row36647Orientation.signs 8 0x64106054506260524052546150614251405160415021216540656194916454626052654250614251502191a6216561945462645261526542425191a621a642656194a96491545462645261526542425121a6a465a265619495649154)) = box36647_8_gram443_run8 := by decide +kernel

private def box36647_8_gram443_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram443_run8.bind (run row36647Orientation.signs 8 0x64106054506260524052546150614251405160415021216540656194916454626052654250614251502191a6216561945462645261526542425191a621a642656194a9649154546264526152))).map Grid.toRows)
private def box36647_8_gram443_run16 : Option (Grid 11) := box36647_8_gram443_run16Rows.map Grid.ofRows
private theorem box36647_8_gram443_run16_eq : (box36647_8_gram443_run8.bind (run row36647Orientation.signs 8 0x64106054506260524052546150614251405160415021216540656194916454626052654250614251502191a6216561945462645261526542425191a621a642656194a9649154546264526152)) = box36647_8_gram443_run16 := by decide +kernel

private def box36647_8_gram443_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram443_run16.bind (run row36647Orientation.signs 8 0x64106054506260524052546150614251405160415021216540656194916454626052654250614251502191a6216561945462645261526542425191a6))).map Grid.toRows)
private def box36647_8_gram443_run24 : Option (Grid 11) := box36647_8_gram443_run24Rows.map Grid.ofRows
private theorem box36647_8_gram443_run24_eq : (box36647_8_gram443_run16.bind (run row36647Orientation.signs 8 0x64106054506260524052546150614251405160415021216540656194916454626052654250614251502191a6216561945462645261526542425191a6)) = box36647_8_gram443_run24 := by decide +kernel

private def box36647_8_gram443_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram443_run24.bind (run row36647Orientation.signs 8 0x64106054506260524052546150614251405160415021216540656194916454626052654250614251502191a6))).map Grid.toRows)
private def box36647_8_gram443_run32 : Option (Grid 11) := box36647_8_gram443_run32Rows.map Grid.ofRows
private theorem box36647_8_gram443_run32_eq : (box36647_8_gram443_run24.bind (run row36647Orientation.signs 8 0x64106054506260524052546150614251405160415021216540656194916454626052654250614251502191a6)) = box36647_8_gram443_run32 := by decide +kernel

private def box36647_8_gram443_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram443_run32.bind (run row36647Orientation.signs 8 0x64106054506260524052546150614251405160415021216540656194))).map Grid.toRows)
private def box36647_8_gram443_run40 : Option (Grid 11) := box36647_8_gram443_run40Rows.map Grid.ofRows
private theorem box36647_8_gram443_run40_eq : (box36647_8_gram443_run32.bind (run row36647Orientation.signs 8 0x64106054506260524052546150614251405160415021216540656194)) = box36647_8_gram443_run40 := by decide +kernel

private def box36647_8_gram443_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram443_run40.bind (run row36647Orientation.signs 6 0x641060545062605240525461))).map Grid.toRows)
private def box36647_8_gram443_run48 : Option (Grid 11) := box36647_8_gram443_run48Rows.map Grid.ofRows
private theorem box36647_8_gram443_run48_eq : (box36647_8_gram443_run40.bind (run row36647Orientation.signs 6 0x641060545062605240525461)) = box36647_8_gram443_run48 := by decide +kernel

private theorem box36647_8_gram443_run : box36647_8_gram442_left.bind (run row36647Orientation.signs 54 0x64106054506260524052546150614251405160415021216540656194916454626052654250614251502191a6216561945462645261526542425191a621a642656194a96491545462645261526542425121a6a465a265619495649154546264526152654221a5a26542656452) = box36647_8_gram443_run48 :=
  run_from_eq row36647Orientation.signs 8 46 0x64106054506260524052546150614251405160415021216540656194916454626052654250614251502191a6216561945462645261526542425191a621a642656194a96491545462645261526542425121a6a465a265619495649154546264526152654221a5a26542656452 box36647_8_gram443_run0_eq (run_from_eq row36647Orientation.signs 8 38 0x64106054506260524052546150614251405160415021216540656194916454626052654250614251502191a6216561945462645261526542425191a621a642656194a96491545462645261526542425121a6a465a265619495649154 box36647_8_gram443_run8_eq (run_from_eq row36647Orientation.signs 8 30 0x64106054506260524052546150614251405160415021216540656194916454626052654250614251502191a6216561945462645261526542425191a621a642656194a9649154546264526152 box36647_8_gram443_run16_eq (run_from_eq row36647Orientation.signs 8 22 0x64106054506260524052546150614251405160415021216540656194916454626052654250614251502191a6216561945462645261526542425191a6 box36647_8_gram443_run24_eq (run_from_eq row36647Orientation.signs 8 14 0x64106054506260524052546150614251405160415021216540656194916454626052654250614251502191a6 box36647_8_gram443_run32_eq (run_from_eq row36647Orientation.signs 8 6 0x64106054506260524052546150614251405160415021216540656194 box36647_8_gram443_run40_eq (box36647_8_gram443_run48_eq))))))

def box36647_8_gram443 : Tree 11 := .close 54 0x64106054506260524052546150614251405160415021216540656194916454626052654250614251502191a6216561945462645261526542425191a621a642656194a96491545462645261526542425121a6a465a265619495649154546264526152654221a5a26542656452
private theorem box36647_8_gram443_checked : box36647_8_gram443.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram442_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram443_run (by decide +kernel)

private def box36647_8_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram442_right.bind (run row36647Orientation.signs 8 0x6542425121a554626452426542a6a465645242a6a465a265))).map Grid.toRows)
private def box36647_8_gram444_run0 : Option (Grid 11) := box36647_8_gram444_run0Rows.map Grid.ofRows
private theorem box36647_8_gram444_run0_eq : (box36647_8_gram442_right.bind (run row36647Orientation.signs 8 0x6542425121a554626452426542a6a465645242a6a465a265)) = box36647_8_gram444_run0 := by decide +kernel

private def box36647_8_gram444_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram444_run0.bind (run row36647Orientation.signs 4 0x6542425121a55462))).map Grid.toRows)
private def box36647_8_gram444_run8 : Option (Grid 11) := box36647_8_gram444_run8Rows.map Grid.ofRows
private theorem box36647_8_gram444_run8_eq : (box36647_8_gram444_run0.bind (run row36647Orientation.signs 4 0x6542425121a55462)) = box36647_8_gram444_run8 := by decide +kernel

private theorem box36647_8_gram444_run : box36647_8_gram442_right.bind (run row36647Orientation.signs 12 0x6542425121a554626452426542a6a465645242a6a465a265) = box36647_8_gram444_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x6542425121a554626452426542a6a465645242a6a465a265 box36647_8_gram444_run0_eq (box36647_8_gram444_run8_eq)

def box36647_8_gram444 : Tree 11 := .close 12 0x6542425121a554626452426542a6a465645242a6a465a265
private theorem box36647_8_gram444_checked : box36647_8_gram444.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram442_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram444_run (by decide +kernel)

def box36647_8_gram442 : Tree 11 := .split 4 0x4296645242964251 5 6 (147595126341609) box36647_8_gram443 box36647_8_gram444
private theorem box36647_8_gram442_checked : box36647_8_gram442.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram441_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram442_run box36647_8_gram442_left_eq box36647_8_gram442_right_eq box36647_8_gram443_checked box36647_8_gram444_checked

private def box36647_8_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram441_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_8_gram445_run0 : Option (Grid 11) := box36647_8_gram445_run0Rows.map Grid.ofRows
private theorem box36647_8_gram445_run0_eq : (box36647_8_gram441_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_8_gram445_run0 := by decide +kernel

private theorem box36647_8_gram445_run : box36647_8_gram441_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_8_gram445_run0 :=
  box36647_8_gram445_run0_eq

private def box36647_8_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram445_run0 0 0 4 6 (-46612339976207) false).map Grid.toRows)
private def box36647_8_gram445_left : Option (Grid 11) := box36647_8_gram445_leftRows.map Grid.ofRows
private theorem box36647_8_gram445_left_eq : splitChild? row36647Orientation.signs box36647_8_gram445_run0 0 0 4 6 (-46612339976207) false = box36647_8_gram445_left := by decide +kernel

private def box36647_8_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram445_run0 0 0 4 6 (-46612339976207) true).map Grid.toRows)
private def box36647_8_gram445_right : Option (Grid 11) := box36647_8_gram445_rightRows.map Grid.ofRows
private theorem box36647_8_gram445_right_eq : splitChild? row36647Orientation.signs box36647_8_gram445_run0 0 0 4 6 (-46612339976207) true = box36647_8_gram445_right := by decide +kernel

private theorem box36647_8_gram446_run : box36647_8_gram445_left.bind (run row36647Orientation.signs 0 0x0) = box36647_8_gram445_left :=
  run_from_zero row36647Orientation.signs 0 box36647_8_gram445_left

private def box36647_8_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram445_left 0 0 5 6 (147595126341609) false).map Grid.toRows)
private def box36647_8_gram446_left : Option (Grid 11) := box36647_8_gram446_leftRows.map Grid.ofRows
private theorem box36647_8_gram446_left_eq : splitChild? row36647Orientation.signs box36647_8_gram445_left 0 0 5 6 (147595126341609) false = box36647_8_gram446_left := by decide +kernel

private def box36647_8_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram445_left 0 0 5 6 (147595126341609) true).map Grid.toRows)
private def box36647_8_gram446_right : Option (Grid 11) := box36647_8_gram446_rightRows.map Grid.ofRows
private theorem box36647_8_gram446_right_eq : splitChild? row36647Orientation.signs box36647_8_gram445_left 0 0 5 6 (147595126341609) true = box36647_8_gram446_right := by decide +kernel

private def box36647_8_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram446_left.bind (run row36647Orientation.signs 7 0x64526542425142a621a5a465a265))).map Grid.toRows)
private def box36647_8_gram447_run0 : Option (Grid 11) := box36647_8_gram447_run0Rows.map Grid.ofRows
private theorem box36647_8_gram447_run0_eq : (box36647_8_gram446_left.bind (run row36647Orientation.signs 7 0x64526542425142a621a5a465a265)) = box36647_8_gram447_run0 := by decide +kernel

private theorem box36647_8_gram447_run : box36647_8_gram446_left.bind (run row36647Orientation.signs 7 0x64526542425142a621a5a465a265) = box36647_8_gram447_run0 :=
  box36647_8_gram447_run0_eq

def box36647_8_gram447 : Tree 11 := .close 7 0x64526542425142a621a5a465a265
private theorem box36647_8_gram447_checked : box36647_8_gram447.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram446_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram447_run (by decide +kernel)

private def box36647_8_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram446_right.bind (run row36647Orientation.signs 8 0x6542425121504276769464727462506260524297927676947462506260524251429621a5a26550627652))).map Grid.toRows)
private def box36647_8_gram448_run0 : Option (Grid 11) := box36647_8_gram448_run0Rows.map Grid.ofRows
private theorem box36647_8_gram448_run0_eq : (box36647_8_gram446_right.bind (run row36647Orientation.signs 8 0x6542425121504276769464727462506260524297927676947462506260524251429621a5a26550627652)) = box36647_8_gram448_run0 := by decide +kernel

private def box36647_8_gram448_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram448_run0.bind (run row36647Orientation.signs 8 0x6542425121504276769464727462506260524297927676947462))).map Grid.toRows)
private def box36647_8_gram448_run8 : Option (Grid 11) := box36647_8_gram448_run8Rows.map Grid.ofRows
private theorem box36647_8_gram448_run8_eq : (box36647_8_gram448_run0.bind (run row36647Orientation.signs 8 0x6542425121504276769464727462506260524297927676947462)) = box36647_8_gram448_run8 := by decide +kernel

private def box36647_8_gram448_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram448_run8.bind (run row36647Orientation.signs 5 0x65424251215042767694))).map Grid.toRows)
private def box36647_8_gram448_run16 : Option (Grid 11) := box36647_8_gram448_run16Rows.map Grid.ofRows
private theorem box36647_8_gram448_run16_eq : (box36647_8_gram448_run8.bind (run row36647Orientation.signs 5 0x65424251215042767694)) = box36647_8_gram448_run16 := by decide +kernel

private theorem box36647_8_gram448_run : box36647_8_gram446_right.bind (run row36647Orientation.signs 21 0x6542425121504276769464727462506260524297927676947462506260524251429621a5a26550627652) = box36647_8_gram448_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x6542425121504276769464727462506260524297927676947462506260524251429621a5a26550627652 box36647_8_gram448_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x6542425121504276769464727462506260524297927676947462 box36647_8_gram448_run8_eq (box36647_8_gram448_run16_eq))

def box36647_8_gram448 : Tree 11 := .close 21 0x6542425121504276769464727462506260524297927676947462506260524251429621a5a26550627652
private theorem box36647_8_gram448_checked : box36647_8_gram448.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram446_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram448_run (by decide +kernel)

def box36647_8_gram446 : Tree 11 := .split 0 0x0 5 6 (147595126341609) box36647_8_gram447 box36647_8_gram448
private theorem box36647_8_gram446_checked : box36647_8_gram446.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram445_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram446_run box36647_8_gram446_left_eq box36647_8_gram446_right_eq box36647_8_gram447_checked box36647_8_gram448_checked

private def box36647_8_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram445_right.bind (run row36647Orientation.signs 8 0x42514297927621a5a26574627652764265424296))).map Grid.toRows)
private def box36647_8_gram449_run0 : Option (Grid 11) := box36647_8_gram449_run0Rows.map Grid.ofRows
private theorem box36647_8_gram449_run0_eq : (box36647_8_gram445_right.bind (run row36647Orientation.signs 8 0x42514297927621a5a26574627652764265424296)) = box36647_8_gram449_run0 := by decide +kernel

private def box36647_8_gram449_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram449_run0.bind (run row36647Orientation.signs 2 0x42514297))).map Grid.toRows)
private def box36647_8_gram449_run8 : Option (Grid 11) := box36647_8_gram449_run8Rows.map Grid.ofRows
private theorem box36647_8_gram449_run8_eq : (box36647_8_gram449_run0.bind (run row36647Orientation.signs 2 0x42514297)) = box36647_8_gram449_run8 := by decide +kernel

private theorem box36647_8_gram449_run : box36647_8_gram445_right.bind (run row36647Orientation.signs 10 0x42514297927621a5a26574627652764265424296) = box36647_8_gram449_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x42514297927621a5a26574627652764265424296 box36647_8_gram449_run0_eq (box36647_8_gram449_run8_eq)

def box36647_8_gram449 : Tree 11 := .close 10 0x42514297927621a5a26574627652764265424296
private theorem box36647_8_gram449_checked : box36647_8_gram449.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram445_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram449_run (by decide +kernel)

def box36647_8_gram445 : Tree 11 := .split 1 0x4251 4 6 (-46612339976207) box36647_8_gram446 box36647_8_gram449
private theorem box36647_8_gram445_checked : box36647_8_gram445.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram441_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram445_run box36647_8_gram445_left_eq box36647_8_gram445_right_eq box36647_8_gram446_checked box36647_8_gram449_checked

def box36647_8_gram441 : Tree 11 := .split 2 0x92767652 4 5 (46612339976207) box36647_8_gram442 box36647_8_gram445
private theorem box36647_8_gram441_checked : box36647_8_gram441.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram425_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram441_run box36647_8_gram441_left_eq box36647_8_gram441_right_eq box36647_8_gram442_checked box36647_8_gram445_checked

def box36647_8_gram425 : Tree 11 := .split 0 0x0 5 6 (97103733158908) box36647_8_gram426 box36647_8_gram441
theorem box36647_8_gram425_checked : box36647_8_gram425.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram425_run box36647_8_gram425_left_eq box36647_8_gram425_right_eq box36647_8_gram426_checked box36647_8_gram441_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
