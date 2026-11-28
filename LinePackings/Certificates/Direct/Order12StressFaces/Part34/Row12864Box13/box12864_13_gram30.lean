module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box13.Bounds

/-! # Gram checks for row 12864 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12864_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_13_gram4_right.bind (run row12864Orientation.signs 4 0xb987879686959765))).map Grid.toRows)
private def box12864_13_gram30_run0 : Option (Grid 12) := box12864_13_gram30_run0Rows.map Grid.ofRows
private theorem box12864_13_gram30_run0_eq : (box12864_13_gram4_right.bind (run row12864Orientation.signs 4 0xb987879686959765)) = box12864_13_gram30_run0 := by decide +kernel

private theorem box12864_13_gram30_run : box12864_13_gram4_right.bind (run row12864Orientation.signs 4 0xb987879686959765) = box12864_13_gram30_run0 :=
  box12864_13_gram30_run0_eq

private def box12864_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_13_gram30_run0 0 0 4 6 (-73001715535640) false).map Grid.toRows)
private def box12864_13_gram30_left : Option (Grid 12) := box12864_13_gram30_leftRows.map Grid.ofRows
private theorem box12864_13_gram30_left_eq : splitChild? row12864Orientation.signs box12864_13_gram30_run0 0 0 4 6 (-73001715535640) false = box12864_13_gram30_left := by decide +kernel

private def box12864_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_13_gram30_run0 0 0 4 6 (-73001715535640) true).map Grid.toRows)
private def box12864_13_gram30_right : Option (Grid 12) := box12864_13_gram30_rightRows.map Grid.ofRows
private theorem box12864_13_gram30_right_eq : splitChild? row12864Orientation.signs box12864_13_gram30_run0 0 0 4 6 (-73001715535640) true = box12864_13_gram30_right := by decide +kernel

private def box12864_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_13_gram30_left.bind (run row12864Orientation.signs 27 0x312021a992b6b265326565a4a964a654635464535362321021a992b6a964a654645353623240403143b77465b265426563b465a45364))).map Grid.toRows)
private def box12864_13_gram31_run0 : Option (Grid 12) := box12864_13_gram31_run0Rows.map Grid.ofRows
private theorem box12864_13_gram31_run0_eq : (box12864_13_gram30_left.bind (run row12864Orientation.signs 27 0x312021a992b6b265326565a4a964a654635464535362321021a992b6a964a654645353623240403143b77465b265426563b465a45364)) = box12864_13_gram31_run0 := by decide +kernel

private theorem box12864_13_gram31_run : box12864_13_gram30_left.bind (run row12864Orientation.signs 27 0x312021a992b6b265326565a4a964a654635464535362321021a992b6a964a654645353623240403143b77465b265426563b465a45364) = box12864_13_gram31_run0 :=
  box12864_13_gram31_run0_eq

def box12864_13_gram31 : Tree 12 := .close 27 0x312021a992b6b265326565a4a964a654635464535362321021a992b6a964a654645353623240403143b77465b265426563b465a45364
private theorem box12864_13_gram31_checked : box12864_13_gram31.checkToFrom row12864Orientation.signs (fun _ => false) box12864_13_gram30_left = true :=
  Tree.checkToFrom_close_eq box12864_13_gram31_run (by decide +kernel)

private theorem box12864_13_gram32_run : box12864_13_gram30_right.bind (run row12864Orientation.signs 0 0x0) = box12864_13_gram30_right :=
  run_from_zero row12864Orientation.signs 0 box12864_13_gram30_right

private def box12864_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_13_gram30_right 0 0 5 6 (132194739960944) false).map Grid.toRows)
private def box12864_13_gram32_left : Option (Grid 12) := box12864_13_gram32_leftRows.map Grid.ofRows
private theorem box12864_13_gram32_left_eq : splitChild? row12864Orientation.signs box12864_13_gram30_right 0 0 5 6 (132194739960944) false = box12864_13_gram32_left := by decide +kernel

private def box12864_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_13_gram30_right 0 0 5 6 (132194739960944) true).map Grid.toRows)
private def box12864_13_gram32_right : Option (Grid 12) := box12864_13_gram32_rightRows.map Grid.ofRows
private theorem box12864_13_gram32_right_eq : splitChild? row12864Orientation.signs box12864_13_gram30_right 0 0 5 6 (132194739960944) true = box12864_13_gram32_right := by decide +kernel

private def box12864_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_13_gram32_left.bind (run row12864Orientation.signs 7 0x85b686b585b692b686b585b6b265))).map Grid.toRows)
private def box12864_13_gram33_run0 : Option (Grid 12) := box12864_13_gram33_run0Rows.map Grid.ofRows
private theorem box12864_13_gram33_run0_eq : (box12864_13_gram32_left.bind (run row12864Orientation.signs 7 0x85b686b585b692b686b585b6b265)) = box12864_13_gram33_run0 := by decide +kernel

private theorem box12864_13_gram33_run : box12864_13_gram32_left.bind (run row12864Orientation.signs 7 0x85b686b585b692b686b585b6b265) = box12864_13_gram33_run0 :=
  box12864_13_gram33_run0_eq

private def box12864_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_13_gram33_run0 0 0 4 6 (-50342003818984) false).map Grid.toRows)
private def box12864_13_gram33_left : Option (Grid 12) := box12864_13_gram33_leftRows.map Grid.ofRows
private theorem box12864_13_gram33_left_eq : splitChild? row12864Orientation.signs box12864_13_gram33_run0 0 0 4 6 (-50342003818984) false = box12864_13_gram33_left := by decide +kernel

private def box12864_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_13_gram33_run0 0 0 4 6 (-50342003818984) true).map Grid.toRows)
private def box12864_13_gram33_right : Option (Grid 12) := box12864_13_gram33_rightRows.map Grid.ofRows
private theorem box12864_13_gram33_right_eq : splitChild? row12864Orientation.signs box12864_13_gram33_run0 0 0 4 6 (-50342003818984) true = box12864_13_gram33_right := by decide +kernel

private def box12864_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_13_gram33_left.bind (run row12864Orientation.signs 11 0x74a575a4619491a24031a8b743b77465a9645364a654))).map Grid.toRows)
private def box12864_13_gram34_run0 : Option (Grid 12) := box12864_13_gram34_run0Rows.map Grid.ofRows
private theorem box12864_13_gram34_run0_eq : (box12864_13_gram33_left.bind (run row12864Orientation.signs 11 0x74a575a4619491a24031a8b743b77465a9645364a654)) = box12864_13_gram34_run0 := by decide +kernel

private theorem box12864_13_gram34_run : box12864_13_gram33_left.bind (run row12864Orientation.signs 11 0x74a575a4619491a24031a8b743b77465a9645364a654) = box12864_13_gram34_run0 :=
  box12864_13_gram34_run0_eq

private def box12864_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_13_gram34_run0 0 0 5 6 (117189441573045) false).map Grid.toRows)
private def box12864_13_gram34_left : Option (Grid 12) := box12864_13_gram34_leftRows.map Grid.ofRows
private theorem box12864_13_gram34_left_eq : splitChild? row12864Orientation.signs box12864_13_gram34_run0 0 0 5 6 (117189441573045) false = box12864_13_gram34_left := by decide +kernel

private def box12864_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_13_gram34_run0 0 0 5 6 (117189441573045) true).map Grid.toRows)
private def box12864_13_gram34_right : Option (Grid 12) := box12864_13_gram34_rightRows.map Grid.ofRows
private theorem box12864_13_gram34_right_eq : splitChild? row12864Orientation.signs box12864_13_gram34_run0 0 0 5 6 (117189441573045) true = box12864_13_gram34_right := by decide +kernel

private def box12864_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_13_gram34_left.bind (run row12864Orientation.signs 32 0x70636053654350825362635232418231214021304320321085b621b63265507381a240825362615275a132414031213051b782b621b686b5639570854365a164b1a2a892508253625062615275a13241213051b785b686b56395ba75a1646043b1a253626152324140312130432051b785b682b6759686b56395ba756084a164b1a2536261523241403121308420432097b884b751b785b682b6b796759686b56395ba7575a4b1a25362b952324140312130432097b892b6b796b95232414031432085b692b674a5ba75426563b475a4b964b164b95297b892b642b686b574a5b965b465b26575a45164))).map Grid.toRows)
private def box12864_13_gram35_run0 : Option (Grid 12) := box12864_13_gram35_run0Rows.map Grid.ofRows
private theorem box12864_13_gram35_run0_eq : (box12864_13_gram34_left.bind (run row12864Orientation.signs 32 0x70636053654350825362635232418231214021304320321085b621b63265507381a240825362615275a132414031213051b782b621b686b5639570854365a164b1a2a892508253625062615275a13241213051b785b686b56395ba75a1646043b1a253626152324140312130432051b785b682b6759686b56395ba756084a164b1a2536261523241403121308420432097b884b751b785b682b6b796759686b56395ba7575a4b1a25362b952324140312130432097b892b6b796b95232414031432085b692b674a5ba75426563b475a4b964b164b95297b892b642b686b574a5b965b465b26575a45164)) = box12864_13_gram35_run0 := by decide +kernel

private def box12864_13_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_13_gram35_run0.bind (run row12864Orientation.signs 32 0x70636053654350825362635232418231214021304320321085b621b63265507381a240825362615275a132414031213051b782b621b686b5639570854365a164b1a2a892508253625062615275a13241213051b785b686b56395ba75a1646043b1a253626152324140312130432051b785b682b6759686b56395ba756084a164b1a2536261523241403121308420432097b884b751b785b682b6b796759686b56395ba7575a4b1a25362))).map Grid.toRows)
private def box12864_13_gram35_run32 : Option (Grid 12) := box12864_13_gram35_run32Rows.map Grid.ofRows
private theorem box12864_13_gram35_run32_eq : (box12864_13_gram35_run0.bind (run row12864Orientation.signs 32 0x70636053654350825362635232418231214021304320321085b621b63265507381a240825362615275a132414031213051b782b621b686b5639570854365a164b1a2a892508253625062615275a13241213051b785b686b56395ba75a1646043b1a253626152324140312130432051b785b682b6759686b56395ba756084a164b1a2536261523241403121308420432097b884b751b785b682b6b796759686b56395ba7575a4b1a25362)) = box12864_13_gram35_run32 := by decide +kernel

private def box12864_13_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_13_gram35_run32.bind (run row12864Orientation.signs 32 0x70636053654350825362635232418231214021304320321085b621b63265507381a240825362615275a132414031213051b782b621b686b5639570854365a164b1a2a892508253625062615275a13241213051b785b686b56395ba75a1646043b1a25362615232414031))).map Grid.toRows)
private def box12864_13_gram35_run64 : Option (Grid 12) := box12864_13_gram35_run64Rows.map Grid.ofRows
private theorem box12864_13_gram35_run64_eq : (box12864_13_gram35_run32.bind (run row12864Orientation.signs 32 0x70636053654350825362635232418231214021304320321085b621b63265507381a240825362615275a132414031213051b782b621b686b5639570854365a164b1a2a892508253625062615275a13241213051b785b686b56395ba75a1646043b1a25362615232414031)) = box12864_13_gram35_run64 := by decide +kernel

private def box12864_13_gram35_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_13_gram35_run64.bind (run row12864Orientation.signs 21 0x70636053654350825362635232418231214021304320321085b621b63265507381a240825362615275a1))).map Grid.toRows)
private def box12864_13_gram35_run96 : Option (Grid 12) := box12864_13_gram35_run96Rows.map Grid.ofRows
private theorem box12864_13_gram35_run96_eq : (box12864_13_gram35_run64.bind (run row12864Orientation.signs 21 0x70636053654350825362635232418231214021304320321085b621b63265507381a240825362615275a1)) = box12864_13_gram35_run96 := by decide +kernel

private theorem box12864_13_gram35_run : box12864_13_gram34_left.bind (run row12864Orientation.signs 117 0x70636053654350825362635232418231214021304320321085b621b63265507381a240825362615275a132414031213051b782b621b686b5639570854365a164b1a2a892508253625062615275a13241213051b785b686b56395ba75a1646043b1a253626152324140312130432051b785b682b6759686b56395ba756084a164b1a2536261523241403121308420432097b884b751b785b682b6b796759686b56395ba7575a4b1a25362b952324140312130432097b892b6b796b95232414031432085b692b674a5ba75426563b475a4b964b164b95297b892b642b686b574a5b965b465b26575a45164) = box12864_13_gram35_run96 :=
  run_from_eq row12864Orientation.signs 32 85 0x70636053654350825362635232418231214021304320321085b621b63265507381a240825362615275a132414031213051b782b621b686b5639570854365a164b1a2a892508253625062615275a13241213051b785b686b56395ba75a1646043b1a253626152324140312130432051b785b682b6759686b56395ba756084a164b1a2536261523241403121308420432097b884b751b785b682b6b796759686b56395ba7575a4b1a25362b952324140312130432097b892b6b796b95232414031432085b692b674a5ba75426563b475a4b964b164b95297b892b642b686b574a5b965b465b26575a45164 box12864_13_gram35_run0_eq (run_from_eq row12864Orientation.signs 32 53 0x70636053654350825362635232418231214021304320321085b621b63265507381a240825362615275a132414031213051b782b621b686b5639570854365a164b1a2a892508253625062615275a13241213051b785b686b56395ba75a1646043b1a253626152324140312130432051b785b682b6759686b56395ba756084a164b1a2536261523241403121308420432097b884b751b785b682b6b796759686b56395ba7575a4b1a25362 box12864_13_gram35_run32_eq (run_from_eq row12864Orientation.signs 32 21 0x70636053654350825362635232418231214021304320321085b621b63265507381a240825362615275a132414031213051b782b621b686b5639570854365a164b1a2a892508253625062615275a13241213051b785b686b56395ba75a1646043b1a25362615232414031 box12864_13_gram35_run64_eq (box12864_13_gram35_run96_eq)))

def box12864_13_gram35 : Tree 12 := .close 117 0x70636053654350825362635232418231214021304320321085b621b63265507381a240825362615275a132414031213051b782b621b686b5639570854365a164b1a2a892508253625062615275a13241213051b785b686b56395ba75a1646043b1a253626152324140312130432051b785b682b6759686b56395ba756084a164b1a2536261523241403121308420432097b884b751b785b682b6b796759686b56395ba7575a4b1a25362b952324140312130432097b892b6b796b95232414031432085b692b674a5ba75426563b475a4b964b164b95297b892b642b686b574a5b965b465b26575a45164
private theorem box12864_13_gram35_checked : box12864_13_gram35.checkToFrom row12864Orientation.signs (fun _ => false) box12864_13_gram34_left = true :=
  Tree.checkToFrom_close_eq box12864_13_gram35_run (by decide +kernel)

private def box12864_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_13_gram34_right.bind (run row12864Orientation.signs 27 0x8421213084208120321042ba84b7218782b672b642b6b796879686b572b5b4a586958295b96597657465b26595a4ba64a9647564a654))).map Grid.toRows)
private def box12864_13_gram36_run0 : Option (Grid 12) := box12864_13_gram36_run0Rows.map Grid.ofRows
private theorem box12864_13_gram36_run0_eq : (box12864_13_gram34_right.bind (run row12864Orientation.signs 27 0x8421213084208120321042ba84b7218782b672b642b6b796879686b572b5b4a586958295b96597657465b26595a4ba64a9647564a654)) = box12864_13_gram36_run0 := by decide +kernel

private theorem box12864_13_gram36_run : box12864_13_gram34_right.bind (run row12864Orientation.signs 27 0x8421213084208120321042ba84b7218782b672b642b6b796879686b572b5b4a586958295b96597657465b26595a4ba64a9647564a654) = box12864_13_gram36_run0 :=
  box12864_13_gram36_run0_eq

def box12864_13_gram36 : Tree 12 := .close 27 0x8421213084208120321042ba84b7218782b672b642b6b796879686b572b5b4a586958295b96597657465b26595a4ba64a9647564a654
private theorem box12864_13_gram36_checked : box12864_13_gram36.checkToFrom row12864Orientation.signs (fun _ => false) box12864_13_gram34_right = true :=
  Tree.checkToFrom_close_eq box12864_13_gram36_run (by decide +kernel)

def box12864_13_gram34 : Tree 12 := .split 11 0x74a575a4619491a24031a8b743b77465a9645364a654 5 6 (117189441573045) box12864_13_gram35 box12864_13_gram36
private theorem box12864_13_gram34_checked : box12864_13_gram34.checkToFrom row12864Orientation.signs (fun _ => false) box12864_13_gram33_left = true :=
  Tree.checkToFrom_split_eq box12864_13_gram34_run box12864_13_gram34_left_eq box12864_13_gram34_right_eq box12864_13_gram35_checked box12864_13_gram36_checked

private def box12864_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_13_gram33_right.bind (run row12864Orientation.signs 1 0x42b6))).map Grid.toRows)
private def box12864_13_gram37_run0 : Option (Grid 12) := box12864_13_gram37_run0Rows.map Grid.ofRows
private theorem box12864_13_gram37_run0_eq : (box12864_13_gram33_right.bind (run row12864Orientation.signs 1 0x42b6)) = box12864_13_gram37_run0 := by decide +kernel

private theorem box12864_13_gram37_run : box12864_13_gram33_right.bind (run row12864Orientation.signs 1 0x42b6) = box12864_13_gram37_run0 :=
  box12864_13_gram37_run0_eq

private def box12864_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_13_gram37_run0 0 0 5 6 (117189441573045) false).map Grid.toRows)
private def box12864_13_gram37_left : Option (Grid 12) := box12864_13_gram37_leftRows.map Grid.ofRows
private theorem box12864_13_gram37_left_eq : splitChild? row12864Orientation.signs box12864_13_gram37_run0 0 0 5 6 (117189441573045) false = box12864_13_gram37_left := by decide +kernel

private def box12864_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_13_gram37_run0 0 0 5 6 (117189441573045) true).map Grid.toRows)
private def box12864_13_gram37_right : Option (Grid 12) := box12864_13_gram37_rightRows.map Grid.ofRows
private theorem box12864_13_gram37_right_eq : splitChild? row12864Orientation.signs box12864_13_gram37_run0 0 0 5 6 (117189441573045) true = box12864_13_gram37_right := by decide +kernel

private def box12864_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_13_gram37_left.bind (run row12864Orientation.signs 23 0x82312130321082b686b5218381a2a892324121304320a8b732414031432085b682b686b5b2654265a964a6544031))).map Grid.toRows)
private def box12864_13_gram38_run0 : Option (Grid 12) := box12864_13_gram38_run0Rows.map Grid.ofRows
private theorem box12864_13_gram38_run0_eq : (box12864_13_gram37_left.bind (run row12864Orientation.signs 23 0x82312130321082b686b5218381a2a892324121304320a8b732414031432085b682b686b5b2654265a964a6544031)) = box12864_13_gram38_run0 := by decide +kernel

private theorem box12864_13_gram38_run : box12864_13_gram37_left.bind (run row12864Orientation.signs 23 0x82312130321082b686b5218381a2a892324121304320a8b732414031432085b682b686b5b2654265a964a6544031) = box12864_13_gram38_run0 :=
  box12864_13_gram38_run0_eq

def box12864_13_gram38 : Tree 12 := .close 23 0x82312130321082b686b5218381a2a892324121304320a8b732414031432085b682b686b5b2654265a964a6544031
private theorem box12864_13_gram38_checked : box12864_13_gram38.checkToFrom row12864Orientation.signs (fun _ => false) box12864_13_gram37_left = true :=
  Tree.checkToFrom_close_eq box12864_13_gram38_run (by decide +kernel)

private def box12864_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_13_gram37_right.bind (run row12864Orientation.signs 12 0x8231213081203210218782b6879686b572b586959765b265))).map Grid.toRows)
private def box12864_13_gram39_run0 : Option (Grid 12) := box12864_13_gram39_run0Rows.map Grid.ofRows
private theorem box12864_13_gram39_run0_eq : (box12864_13_gram37_right.bind (run row12864Orientation.signs 12 0x8231213081203210218782b6879686b572b586959765b265)) = box12864_13_gram39_run0 := by decide +kernel

private theorem box12864_13_gram39_run : box12864_13_gram37_right.bind (run row12864Orientation.signs 12 0x8231213081203210218782b6879686b572b586959765b265) = box12864_13_gram39_run0 :=
  box12864_13_gram39_run0_eq

def box12864_13_gram39 : Tree 12 := .close 12 0x8231213081203210218782b6879686b572b586959765b265
private theorem box12864_13_gram39_checked : box12864_13_gram39.checkToFrom row12864Orientation.signs (fun _ => false) box12864_13_gram37_right = true :=
  Tree.checkToFrom_close_eq box12864_13_gram39_run (by decide +kernel)

def box12864_13_gram37 : Tree 12 := .split 1 0x42b6 5 6 (117189441573045) box12864_13_gram38 box12864_13_gram39
private theorem box12864_13_gram37_checked : box12864_13_gram37.checkToFrom row12864Orientation.signs (fun _ => false) box12864_13_gram33_right = true :=
  Tree.checkToFrom_split_eq box12864_13_gram37_run box12864_13_gram37_left_eq box12864_13_gram37_right_eq box12864_13_gram38_checked box12864_13_gram39_checked

def box12864_13_gram33 : Tree 12 := .split 7 0x85b686b585b692b686b585b6b265 4 6 (-50342003818984) box12864_13_gram34 box12864_13_gram37
private theorem box12864_13_gram33_checked : box12864_13_gram33.checkToFrom row12864Orientation.signs (fun _ => false) box12864_13_gram32_left = true :=
  Tree.checkToFrom_split_eq box12864_13_gram33_run box12864_13_gram33_left_eq box12864_13_gram33_right_eq box12864_13_gram34_checked box12864_13_gram37_checked

private def box12864_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_13_gram32_right.bind (run row12864Orientation.signs 3 0x879686959765))).map Grid.toRows)
private def box12864_13_gram40_run0 : Option (Grid 12) := box12864_13_gram40_run0Rows.map Grid.ofRows
private theorem box12864_13_gram40_run0_eq : (box12864_13_gram32_right.bind (run row12864Orientation.signs 3 0x879686959765)) = box12864_13_gram40_run0 := by decide +kernel

private theorem box12864_13_gram40_run : box12864_13_gram32_right.bind (run row12864Orientation.signs 3 0x879686959765) = box12864_13_gram40_run0 :=
  box12864_13_gram40_run0_eq

def box12864_13_gram40 : Tree 12 := .close 3 0x879686959765
private theorem box12864_13_gram40_checked : box12864_13_gram40.checkToFrom row12864Orientation.signs (fun _ => false) box12864_13_gram32_right = true :=
  Tree.checkToFrom_close_eq box12864_13_gram40_run (by decide +kernel)

def box12864_13_gram32 : Tree 12 := .split 0 0x0 5 6 (132194739960944) box12864_13_gram33 box12864_13_gram40
private theorem box12864_13_gram32_checked : box12864_13_gram32.checkToFrom row12864Orientation.signs (fun _ => false) box12864_13_gram30_right = true :=
  Tree.checkToFrom_split_eq box12864_13_gram32_run box12864_13_gram32_left_eq box12864_13_gram32_right_eq box12864_13_gram33_checked box12864_13_gram40_checked

def box12864_13_gram30 : Tree 12 := .split 4 0xb987879686959765 4 6 (-73001715535640) box12864_13_gram31 box12864_13_gram32
theorem box12864_13_gram30_checked : box12864_13_gram30.checkToFrom row12864Orientation.signs (fun _ => false) box12864_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box12864_13_gram30_run box12864_13_gram30_left_eq box12864_13_gram30_right_eq box12864_13_gram31_checked box12864_13_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
