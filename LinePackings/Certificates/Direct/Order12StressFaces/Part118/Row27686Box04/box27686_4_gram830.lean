module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

/-! # Gram checks for row 27686 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_4_gram830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram810_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_4_gram830_run0 : Option (Grid 12) := box27686_4_gram830_run0Rows.map Grid.ofRows
private theorem box27686_4_gram830_run0_eq : (box27686_4_gram810_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_4_gram830_run0 := by decide +kernel

private theorem box27686_4_gram830_run : box27686_4_gram810_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_4_gram830_run0 :=
  box27686_4_gram830_run0_eq

private def box27686_4_gram830_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram830_run0 0 0 1 10 (133852244287610) false).map Grid.toRows)
private def box27686_4_gram830_left : Option (Grid 12) := box27686_4_gram830_leftRows.map Grid.ofRows
private theorem box27686_4_gram830_left_eq : splitChild? row27686Orientation.signs box27686_4_gram830_run0 0 0 1 10 (133852244287610) false = box27686_4_gram830_left := by decide +kernel

private def box27686_4_gram830_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram830_run0 0 0 1 10 (133852244287610) true).map Grid.toRows)
private def box27686_4_gram830_right : Option (Grid 12) := box27686_4_gram830_rightRows.map Grid.ofRows
private theorem box27686_4_gram830_right_eq : splitChild? row27686Orientation.signs box27686_4_gram830_run0 0 0 1 10 (133852244287610) true = box27686_4_gram830_right := by decide +kernel

private def box27686_4_gram831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram830_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_4_gram831_run0 : Option (Grid 12) := box27686_4_gram831_run0Rows.map Grid.ofRows
private theorem box27686_4_gram831_run0_eq : (box27686_4_gram830_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_4_gram831_run0 := by decide +kernel

private theorem box27686_4_gram831_run : box27686_4_gram830_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_4_gram831_run0 :=
  box27686_4_gram831_run0_eq

private def box27686_4_gram831_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram831_run0 0 0 3 7 (95779963080124) false).map Grid.toRows)
private def box27686_4_gram831_left : Option (Grid 12) := box27686_4_gram831_leftRows.map Grid.ofRows
private theorem box27686_4_gram831_left_eq : splitChild? row27686Orientation.signs box27686_4_gram831_run0 0 0 3 7 (95779963080124) false = box27686_4_gram831_left := by decide +kernel

private def box27686_4_gram831_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram831_run0 0 0 3 7 (95779963080124) true).map Grid.toRows)
private def box27686_4_gram831_right : Option (Grid 12) := box27686_4_gram831_rightRows.map Grid.ofRows
private theorem box27686_4_gram831_right_eq : splitChild? row27686Orientation.signs box27686_4_gram831_run0 0 0 3 7 (95779963080124) true = box27686_4_gram831_right := by decide +kernel

private def box27686_4_gram832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram831_left.bind (run row27686Orientation.signs 6 0x40313270923043a7a3717031))).map Grid.toRows)
private def box27686_4_gram832_run0 : Option (Grid 12) := box27686_4_gram832_run0Rows.map Grid.ofRows
private theorem box27686_4_gram832_run0_eq : (box27686_4_gram831_left.bind (run row27686Orientation.signs 6 0x40313270923043a7a3717031)) = box27686_4_gram832_run0 := by decide +kernel

private theorem box27686_4_gram832_run : box27686_4_gram831_left.bind (run row27686Orientation.signs 6 0x40313270923043a7a3717031) = box27686_4_gram832_run0 :=
  box27686_4_gram832_run0_eq

private def box27686_4_gram832_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram832_run0 0 0 1 7 (-27563401360259) false).map Grid.toRows)
private def box27686_4_gram832_left : Option (Grid 12) := box27686_4_gram832_leftRows.map Grid.ofRows
private theorem box27686_4_gram832_left_eq : splitChild? row27686Orientation.signs box27686_4_gram832_run0 0 0 1 7 (-27563401360259) false = box27686_4_gram832_left := by decide +kernel

private def box27686_4_gram832_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram832_run0 0 0 1 7 (-27563401360259) true).map Grid.toRows)
private def box27686_4_gram832_right : Option (Grid 12) := box27686_4_gram832_rightRows.map Grid.ofRows
private theorem box27686_4_gram832_right_eq : splitChild? row27686Orientation.signs box27686_4_gram832_run0 0 0 1 7 (-27563401360259) true = box27686_4_gram832_right := by decide +kernel

private def box27686_4_gram833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram832_left.bind (run row27686Orientation.signs 19 0x9840819384a0984080739731403184a0327084a787a380a3a0739143a072a471a37143717031))).map Grid.toRows)
private def box27686_4_gram833_run0 : Option (Grid 12) := box27686_4_gram833_run0Rows.map Grid.ofRows
private theorem box27686_4_gram833_run0_eq : (box27686_4_gram832_left.bind (run row27686Orientation.signs 19 0x9840819384a0984080739731403184a0327084a787a380a3a0739143a072a471a37143717031)) = box27686_4_gram833_run0 := by decide +kernel

private theorem box27686_4_gram833_run : box27686_4_gram832_left.bind (run row27686Orientation.signs 19 0x9840819384a0984080739731403184a0327084a787a380a3a0739143a072a471a37143717031) = box27686_4_gram833_run0 :=
  box27686_4_gram833_run0_eq

private def box27686_4_gram833_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram833_run0 0 0 1 10 (122042372851237) false).map Grid.toRows)
private def box27686_4_gram833_left : Option (Grid 12) := box27686_4_gram833_leftRows.map Grid.ofRows
private theorem box27686_4_gram833_left_eq : splitChild? row27686Orientation.signs box27686_4_gram833_run0 0 0 1 10 (122042372851237) false = box27686_4_gram833_left := by decide +kernel

private def box27686_4_gram833_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram833_run0 0 0 1 10 (122042372851237) true).map Grid.toRows)
private def box27686_4_gram833_right : Option (Grid 12) := box27686_4_gram833_rightRows.map Grid.ofRows
private theorem box27686_4_gram833_right_eq : splitChild? row27686Orientation.signs box27686_4_gram833_run0 0 0 1 10 (122042372851237) true = box27686_4_gram833_right := by decide +kernel

private def box27686_4_gram834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram833_left.bind (run row27686Orientation.signs 32 0x409898b696758675967186719571857184717621984061a521739753a653769296726352954184a092a032a06320978352738073607287a1a0517051503132a08193a27350739143769296725471537192a032a0a94043a721a7a9839783a273a07387a175a1a471a371))).map Grid.toRows)
private def box27686_4_gram834_run0 : Option (Grid 12) := box27686_4_gram834_run0Rows.map Grid.ofRows
private theorem box27686_4_gram834_run0_eq : (box27686_4_gram833_left.bind (run row27686Orientation.signs 32 0x409898b696758675967186719571857184717621984061a521739753a653769296726352954184a092a032a06320978352738073607287a1a0517051503132a08193a27350739143769296725471537192a032a0a94043a721a7a9839783a273a07387a175a1a471a371)) = box27686_4_gram834_run0 := by decide +kernel

private def box27686_4_gram834_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram834_run0.bind (run row27686Orientation.signs 21 0x409898b696758675967186719571857184717621984061a521739753a653769296726352954184a092a0))).map Grid.toRows)
private def box27686_4_gram834_run32 : Option (Grid 12) := box27686_4_gram834_run32Rows.map Grid.ofRows
private theorem box27686_4_gram834_run32_eq : (box27686_4_gram834_run0.bind (run row27686Orientation.signs 21 0x409898b696758675967186719571857184717621984061a521739753a653769296726352954184a092a0)) = box27686_4_gram834_run32 := by decide +kernel

private theorem box27686_4_gram834_run : box27686_4_gram833_left.bind (run row27686Orientation.signs 53 0x409898b696758675967186719571857184717621984061a521739753a653769296726352954184a092a032a06320978352738073607287a1a0517051503132a08193a27350739143769296725471537192a032a0a94043a721a7a9839783a273a07387a175a1a471a371) = box27686_4_gram834_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x409898b696758675967186719571857184717621984061a521739753a653769296726352954184a092a032a06320978352738073607287a1a0517051503132a08193a27350739143769296725471537192a032a0a94043a721a7a9839783a273a07387a175a1a471a371 box27686_4_gram834_run0_eq (box27686_4_gram834_run32_eq)

def box27686_4_gram834 : Tree 12 := .close 53 0x409898b696758675967186719571857184717621984061a521739753a653769296726352954184a092a032a06320978352738073607287a1a0517051503132a08193a27350739143769296725471537192a032a0a94043a721a7a9839783a273a07387a175a1a471a371
private theorem box27686_4_gram834_checked : box27686_4_gram834.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram833_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram834_run (by decide +kernel)

private def box27686_4_gram835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram833_right.bind (run row27686Orientation.signs 18 0x8176617587a3a37276212130321021a761a5a271a621213032a721a761a5a27375a1a371))).map Grid.toRows)
private def box27686_4_gram835_run0 : Option (Grid 12) := box27686_4_gram835_run0Rows.map Grid.ofRows
private theorem box27686_4_gram835_run0_eq : (box27686_4_gram833_right.bind (run row27686Orientation.signs 18 0x8176617587a3a37276212130321021a761a5a271a621213032a721a761a5a27375a1a371)) = box27686_4_gram835_run0 := by decide +kernel

private theorem box27686_4_gram835_run : box27686_4_gram833_right.bind (run row27686Orientation.signs 18 0x8176617587a3a37276212130321021a761a5a271a621213032a721a761a5a27375a1a371) = box27686_4_gram835_run0 :=
  box27686_4_gram835_run0_eq

def box27686_4_gram835 : Tree 12 := .close 18 0x8176617587a3a37276212130321021a761a5a271a621213032a721a761a5a27375a1a371
private theorem box27686_4_gram835_checked : box27686_4_gram835.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram833_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram835_run (by decide +kernel)

def box27686_4_gram833 : Tree 12 := .split 19 0x9840819384a0984080739731403184a0327084a787a380a3a0739143a072a471a37143717031 1 10 (122042372851237) box27686_4_gram834 box27686_4_gram835
private theorem box27686_4_gram833_checked : box27686_4_gram833.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram832_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram833_run box27686_4_gram833_left_eq box27686_4_gram833_right_eq box27686_4_gram834_checked box27686_4_gram835_checked

private def box27686_4_gram836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram832_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671867163717621984096b821a7617587a38493a273817321738073a3728671762184a09840321021a761a587a3a27381732173a0738073a6537653a372a072635287a184a06320321021a787a3a273527381732173a0738073a37232a087a3a273a0739753a372a0726072954132a0a2739143a072537140313270974084a743a732a7a273a07387a175a15471a371437176517031))).map Grid.toRows)
private def box27686_4_gram836_run0 : Option (Grid 12) := box27686_4_gram836_run0Rows.map Grid.ofRows
private theorem box27686_4_gram836_run0_eq : (box27686_4_gram832_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671867163717621984096b821a7617587a38493a273817321738073a3728671762184a09840321021a761a587a3a27381732173a0738073a6537653a372a072635287a184a06320321021a787a3a273527381732173a0738073a37232a087a3a273a0739753a372a0726072954132a0a2739143a072537140313270974084a743a732a7a273a07387a175a15471a371437176517031)) = box27686_4_gram836_run0 := by decide +kernel

private def box27686_4_gram836_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram836_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671867163717621984096b821a7617587a38493a273817321738073a3728671762184a09840321021a761a587a3a27381732173a0738073a6537653a372a072635287a184a06320321021a787a3a273527381732173))).map Grid.toRows)
private def box27686_4_gram836_run32 : Option (Grid 12) := box27686_4_gram836_run32Rows.map Grid.ofRows
private theorem box27686_4_gram836_run32_eq : (box27686_4_gram836_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671867163717621984096b821a7617587a38493a273817321738073a3728671762184a09840321021a761a587a3a27381732173a0738073a6537653a372a072635287a184a06320321021a787a3a273527381732173)) = box27686_4_gram836_run32 := by decide +kernel

private def box27686_4_gram836_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram836_run32.bind (run row27686Orientation.signs 15 0x63b996b8b39898b69671867163717621984096b821a7617587a38493a273))).map Grid.toRows)
private def box27686_4_gram836_run64 : Option (Grid 12) := box27686_4_gram836_run64Rows.map Grid.ofRows
private theorem box27686_4_gram836_run64_eq : (box27686_4_gram836_run32.bind (run row27686Orientation.signs 15 0x63b996b8b39898b69671867163717621984096b821a7617587a38493a273)) = box27686_4_gram836_run64 := by decide +kernel

private theorem box27686_4_gram836_run : box27686_4_gram832_right.bind (run row27686Orientation.signs 79 0x63b996b8b39898b69671867163717621984096b821a7617587a38493a273817321738073a3728671762184a09840321021a761a587a3a27381732173a0738073a6537653a372a072635287a184a06320321021a787a3a273527381732173a0738073a37232a087a3a273a0739753a372a0726072954132a0a2739143a072537140313270974084a743a732a7a273a07387a175a15471a371437176517031) = box27686_4_gram836_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0x63b996b8b39898b69671867163717621984096b821a7617587a38493a273817321738073a3728671762184a09840321021a761a587a3a27381732173a0738073a6537653a372a072635287a184a06320321021a787a3a273527381732173a0738073a37232a087a3a273a0739753a372a0726072954132a0a2739143a072537140313270974084a743a732a7a273a07387a175a15471a371437176517031 box27686_4_gram836_run0_eq (run_from_eq row27686Orientation.signs 32 15 0x63b996b8b39898b69671867163717621984096b821a7617587a38493a273817321738073a3728671762184a09840321021a761a587a3a27381732173a0738073a6537653a372a072635287a184a06320321021a787a3a273527381732173 box27686_4_gram836_run32_eq (box27686_4_gram836_run64_eq))

def box27686_4_gram836 : Tree 12 := .close 79 0x63b996b8b39898b69671867163717621984096b821a7617587a38493a273817321738073a3728671762184a09840321021a761a587a3a27381732173a0738073a6537653a372a072635287a184a06320321021a787a3a273527381732173a0738073a37232a087a3a273a0739753a372a0726072954132a0a2739143a072537140313270974084a743a732a7a273a07387a175a15471a371437176517031
private theorem box27686_4_gram836_checked : box27686_4_gram836.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram832_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram836_run (by decide +kernel)

def box27686_4_gram832 : Tree 12 := .split 6 0x40313270923043a7a3717031 1 7 (-27563401360259) box27686_4_gram833 box27686_4_gram836
private theorem box27686_4_gram832_checked : box27686_4_gram832.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram831_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram832_run box27686_4_gram832_left_eq box27686_4_gram832_right_eq box27686_4_gram833_checked box27686_4_gram836_checked

private def box27686_4_gram837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram831_right.bind (run row27686Orientation.signs 8 0x3270213043a732a7a273a37170313270))).map Grid.toRows)
private def box27686_4_gram837_run0 : Option (Grid 12) := box27686_4_gram837_run0Rows.map Grid.ofRows
private theorem box27686_4_gram837_run0_eq : (box27686_4_gram831_right.bind (run row27686Orientation.signs 8 0x3270213043a732a7a273a37170313270)) = box27686_4_gram837_run0 := by decide +kernel

private theorem box27686_4_gram837_run : box27686_4_gram831_right.bind (run row27686Orientation.signs 8 0x3270213043a732a7a273a37170313270) = box27686_4_gram837_run0 :=
  box27686_4_gram837_run0_eq

private def box27686_4_gram837_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram837_run0 0 0 1 7 (-27563401360259) false).map Grid.toRows)
private def box27686_4_gram837_left : Option (Grid 12) := box27686_4_gram837_leftRows.map Grid.ofRows
private theorem box27686_4_gram837_left_eq : splitChild? row27686Orientation.signs box27686_4_gram837_run0 0 0 1 7 (-27563401360259) false = box27686_4_gram837_left := by decide +kernel

private def box27686_4_gram837_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram837_run0 0 0 1 7 (-27563401360259) true).map Grid.toRows)
private def box27686_4_gram837_right : Option (Grid 12) := box27686_4_gram837_rightRows.map Grid.ofRows
private theorem box27686_4_gram837_right_eq : splitChild? row27686Orientation.signs box27686_4_gram837_run0 0 0 1 7 (-27563401360259) true = box27686_4_gram837_right := by decide +kernel

private def box27686_4_gram838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram837_left.bind (run row27686Orientation.signs 32 0x409898b6967598a3a98397838073a3728671a27140317621a32184a0a9402130321043a721a761a587a3a0738073a37287a1a271a62121306120321021a7819397539571a271954198a0a9402130321021a78073975354715371a27195414031213084a732a721a787a3a0739143a072607275a1a4715471a3714371a2717031))).map Grid.toRows)
private def box27686_4_gram838_run0 : Option (Grid 12) := box27686_4_gram838_run0Rows.map Grid.ofRows
private theorem box27686_4_gram838_run0_eq : (box27686_4_gram837_left.bind (run row27686Orientation.signs 32 0x409898b6967598a3a98397838073a3728671a27140317621a32184a0a9402130321043a721a761a587a3a0738073a37287a1a271a62121306120321021a7819397539571a271954198a0a9402130321021a78073975354715371a27195414031213084a732a721a787a3a0739143a072607275a1a4715471a3714371a2717031)) = box27686_4_gram838_run0 := by decide +kernel

private def box27686_4_gram838_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram838_run0.bind (run row27686Orientation.signs 32 0x409898b6967598a3a98397838073a3728671a27140317621a32184a0a9402130321043a721a761a587a3a0738073a37287a1a271a62121306120321021a78193))).map Grid.toRows)
private def box27686_4_gram838_run32 : Option (Grid 12) := box27686_4_gram838_run32Rows.map Grid.ofRows
private theorem box27686_4_gram838_run32_eq : (box27686_4_gram838_run0.bind (run row27686Orientation.signs 32 0x409898b6967598a3a98397838073a3728671a27140317621a32184a0a9402130321043a721a761a587a3a0738073a37287a1a271a62121306120321021a78193)) = box27686_4_gram838_run32 := by decide +kernel

private theorem box27686_4_gram838_run : box27686_4_gram837_left.bind (run row27686Orientation.signs 64 0x409898b6967598a3a98397838073a3728671a27140317621a32184a0a9402130321043a721a761a587a3a0738073a37287a1a271a62121306120321021a7819397539571a271954198a0a9402130321021a78073975354715371a27195414031213084a732a721a787a3a0739143a072607275a1a4715471a3714371a2717031) = box27686_4_gram838_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x409898b6967598a3a98397838073a3728671a27140317621a32184a0a9402130321043a721a761a587a3a0738073a37287a1a271a62121306120321021a7819397539571a271954198a0a9402130321021a78073975354715371a27195414031213084a732a721a787a3a0739143a072607275a1a4715471a3714371a2717031 box27686_4_gram838_run0_eq (box27686_4_gram838_run32_eq)

def box27686_4_gram838 : Tree 12 := .close 64 0x409898b6967598a3a98397838073a3728671a27140317621a32184a0a9402130321043a721a761a587a3a0738073a37287a1a271a62121306120321021a7819397539571a271954198a0a9402130321021a78073975354715371a27195414031213084a732a721a787a3a0739143a072607275a1a4715471a3714371a2717031
private theorem box27686_4_gram838_checked : box27686_4_gram838.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram837_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram838_run (by decide +kernel)

private def box27686_4_gram839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram837_right.bind (run row27686Orientation.signs 9 0x312021a7a273a372a2713271213032a7a371))).map Grid.toRows)
private def box27686_4_gram839_run0 : Option (Grid 12) := box27686_4_gram839_run0Rows.map Grid.ofRows
private theorem box27686_4_gram839_run0_eq : (box27686_4_gram837_right.bind (run row27686Orientation.signs 9 0x312021a7a273a372a2713271213032a7a371)) = box27686_4_gram839_run0 := by decide +kernel

private theorem box27686_4_gram839_run : box27686_4_gram837_right.bind (run row27686Orientation.signs 9 0x312021a7a273a372a2713271213032a7a371) = box27686_4_gram839_run0 :=
  box27686_4_gram839_run0_eq

def box27686_4_gram839 : Tree 12 := .close 9 0x312021a7a273a372a2713271213032a7a371
private theorem box27686_4_gram839_checked : box27686_4_gram839.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram837_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram839_run (by decide +kernel)

def box27686_4_gram837 : Tree 12 := .split 8 0x3270213043a732a7a273a37170313270 1 7 (-27563401360259) box27686_4_gram838 box27686_4_gram839
private theorem box27686_4_gram837_checked : box27686_4_gram837.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram831_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram837_run box27686_4_gram837_left_eq box27686_4_gram837_right_eq box27686_4_gram838_checked box27686_4_gram839_checked

def box27686_4_gram831 : Tree 12 := .split 1 0xa471 3 7 (95779963080124) box27686_4_gram832 box27686_4_gram837
private theorem box27686_4_gram831_checked : box27686_4_gram831.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram830_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram831_run box27686_4_gram831_left_eq box27686_4_gram831_right_eq box27686_4_gram832_checked box27686_4_gram837_checked

private def box27686_4_gram840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram830_right.bind (run row27686Orientation.signs 26 0x321032a721a7a273a372a3212130321021a7a273a372a2712130321021a7a273a372a2712130321021a7a271213032a7a273a371))).map Grid.toRows)
private def box27686_4_gram840_run0 : Option (Grid 12) := box27686_4_gram840_run0Rows.map Grid.ofRows
private theorem box27686_4_gram840_run0_eq : (box27686_4_gram830_right.bind (run row27686Orientation.signs 26 0x321032a721a7a273a372a3212130321021a7a273a372a2712130321021a7a273a372a2712130321021a7a271213032a7a273a371)) = box27686_4_gram840_run0 := by decide +kernel

private theorem box27686_4_gram840_run : box27686_4_gram830_right.bind (run row27686Orientation.signs 26 0x321032a721a7a273a372a3212130321021a7a273a372a2712130321021a7a273a372a2712130321021a7a271213032a7a273a371) = box27686_4_gram840_run0 :=
  box27686_4_gram840_run0_eq

def box27686_4_gram840 : Tree 12 := .close 26 0x321032a721a7a273a372a3212130321021a7a273a372a2712130321021a7a273a372a2712130321021a7a271213032a7a273a371
private theorem box27686_4_gram840_checked : box27686_4_gram840.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram830_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram840_run (by decide +kernel)

def box27686_4_gram830 : Tree 12 := .split 2 0x32707031 1 10 (133852244287610) box27686_4_gram831 box27686_4_gram840
theorem box27686_4_gram830_checked : box27686_4_gram830.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram810_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram830_run box27686_4_gram830_left_eq box27686_4_gram830_right_eq box27686_4_gram831_checked box27686_4_gram840_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
