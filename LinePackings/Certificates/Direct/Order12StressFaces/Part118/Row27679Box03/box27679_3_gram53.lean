module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box03.Bounds

/-! # Gram checks for row 27679 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_3_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram52_left.bind (run row27679Orientation.signs 3 0x549364315431))).map Grid.toRows)
private def box27679_3_gram53_run0 : Option (Grid 12) := box27679_3_gram53_run0Rows.map Grid.ofRows
private theorem box27679_3_gram53_run0_eq : (box27679_3_gram52_left.bind (run row27679Orientation.signs 3 0x549364315431)) = box27679_3_gram53_run0 := by decide +kernel

private theorem box27679_3_gram53_run : box27679_3_gram52_left.bind (run row27679Orientation.signs 3 0x549364315431) = box27679_3_gram53_run0 :=
  box27679_3_gram53_run0_eq

private def box27679_3_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram53_run0 0 0 1 7 (-59063745565421) false).map Grid.toRows)
private def box27679_3_gram53_left : Option (Grid 12) := box27679_3_gram53_leftRows.map Grid.ofRows
private theorem box27679_3_gram53_left_eq : splitChild? row27679Orientation.signs box27679_3_gram53_run0 0 0 1 7 (-59063745565421) false = box27679_3_gram53_left := by decide +kernel

private def box27679_3_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram53_run0 0 0 1 7 (-59063745565421) true).map Grid.toRows)
private def box27679_3_gram53_right : Option (Grid 12) := box27679_3_gram53_rightRows.map Grid.ofRows
private theorem box27679_3_gram53_right_eq : splitChild? row27679Orientation.signs box27679_3_gram53_run0 0 0 1 7 (-59063745565421) true = box27679_3_gram53_right := by decide +kernel

private theorem box27679_3_gram54_run : box27679_3_gram53_left.bind (run row27679Orientation.signs 0 0x0) = box27679_3_gram53_left :=
  run_from_zero row27679Orientation.signs 0 box27679_3_gram53_left

private def box27679_3_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram53_left 0 0 3 4 (83566488329134) false).map Grid.toRows)
private def box27679_3_gram54_left : Option (Grid 12) := box27679_3_gram54_leftRows.map Grid.ofRows
private theorem box27679_3_gram54_left_eq : splitChild? row27679Orientation.signs box27679_3_gram53_left 0 0 3 4 (83566488329134) false = box27679_3_gram54_left := by decide +kernel

private def box27679_3_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram53_left 0 0 3 4 (83566488329134) true).map Grid.toRows)
private def box27679_3_gram54_right : Option (Grid 12) := box27679_3_gram54_rightRows.map Grid.ofRows
private theorem box27679_3_gram54_right_eq : splitChild? row27679Orientation.signs box27679_3_gram53_left 0 0 3 4 (83566488329134) true = box27679_3_gram54_right := by decide +kernel

private def box27679_3_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram54_left.bind (run row27679Orientation.signs 7 0x319663b46194b384b64391436431))).map Grid.toRows)
private def box27679_3_gram55_run0 : Option (Grid 12) := box27679_3_gram55_run0Rows.map Grid.ofRows
private theorem box27679_3_gram55_run0_eq : (box27679_3_gram54_left.bind (run row27679Orientation.signs 7 0x319663b46194b384b64391436431)) = box27679_3_gram55_run0 := by decide +kernel

private theorem box27679_3_gram55_run : box27679_3_gram54_left.bind (run row27679Orientation.signs 7 0x319663b46194b384b64391436431) = box27679_3_gram55_run0 :=
  box27679_3_gram55_run0_eq

def box27679_3_gram55 : Tree 12 := .close 7 0x319663b46194b384b64391436431
private theorem box27679_3_gram55_checked : box27679_3_gram55.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram54_left = true :=
  Tree.checkToFrom_close_eq box27679_3_gram55_run (by decide +kernel)

private def box27679_3_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram54_right.bind (run row27679Orientation.signs 1 0xb384))).map Grid.toRows)
private def box27679_3_gram56_run0 : Option (Grid 12) := box27679_3_gram56_run0Rows.map Grid.ofRows
private theorem box27679_3_gram56_run0_eq : (box27679_3_gram54_right.bind (run row27679Orientation.signs 1 0xb384)) = box27679_3_gram56_run0 := by decide +kernel

private theorem box27679_3_gram56_run : box27679_3_gram54_right.bind (run row27679Orientation.signs 1 0xb384) = box27679_3_gram56_run0 :=
  box27679_3_gram56_run0_eq

private def box27679_3_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram56_run0 0 0 1 7 (-80181485769810) false).map Grid.toRows)
private def box27679_3_gram56_left : Option (Grid 12) := box27679_3_gram56_leftRows.map Grid.ofRows
private theorem box27679_3_gram56_left_eq : splitChild? row27679Orientation.signs box27679_3_gram56_run0 0 0 1 7 (-80181485769810) false = box27679_3_gram56_left := by decide +kernel

private def box27679_3_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram56_run0 0 0 1 7 (-80181485769810) true).map Grid.toRows)
private def box27679_3_gram56_right : Option (Grid 12) := box27679_3_gram56_rightRows.map Grid.ofRows
private theorem box27679_3_gram56_right_eq : splitChild? row27679Orientation.signs box27679_3_gram56_run0 0 0 1 7 (-80181485769810) true = box27679_3_gram56_right := by decide +kernel

private def box27679_3_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram56_left.bind (run row27679Orientation.signs 2 0x82717541))).map Grid.toRows)
private def box27679_3_gram57_run0 : Option (Grid 12) := box27679_3_gram57_run0Rows.map Grid.ofRows
private theorem box27679_3_gram57_run0_eq : (box27679_3_gram56_left.bind (run row27679Orientation.signs 2 0x82717541)) = box27679_3_gram57_run0 := by decide +kernel

private theorem box27679_3_gram57_run : box27679_3_gram56_left.bind (run row27679Orientation.signs 2 0x82717541) = box27679_3_gram57_run0 :=
  box27679_3_gram57_run0_eq

private def box27679_3_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram57_run0 0 0 3 4 (103849678068652) false).map Grid.toRows)
private def box27679_3_gram57_left : Option (Grid 12) := box27679_3_gram57_leftRows.map Grid.ofRows
private theorem box27679_3_gram57_left_eq : splitChild? row27679Orientation.signs box27679_3_gram57_run0 0 0 3 4 (103849678068652) false = box27679_3_gram57_left := by decide +kernel

private def box27679_3_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram57_run0 0 0 3 4 (103849678068652) true).map Grid.toRows)
private def box27679_3_gram57_right : Option (Grid 12) := box27679_3_gram57_rightRows.map Grid.ofRows
private theorem box27679_3_gram57_right_eq : splitChild? row27679Orientation.signs box27679_3_gram57_run0 0 0 3 4 (103849678068652) true = box27679_3_gram57_right := by decide +kernel

private def box27679_3_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram57_left.bind (run row27679Orientation.signs 32 0xa5745483a4537581548175baa3b885a7a397b796b36464b381939843b643b5438543a47154719741a821984021303210a175b384b36421737563765391438043327185417541734164315431))).map Grid.toRows)
private def box27679_3_gram58_run0 : Option (Grid 12) := box27679_3_gram58_run0Rows.map Grid.ofRows
private theorem box27679_3_gram58_run0_eq : (box27679_3_gram57_left.bind (run row27679Orientation.signs 32 0xa5745483a4537581548175baa3b885a7a397b796b36464b381939843b643b5438543a47154719741a821984021303210a175b384b36421737563765391438043327185417541734164315431)) = box27679_3_gram58_run0 := by decide +kernel

private def box27679_3_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram58_run0.bind (run row27679Orientation.signs 6 0xa5745483a4537581548175ba))).map Grid.toRows)
private def box27679_3_gram58_run32 : Option (Grid 12) := box27679_3_gram58_run32Rows.map Grid.ofRows
private theorem box27679_3_gram58_run32_eq : (box27679_3_gram58_run0.bind (run row27679Orientation.signs 6 0xa5745483a4537581548175ba)) = box27679_3_gram58_run32 := by decide +kernel

private theorem box27679_3_gram58_run : box27679_3_gram57_left.bind (run row27679Orientation.signs 38 0xa5745483a4537581548175baa3b885a7a397b796b36464b381939843b643b5438543a47154719741a821984021303210a175b384b36421737563765391438043327185417541734164315431) = box27679_3_gram58_run32 :=
  run_from_eq row27679Orientation.signs 32 6 0xa5745483a4537581548175baa3b885a7a397b796b36464b381939843b643b5438543a47154719741a821984021303210a175b384b36421737563765391438043327185417541734164315431 box27679_3_gram58_run0_eq (box27679_3_gram58_run32_eq)

def box27679_3_gram58 : Tree 12 := .close 38 0xa5745483a4537581548175baa3b885a7a397b796b36464b381939843b643b5438543a47154719741a821984021303210a175b384b36421737563765391438043327185417541734164315431
private theorem box27679_3_gram58_checked : box27679_3_gram58.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram57_left = true :=
  Tree.checkToFrom_close_eq box27679_3_gram58_run (by decide +kernel)

private def box27679_3_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram57_right.bind (run row27679Orientation.signs 32 0x758375417341534185a771a5a17575815481a85185ba75baa8b7a187a1748193a453b543b7815481984185baa8b7a387b18481939843b543b781548184718541a8b785a7a897b38481939843b7818471a397b1848193984397419840b19375639143804373414031))).map Grid.toRows)
private def box27679_3_gram59_run0 : Option (Grid 12) := box27679_3_gram59_run0Rows.map Grid.ofRows
private theorem box27679_3_gram59_run0_eq : (box27679_3_gram57_right.bind (run row27679Orientation.signs 32 0x758375417341534185a771a5a17575815481a85185ba75baa8b7a187a1748193a453b543b7815481984185baa8b7a387b18481939843b543b781548184718541a8b785a7a897b38481939843b7818471a397b1848193984397419840b19375639143804373414031)) = box27679_3_gram59_run0 := by decide +kernel

private def box27679_3_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram59_run0.bind (run row27679Orientation.signs 20 0x758375417341534185a771a5a17575815481a85185ba75baa8b7a187a1748193a453b543b7815481))).map Grid.toRows)
private def box27679_3_gram59_run32 : Option (Grid 12) := box27679_3_gram59_run32Rows.map Grid.ofRows
private theorem box27679_3_gram59_run32_eq : (box27679_3_gram59_run0.bind (run row27679Orientation.signs 20 0x758375417341534185a771a5a17575815481a85185ba75baa8b7a187a1748193a453b543b7815481)) = box27679_3_gram59_run32 := by decide +kernel

private theorem box27679_3_gram59_run : box27679_3_gram57_right.bind (run row27679Orientation.signs 52 0x758375417341534185a771a5a17575815481a85185ba75baa8b7a187a1748193a453b543b7815481984185baa8b7a387b18481939843b543b781548184718541a8b785a7a897b38481939843b7818471a397b1848193984397419840b19375639143804373414031) = box27679_3_gram59_run32 :=
  run_from_eq row27679Orientation.signs 32 20 0x758375417341534185a771a5a17575815481a85185ba75baa8b7a187a1748193a453b543b7815481984185baa8b7a387b18481939843b543b781548184718541a8b785a7a897b38481939843b7818471a397b1848193984397419840b19375639143804373414031 box27679_3_gram59_run0_eq (box27679_3_gram59_run32_eq)

def box27679_3_gram59 : Tree 12 := .close 52 0x758375417341534185a771a5a17575815481a85185ba75baa8b7a187a1748193a453b543b7815481984185baa8b7a387b18481939843b543b781548184718541a8b785a7a897b38481939843b7818471a397b1848193984397419840b19375639143804373414031
private theorem box27679_3_gram59_checked : box27679_3_gram59.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram57_right = true :=
  Tree.checkToFrom_close_eq box27679_3_gram59_run (by decide +kernel)

def box27679_3_gram57 : Tree 12 := .split 2 0x82717541 3 4 (103849678068652) box27679_3_gram58 box27679_3_gram59
private theorem box27679_3_gram57_checked : box27679_3_gram57.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram56_left = true :=
  Tree.checkToFrom_split_eq box27679_3_gram57_run box27679_3_gram57_left_eq box27679_3_gram57_right_eq box27679_3_gram58_checked box27679_3_gram59_checked

private theorem box27679_3_gram60_run : box27679_3_gram56_right.bind (run row27679Orientation.signs 0 0x0) = box27679_3_gram56_right :=
  run_from_zero row27679Orientation.signs 0 box27679_3_gram56_right

private def box27679_3_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram56_right 0 0 3 4 (103849678068652) false).map Grid.toRows)
private def box27679_3_gram60_left : Option (Grid 12) := box27679_3_gram60_leftRows.map Grid.ofRows
private theorem box27679_3_gram60_left_eq : splitChild? row27679Orientation.signs box27679_3_gram56_right 0 0 3 4 (103849678068652) false = box27679_3_gram60_left := by decide +kernel

private def box27679_3_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram56_right 0 0 3 4 (103849678068652) true).map Grid.toRows)
private def box27679_3_gram60_right : Option (Grid 12) := box27679_3_gram60_rightRows.map Grid.ofRows
private theorem box27679_3_gram60_right_eq : splitChild? row27679Orientation.signs box27679_3_gram56_right 0 0 3 4 (103849678068652) true = box27679_3_gram60_right := by decide +kernel

private def box27679_3_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram60_left.bind (run row27679Orientation.signs 17 0x54838543548185baa8b7b781b19381939843b5439840b384b3649143804364315431))).map Grid.toRows)
private def box27679_3_gram61_run0 : Option (Grid 12) := box27679_3_gram61_run0Rows.map Grid.ofRows
private theorem box27679_3_gram61_run0_eq : (box27679_3_gram60_left.bind (run row27679Orientation.signs 17 0x54838543548185baa8b7b781b19381939843b5439840b384b3649143804364315431)) = box27679_3_gram61_run0 := by decide +kernel

private theorem box27679_3_gram61_run : box27679_3_gram60_left.bind (run row27679Orientation.signs 17 0x54838543548185baa8b7b781b19381939843b5439840b384b3649143804364315431) = box27679_3_gram61_run0 :=
  box27679_3_gram61_run0_eq

def box27679_3_gram61 : Tree 12 := .close 17 0x54838543548185baa8b7b781b19381939843b5439840b384b3649143804364315431
private theorem box27679_3_gram61_checked : box27679_3_gram61.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram60_left = true :=
  Tree.checkToFrom_close_eq box27679_3_gram61_run (by decide +kernel)

private def box27679_3_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram60_right.bind (run row27679Orientation.signs 32 0x7630762063b960a9b3a5a39573859583a6539843b643b54385436072706270515341a94085ba84a7a387b3a57385b584b384a35475837653a4538453604375815481a8718571a0515341a49085baa387a0877385a175b584a354705464538543758154815081a051805185ba5043b571957175a154a1a871a451a187a8b7b7818541a397b1848193984397419840b193914390438043734170414031))).map Grid.toRows)
private def box27679_3_gram62_run0 : Option (Grid 12) := box27679_3_gram62_run0Rows.map Grid.ofRows
private theorem box27679_3_gram62_run0_eq : (box27679_3_gram60_right.bind (run row27679Orientation.signs 32 0x7630762063b960a9b3a5a39573859583a6539843b643b54385436072706270515341a94085ba84a7a387b3a57385b584b384a35475837653a4538453604375815481a8718571a0515341a49085baa387a0877385a175b584a354705464538543758154815081a051805185ba5043b571957175a154a1a871a451a187a8b7b7818541a397b1848193984397419840b193914390438043734170414031)) = box27679_3_gram62_run0 := by decide +kernel

private def box27679_3_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram62_run0.bind (run row27679Orientation.signs 32 0x7630762063b960a9b3a5a39573859583a6539843b643b54385436072706270515341a94085ba84a7a387b3a57385b584b384a35475837653a4538453604375815481a8718571a0515341a49085baa387a0877385a175b584a3547054))).map Grid.toRows)
private def box27679_3_gram62_run32 : Option (Grid 12) := box27679_3_gram62_run32Rows.map Grid.ofRows
private theorem box27679_3_gram62_run32_eq : (box27679_3_gram62_run0.bind (run row27679Orientation.signs 32 0x7630762063b960a9b3a5a39573859583a6539843b643b54385436072706270515341a94085ba84a7a387b3a57385b584b384a35475837653a4538453604375815481a8718571a0515341a49085baa387a0877385a175b584a3547054)) = box27679_3_gram62_run32 := by decide +kernel

private def box27679_3_gram62_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram62_run32.bind (run row27679Orientation.signs 14 0x7630762063b960a9b3a5a39573859583a6539843b643b54385436072))).map Grid.toRows)
private def box27679_3_gram62_run64 : Option (Grid 12) := box27679_3_gram62_run64Rows.map Grid.ofRows
private theorem box27679_3_gram62_run64_eq : (box27679_3_gram62_run32.bind (run row27679Orientation.signs 14 0x7630762063b960a9b3a5a39573859583a6539843b643b54385436072)) = box27679_3_gram62_run64 := by decide +kernel

private theorem box27679_3_gram62_run : box27679_3_gram60_right.bind (run row27679Orientation.signs 78 0x7630762063b960a9b3a5a39573859583a6539843b643b54385436072706270515341a94085ba84a7a387b3a57385b584b384a35475837653a4538453604375815481a8718571a0515341a49085baa387a0877385a175b584a354705464538543758154815081a051805185ba5043b571957175a154a1a871a451a187a8b7b7818541a397b1848193984397419840b193914390438043734170414031) = box27679_3_gram62_run64 :=
  run_from_eq row27679Orientation.signs 32 46 0x7630762063b960a9b3a5a39573859583a6539843b643b54385436072706270515341a94085ba84a7a387b3a57385b584b384a35475837653a4538453604375815481a8718571a0515341a49085baa387a0877385a175b584a354705464538543758154815081a051805185ba5043b571957175a154a1a871a451a187a8b7b7818541a397b1848193984397419840b193914390438043734170414031 box27679_3_gram62_run0_eq (run_from_eq row27679Orientation.signs 32 14 0x7630762063b960a9b3a5a39573859583a6539843b643b54385436072706270515341a94085ba84a7a387b3a57385b584b384a35475837653a4538453604375815481a8718571a0515341a49085baa387a0877385a175b584a3547054 box27679_3_gram62_run32_eq (box27679_3_gram62_run64_eq))

def box27679_3_gram62 : Tree 12 := .close 78 0x7630762063b960a9b3a5a39573859583a6539843b643b54385436072706270515341a94085ba84a7a387b3a57385b584b384a35475837653a4538453604375815481a8718571a0515341a49085baa387a0877385a175b584a354705464538543758154815081a051805185ba5043b571957175a154a1a871a451a187a8b7b7818541a397b1848193984397419840b193914390438043734170414031
private theorem box27679_3_gram62_checked : box27679_3_gram62.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram60_right = true :=
  Tree.checkToFrom_close_eq box27679_3_gram62_run (by decide +kernel)

def box27679_3_gram60 : Tree 12 := .split 0 0x0 3 4 (103849678068652) box27679_3_gram61 box27679_3_gram62
private theorem box27679_3_gram60_checked : box27679_3_gram60.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram56_right = true :=
  Tree.checkToFrom_split_eq box27679_3_gram60_run box27679_3_gram60_left_eq box27679_3_gram60_right_eq box27679_3_gram61_checked box27679_3_gram62_checked

def box27679_3_gram56 : Tree 12 := .split 1 0xb384 1 7 (-80181485769810) box27679_3_gram57 box27679_3_gram60
private theorem box27679_3_gram56_checked : box27679_3_gram56.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram54_right = true :=
  Tree.checkToFrom_split_eq box27679_3_gram56_run box27679_3_gram56_left_eq box27679_3_gram56_right_eq box27679_3_gram57_checked box27679_3_gram60_checked

def box27679_3_gram54 : Tree 12 := .split 0 0x0 3 4 (83566488329134) box27679_3_gram55 box27679_3_gram56
private theorem box27679_3_gram54_checked : box27679_3_gram54.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram53_left = true :=
  Tree.checkToFrom_split_eq box27679_3_gram54_run box27679_3_gram54_left_eq box27679_3_gram54_right_eq box27679_3_gram55_checked box27679_3_gram56_checked

private theorem box27679_3_gram63_run : box27679_3_gram53_right.bind (run row27679Orientation.signs 0 0x0) = box27679_3_gram53_right :=
  run_from_zero row27679Orientation.signs 0 box27679_3_gram53_right

private def box27679_3_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram53_right 0 0 3 4 (83566488329134) false).map Grid.toRows)
private def box27679_3_gram63_left : Option (Grid 12) := box27679_3_gram63_leftRows.map Grid.ofRows
private theorem box27679_3_gram63_left_eq : splitChild? row27679Orientation.signs box27679_3_gram53_right 0 0 3 4 (83566488329134) false = box27679_3_gram63_left := by decide +kernel

private def box27679_3_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram53_right 0 0 3 4 (83566488329134) true).map Grid.toRows)
private def box27679_3_gram63_right : Option (Grid 12) := box27679_3_gram63_rightRows.map Grid.ofRows
private theorem box27679_3_gram63_right_eq : splitChild? row27679Orientation.signs box27679_3_gram53_right 0 0 3 4 (83566488329134) true = box27679_3_gram63_right := by decide +kernel

private def box27679_3_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram63_left.bind (run row27679Orientation.signs 7 0x319663b46194b384b64391436431))).map Grid.toRows)
private def box27679_3_gram64_run0 : Option (Grid 12) := box27679_3_gram64_run0Rows.map Grid.ofRows
private theorem box27679_3_gram64_run0_eq : (box27679_3_gram63_left.bind (run row27679Orientation.signs 7 0x319663b46194b384b64391436431)) = box27679_3_gram64_run0 := by decide +kernel

private theorem box27679_3_gram64_run : box27679_3_gram63_left.bind (run row27679Orientation.signs 7 0x319663b46194b384b64391436431) = box27679_3_gram64_run0 :=
  box27679_3_gram64_run0_eq

def box27679_3_gram64 : Tree 12 := .close 7 0x319663b46194b384b64391436431
private theorem box27679_3_gram64_checked : box27679_3_gram64.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram63_left = true :=
  Tree.checkToFrom_close_eq box27679_3_gram64_run (by decide +kernel)

private def box27679_3_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram63_right.bind (run row27679Orientation.signs 2 0xb3649143))).map Grid.toRows)
private def box27679_3_gram65_run0 : Option (Grid 12) := box27679_3_gram65_run0Rows.map Grid.ofRows
private theorem box27679_3_gram65_run0_eq : (box27679_3_gram63_right.bind (run row27679Orientation.signs 2 0xb3649143)) = box27679_3_gram65_run0 := by decide +kernel

private theorem box27679_3_gram65_run : box27679_3_gram63_right.bind (run row27679Orientation.signs 2 0xb3649143) = box27679_3_gram65_run0 :=
  box27679_3_gram65_run0_eq

private def box27679_3_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram65_run0 0 0 1 7 (-37946005361032) false).map Grid.toRows)
private def box27679_3_gram65_left : Option (Grid 12) := box27679_3_gram65_leftRows.map Grid.ofRows
private theorem box27679_3_gram65_left_eq : splitChild? row27679Orientation.signs box27679_3_gram65_run0 0 0 1 7 (-37946005361032) false = box27679_3_gram65_left := by decide +kernel

private def box27679_3_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram65_run0 0 0 1 7 (-37946005361032) true).map Grid.toRows)
private def box27679_3_gram65_right : Option (Grid 12) := box27679_3_gram65_rightRows.map Grid.ofRows
private theorem box27679_3_gram65_right_eq : splitChild? row27679Orientation.signs box27679_3_gram65_run0 0 0 1 7 (-37946005361032) true = box27679_3_gram65_right := by decide +kernel

private theorem box27679_3_gram66_run : box27679_3_gram65_left.bind (run row27679Orientation.signs 0 0x0) = box27679_3_gram65_left :=
  run_from_zero row27679Orientation.signs 0 box27679_3_gram65_left

private def box27679_3_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram65_left 0 0 3 4 (103849678068652) false).map Grid.toRows)
private def box27679_3_gram66_left : Option (Grid 12) := box27679_3_gram66_leftRows.map Grid.ofRows
private theorem box27679_3_gram66_left_eq : splitChild? row27679Orientation.signs box27679_3_gram65_left 0 0 3 4 (103849678068652) false = box27679_3_gram66_left := by decide +kernel

private def box27679_3_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram65_left 0 0 3 4 (103849678068652) true).map Grid.toRows)
private def box27679_3_gram66_right : Option (Grid 12) := box27679_3_gram66_rightRows.map Grid.ofRows
private theorem box27679_3_gram66_right_eq : splitChild? row27679Orientation.signs box27679_3_gram65_left 0 0 3 4 (103849678068652) true = box27679_3_gram66_right := by decide +kernel

private def box27679_3_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram66_left.bind (run row27679Orientation.signs 32 0x10636072768170816081805185ba86b963b9a8b76194b36464b381939843b643b5435043b7819840b740b194b384b084b36464935493b193b08391438043704164314031))).map Grid.toRows)
private def box27679_3_gram67_run0 : Option (Grid 12) := box27679_3_gram67_run0Rows.map Grid.ofRows
private theorem box27679_3_gram67_run0_eq : (box27679_3_gram66_left.bind (run row27679Orientation.signs 32 0x10636072768170816081805185ba86b963b9a8b76194b36464b381939843b643b5435043b7819840b740b194b384b084b36464935493b193b08391438043704164314031)) = box27679_3_gram67_run0 := by decide +kernel

private def box27679_3_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram67_run0.bind (run row27679Orientation.signs 2 0x10636072))).map Grid.toRows)
private def box27679_3_gram67_run32 : Option (Grid 12) := box27679_3_gram67_run32Rows.map Grid.ofRows
private theorem box27679_3_gram67_run32_eq : (box27679_3_gram67_run0.bind (run row27679Orientation.signs 2 0x10636072)) = box27679_3_gram67_run32 := by decide +kernel

private theorem box27679_3_gram67_run : box27679_3_gram66_left.bind (run row27679Orientation.signs 34 0x10636072768170816081805185ba86b963b9a8b76194b36464b381939843b643b5435043b7819840b740b194b384b084b36464935493b193b08391438043704164314031) = box27679_3_gram67_run32 :=
  run_from_eq row27679Orientation.signs 32 2 0x10636072768170816081805185ba86b963b9a8b76194b36464b381939843b643b5435043b7819840b740b194b384b084b36464935493b193b08391438043704164314031 box27679_3_gram67_run0_eq (box27679_3_gram67_run32_eq)

def box27679_3_gram67 : Tree 12 := .close 34 0x10636072768170816081805185ba86b963b9a8b76194b36464b381939843b643b5435043b7819840b740b194b384b084b36464935493b193b08391438043704164314031
private theorem box27679_3_gram67_checked : box27679_3_gram67.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram66_left = true :=
  Tree.checkToFrom_close_eq box27679_3_gram67_run (by decide +kernel)

private def box27679_3_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram66_right.bind (run row27679Orientation.signs 32 0x4063645360436072705153417653645375815481754185bab584854350435481a87185baa175b54375a15481a87185baa8b7a187b384b78184718541a8b781939843b543b7819840b740a175b384b184b084b193b08375639143804373414031))).map Grid.toRows)
private def box27679_3_gram68_run0 : Option (Grid 12) := box27679_3_gram68_run0Rows.map Grid.ofRows
private theorem box27679_3_gram68_run0_eq : (box27679_3_gram66_right.bind (run row27679Orientation.signs 32 0x4063645360436072705153417653645375815481754185bab584854350435481a87185baa175b54375a15481a87185baa8b7a187b384b78184718541a8b781939843b543b7819840b740a175b384b184b084b193b08375639143804373414031)) = box27679_3_gram68_run0 := by decide +kernel

private def box27679_3_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram68_run0.bind (run row27679Orientation.signs 16 0x4063645360436072705153417653645375815481754185bab584854350435481))).map Grid.toRows)
private def box27679_3_gram68_run32 : Option (Grid 12) := box27679_3_gram68_run32Rows.map Grid.ofRows
private theorem box27679_3_gram68_run32_eq : (box27679_3_gram68_run0.bind (run row27679Orientation.signs 16 0x4063645360436072705153417653645375815481754185bab584854350435481)) = box27679_3_gram68_run32 := by decide +kernel

private theorem box27679_3_gram68_run : box27679_3_gram66_right.bind (run row27679Orientation.signs 48 0x4063645360436072705153417653645375815481754185bab584854350435481a87185baa175b54375a15481a87185baa8b7a187b384b78184718541a8b781939843b543b7819840b740a175b384b184b084b193b08375639143804373414031) = box27679_3_gram68_run32 :=
  run_from_eq row27679Orientation.signs 32 16 0x4063645360436072705153417653645375815481754185bab584854350435481a87185baa175b54375a15481a87185baa8b7a187b384b78184718541a8b781939843b543b7819840b740a175b384b184b084b193b08375639143804373414031 box27679_3_gram68_run0_eq (box27679_3_gram68_run32_eq)

def box27679_3_gram68 : Tree 12 := .close 48 0x4063645360436072705153417653645375815481754185bab584854350435481a87185baa175b54375a15481a87185baa8b7a187b384b78184718541a8b781939843b543b7819840b740a175b384b184b084b193b08375639143804373414031
private theorem box27679_3_gram68_checked : box27679_3_gram68.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram66_right = true :=
  Tree.checkToFrom_close_eq box27679_3_gram68_run (by decide +kernel)

def box27679_3_gram66 : Tree 12 := .split 0 0x0 3 4 (103849678068652) box27679_3_gram67 box27679_3_gram68
private theorem box27679_3_gram66_checked : box27679_3_gram66.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram65_left = true :=
  Tree.checkToFrom_split_eq box27679_3_gram66_run box27679_3_gram66_left_eq box27679_3_gram66_right_eq box27679_3_gram67_checked box27679_3_gram68_checked

private def box27679_3_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram65_right.bind (run row27679Orientation.signs 32 0x6043607270624381703163b964857385b375817553847354865376536453b7817581548185bab1a573857581a871b571857185baa8b7a187a175a8b4b64375a1b781a471b541a187a8b4b184b1936043a4718471a187a8b4b384b174a1748174a471847154717341))).map Grid.toRows)
private def box27679_3_gram69_run0 : Option (Grid 12) := box27679_3_gram69_run0Rows.map Grid.ofRows
private theorem box27679_3_gram69_run0_eq : (box27679_3_gram65_right.bind (run row27679Orientation.signs 32 0x6043607270624381703163b964857385b375817553847354865376536453b7817581548185bab1a573857581a871b571857185baa8b7a187a175a8b4b64375a1b781a471b541a187a8b4b184b1936043a4718471a187a8b4b384b174a1748174a471847154717341)) = box27679_3_gram69_run0 := by decide +kernel

private def box27679_3_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram69_run0.bind (run row27679Orientation.signs 20 0x6043607270624381703163b964857385b375817553847354865376536453b7817581548185bab1a5))).map Grid.toRows)
private def box27679_3_gram69_run32 : Option (Grid 12) := box27679_3_gram69_run32Rows.map Grid.ofRows
private theorem box27679_3_gram69_run32_eq : (box27679_3_gram69_run0.bind (run row27679Orientation.signs 20 0x6043607270624381703163b964857385b375817553847354865376536453b7817581548185bab1a5)) = box27679_3_gram69_run32 := by decide +kernel

private theorem box27679_3_gram69_run : box27679_3_gram65_right.bind (run row27679Orientation.signs 52 0x6043607270624381703163b964857385b375817553847354865376536453b7817581548185bab1a573857581a871b571857185baa8b7a187a175a8b4b64375a1b781a471b541a187a8b4b184b1936043a4718471a187a8b4b384b174a1748174a471847154717341) = box27679_3_gram69_run32 :=
  run_from_eq row27679Orientation.signs 32 20 0x6043607270624381703163b964857385b375817553847354865376536453b7817581548185bab1a573857581a871b571857185baa8b7a187a175a8b4b64375a1b781a471b541a187a8b4b184b1936043a4718471a187a8b4b384b174a1748174a471847154717341 box27679_3_gram69_run0_eq (box27679_3_gram69_run32_eq)

def box27679_3_gram69 : Tree 12 := .close 52 0x6043607270624381703163b964857385b375817553847354865376536453b7817581548185bab1a573857581a871b571857185baa8b7a187a175a8b4b64375a1b781a471b541a187a8b4b184b1936043a4718471a187a8b4b384b174a1748174a471847154717341
private theorem box27679_3_gram69_checked : box27679_3_gram69.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram65_right = true :=
  Tree.checkToFrom_close_eq box27679_3_gram69_run (by decide +kernel)

def box27679_3_gram65 : Tree 12 := .split 2 0xb3649143 1 7 (-37946005361032) box27679_3_gram66 box27679_3_gram69
private theorem box27679_3_gram65_checked : box27679_3_gram65.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram63_right = true :=
  Tree.checkToFrom_split_eq box27679_3_gram65_run box27679_3_gram65_left_eq box27679_3_gram65_right_eq box27679_3_gram66_checked box27679_3_gram69_checked

def box27679_3_gram63 : Tree 12 := .split 0 0x0 3 4 (83566488329134) box27679_3_gram64 box27679_3_gram65
private theorem box27679_3_gram63_checked : box27679_3_gram63.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram53_right = true :=
  Tree.checkToFrom_split_eq box27679_3_gram63_run box27679_3_gram63_left_eq box27679_3_gram63_right_eq box27679_3_gram64_checked box27679_3_gram65_checked

def box27679_3_gram53 : Tree 12 := .split 3 0x549364315431 1 7 (-59063745565421) box27679_3_gram54 box27679_3_gram63
theorem box27679_3_gram53_checked : box27679_3_gram53.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram52_left = true :=
  Tree.checkToFrom_split_eq box27679_3_gram53_run box27679_3_gram53_left_eq box27679_3_gram53_right_eq box27679_3_gram54_checked box27679_3_gram63_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
