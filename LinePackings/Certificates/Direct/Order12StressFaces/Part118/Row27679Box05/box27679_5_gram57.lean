module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box05.Bounds

/-! # Gram checks for row 27679 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_5_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram56_left.bind (run row27679Orientation.signs 2 0x54935431))).map Grid.toRows)
private def box27679_5_gram57_run0 : Option (Grid 12) := box27679_5_gram57_run0Rows.map Grid.ofRows
private theorem box27679_5_gram57_run0_eq : (box27679_5_gram56_left.bind (run row27679Orientation.signs 2 0x54935431)) = box27679_5_gram57_run0 := by decide +kernel

private theorem box27679_5_gram57_run : box27679_5_gram56_left.bind (run row27679Orientation.signs 2 0x54935431) = box27679_5_gram57_run0 :=
  box27679_5_gram57_run0_eq

private def box27679_5_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram57_run0 0 0 1 7 (-59833064686869) false).map Grid.toRows)
private def box27679_5_gram57_left : Option (Grid 12) := box27679_5_gram57_leftRows.map Grid.ofRows
private theorem box27679_5_gram57_left_eq : splitChild? row27679Orientation.signs box27679_5_gram57_run0 0 0 1 7 (-59833064686869) false = box27679_5_gram57_left := by decide +kernel

private def box27679_5_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram57_run0 0 0 1 7 (-59833064686869) true).map Grid.toRows)
private def box27679_5_gram57_right : Option (Grid 12) := box27679_5_gram57_rightRows.map Grid.ofRows
private theorem box27679_5_gram57_right_eq : splitChild? row27679Orientation.signs box27679_5_gram57_run0 0 0 1 7 (-59833064686869) true = box27679_5_gram57_right := by decide +kernel

private theorem box27679_5_gram58_run : box27679_5_gram57_left.bind (run row27679Orientation.signs 0 0x0) = box27679_5_gram57_left :=
  run_from_zero row27679Orientation.signs 0 box27679_5_gram57_left

private def box27679_5_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram57_left 0 0 3 4 (84877869871878) false).map Grid.toRows)
private def box27679_5_gram58_left : Option (Grid 12) := box27679_5_gram58_leftRows.map Grid.ofRows
private theorem box27679_5_gram58_left_eq : splitChild? row27679Orientation.signs box27679_5_gram57_left 0 0 3 4 (84877869871878) false = box27679_5_gram58_left := by decide +kernel

private def box27679_5_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram57_left 0 0 3 4 (84877869871878) true).map Grid.toRows)
private def box27679_5_gram58_right : Option (Grid 12) := box27679_5_gram58_rightRows.map Grid.ofRows
private theorem box27679_5_gram58_right_eq : splitChild? row27679Orientation.signs box27679_5_gram57_left 0 0 3 4 (84877869871878) true = box27679_5_gram58_right := by decide +kernel

private def box27679_5_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram58_left.bind (run row27679Orientation.signs 7 0x319663b46194b384b64391436431))).map Grid.toRows)
private def box27679_5_gram59_run0 : Option (Grid 12) := box27679_5_gram59_run0Rows.map Grid.ofRows
private theorem box27679_5_gram59_run0_eq : (box27679_5_gram58_left.bind (run row27679Orientation.signs 7 0x319663b46194b384b64391436431)) = box27679_5_gram59_run0 := by decide +kernel

private theorem box27679_5_gram59_run : box27679_5_gram58_left.bind (run row27679Orientation.signs 7 0x319663b46194b384b64391436431) = box27679_5_gram59_run0 :=
  box27679_5_gram59_run0_eq

def box27679_5_gram59 : Tree 12 := .close 7 0x319663b46194b384b64391436431
private theorem box27679_5_gram59_checked : box27679_5_gram59.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram58_left = true :=
  Tree.checkToFrom_close_eq box27679_5_gram59_run (by decide +kernel)

private def box27679_5_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram58_right.bind (run row27679Orientation.signs 2 0xb3849143))).map Grid.toRows)
private def box27679_5_gram60_run0 : Option (Grid 12) := box27679_5_gram60_run0Rows.map Grid.ofRows
private theorem box27679_5_gram60_run0_eq : (box27679_5_gram58_right.bind (run row27679Orientation.signs 2 0xb3849143)) = box27679_5_gram60_run0 := by decide +kernel

private theorem box27679_5_gram60_run : box27679_5_gram58_right.bind (run row27679Orientation.signs 2 0xb3849143) = box27679_5_gram60_run0 :=
  box27679_5_gram60_run0_eq

private def box27679_5_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram60_run0 0 0 1 7 (-80257819911461) false).map Grid.toRows)
private def box27679_5_gram60_left : Option (Grid 12) := box27679_5_gram60_leftRows.map Grid.ofRows
private theorem box27679_5_gram60_left_eq : splitChild? row27679Orientation.signs box27679_5_gram60_run0 0 0 1 7 (-80257819911461) false = box27679_5_gram60_left := by decide +kernel

private def box27679_5_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram60_run0 0 0 1 7 (-80257819911461) true).map Grid.toRows)
private def box27679_5_gram60_right : Option (Grid 12) := box27679_5_gram60_rightRows.map Grid.ofRows
private theorem box27679_5_gram60_right_eq : splitChild? row27679Orientation.signs box27679_5_gram60_run0 0 0 1 7 (-80257819911461) true = box27679_5_gram60_right := by decide +kernel

private def box27679_5_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram60_left.bind (run row27679Orientation.signs 2 0x97417541))).map Grid.toRows)
private def box27679_5_gram61_run0 : Option (Grid 12) := box27679_5_gram61_run0Rows.map Grid.ofRows
private theorem box27679_5_gram61_run0_eq : (box27679_5_gram60_left.bind (run row27679Orientation.signs 2 0x97417541)) = box27679_5_gram61_run0 := by decide +kernel

private theorem box27679_5_gram61_run : box27679_5_gram60_left.bind (run row27679Orientation.signs 2 0x97417541) = box27679_5_gram61_run0 :=
  box27679_5_gram61_run0_eq

private def box27679_5_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram61_run0 0 0 3 4 (105065641323250) false).map Grid.toRows)
private def box27679_5_gram61_left : Option (Grid 12) := box27679_5_gram61_leftRows.map Grid.ofRows
private theorem box27679_5_gram61_left_eq : splitChild? row27679Orientation.signs box27679_5_gram61_run0 0 0 3 4 (105065641323250) false = box27679_5_gram61_left := by decide +kernel

private def box27679_5_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram61_run0 0 0 3 4 (105065641323250) true).map Grid.toRows)
private def box27679_5_gram61_right : Option (Grid 12) := box27679_5_gram61_rightRows.map Grid.ofRows
private theorem box27679_5_gram61_right_eq : splitChild? row27679Orientation.signs box27679_5_gram61_run0 0 0 3 4 (105065641323250) true = box27679_5_gram61_right := by decide +kernel

private def box27679_5_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram61_left.bind (run row27679Orientation.signs 23 0x71a5a174a453548185a7a387a35481939843a4715471a82198402130a397a1757563914380433271754173415431))).map Grid.toRows)
private def box27679_5_gram62_run0 : Option (Grid 12) := box27679_5_gram62_run0Rows.map Grid.ofRows
private theorem box27679_5_gram62_run0_eq : (box27679_5_gram61_left.bind (run row27679Orientation.signs 23 0x71a5a174a453548185a7a387a35481939843a4715471a82198402130a397a1757563914380433271754173415431)) = box27679_5_gram62_run0 := by decide +kernel

private theorem box27679_5_gram62_run : box27679_5_gram61_left.bind (run row27679Orientation.signs 23 0x71a5a174a453548185a7a387a35481939843a4715471a82198402130a397a1757563914380433271754173415431) = box27679_5_gram62_run0 :=
  box27679_5_gram62_run0_eq

def box27679_5_gram62 : Tree 12 := .close 23 0x71a5a174a453548185a7a387a35481939843a4715471a82198402130a397a1757563914380433271754173415431
private theorem box27679_5_gram62_checked : box27679_5_gram62.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram61_left = true :=
  Tree.checkToFrom_close_eq box27679_5_gram62_run (by decide +kernel)

private def box27679_5_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram61_right.bind (run row27679Orientation.signs 32 0x85baa8b7b781b571b18481939843b7818471819398438471b18481939843847181939843847181939843847181939843847181939843b5439840b740b084b193b08375639143804373414031))).map Grid.toRows)
private def box27679_5_gram63_run0 : Option (Grid 12) := box27679_5_gram63_run0Rows.map Grid.ofRows
private theorem box27679_5_gram63_run0_eq : (box27679_5_gram61_right.bind (run row27679Orientation.signs 32 0x85baa8b7b781b571b18481939843b7818471819398438471b18481939843847181939843847181939843847181939843847181939843b5439840b740b084b193b08375639143804373414031)) = box27679_5_gram63_run0 := by decide +kernel

private def box27679_5_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram63_run0.bind (run row27679Orientation.signs 6 0x85baa8b7b781b571b1848193))).map Grid.toRows)
private def box27679_5_gram63_run32 : Option (Grid 12) := box27679_5_gram63_run32Rows.map Grid.ofRows
private theorem box27679_5_gram63_run32_eq : (box27679_5_gram63_run0.bind (run row27679Orientation.signs 6 0x85baa8b7b781b571b1848193)) = box27679_5_gram63_run32 := by decide +kernel

private theorem box27679_5_gram63_run : box27679_5_gram61_right.bind (run row27679Orientation.signs 38 0x85baa8b7b781b571b18481939843b7818471819398438471b18481939843847181939843847181939843847181939843847181939843b5439840b740b084b193b08375639143804373414031) = box27679_5_gram63_run32 :=
  run_from_eq row27679Orientation.signs 32 6 0x85baa8b7b781b571b18481939843b7818471819398438471b18481939843847181939843847181939843847181939843847181939843b5439840b740b084b193b08375639143804373414031 box27679_5_gram63_run0_eq (box27679_5_gram63_run32_eq)

private def box27679_5_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram63_run32 0 0 1 7 (-90470197523757) false).map Grid.toRows)
private def box27679_5_gram63_left : Option (Grid 12) := box27679_5_gram63_leftRows.map Grid.ofRows
private theorem box27679_5_gram63_left_eq : splitChild? row27679Orientation.signs box27679_5_gram63_run32 0 0 1 7 (-90470197523757) false = box27679_5_gram63_left := by decide +kernel

private def box27679_5_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram63_run32 0 0 1 7 (-90470197523757) true).map Grid.toRows)
private def box27679_5_gram63_right : Option (Grid 12) := box27679_5_gram63_rightRows.map Grid.ofRows
private theorem box27679_5_gram63_right_eq : splitChild? row27679Orientation.signs box27679_5_gram63_run32 0 0 1 7 (-90470197523757) true = box27679_5_gram63_right := by decide +kernel

private def box27679_5_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram63_left.bind (run row27679Orientation.signs 16 0x71a5a174a4535481a471534185a7a397a387a175756384715471974175417341))).map Grid.toRows)
private def box27679_5_gram64_run0 : Option (Grid 12) := box27679_5_gram64_run0Rows.map Grid.ofRows
private theorem box27679_5_gram64_run0_eq : (box27679_5_gram63_left.bind (run row27679Orientation.signs 16 0x71a5a174a4535481a471534185a7a397a387a175756384715471974175417341)) = box27679_5_gram64_run0 := by decide +kernel

private theorem box27679_5_gram64_run : box27679_5_gram63_left.bind (run row27679Orientation.signs 16 0x71a5a174a4535481a471534185a7a397a387a175756384715471974175417341) = box27679_5_gram64_run0 :=
  box27679_5_gram64_run0_eq

def box27679_5_gram64 : Tree 12 := .close 16 0x71a5a174a4535481a471534185a7a397a387a175756384715471974175417341
private theorem box27679_5_gram64_checked : box27679_5_gram64.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram63_left = true :=
  Tree.checkToFrom_close_eq box27679_5_gram64_run (by decide +kernel)

private def box27679_5_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram63_right.bind (run row27679Orientation.signs 23 0x803181a771a5a17580437581a8518051854185baa8b7a187b58481937563984385435043b7815481847185417341))).map Grid.toRows)
private def box27679_5_gram65_run0 : Option (Grid 12) := box27679_5_gram65_run0Rows.map Grid.ofRows
private theorem box27679_5_gram65_run0_eq : (box27679_5_gram63_right.bind (run row27679Orientation.signs 23 0x803181a771a5a17580437581a8518051854185baa8b7a187b58481937563984385435043b7815481847185417341)) = box27679_5_gram65_run0 := by decide +kernel

private theorem box27679_5_gram65_run : box27679_5_gram63_right.bind (run row27679Orientation.signs 23 0x803181a771a5a17580437581a8518051854185baa8b7a187b58481937563984385435043b7815481847185417341) = box27679_5_gram65_run0 :=
  box27679_5_gram65_run0_eq

def box27679_5_gram65 : Tree 12 := .close 23 0x803181a771a5a17580437581a8518051854185baa8b7a187b58481937563984385435043b7815481847185417341
private theorem box27679_5_gram65_checked : box27679_5_gram65.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram63_right = true :=
  Tree.checkToFrom_close_eq box27679_5_gram65_run (by decide +kernel)

def box27679_5_gram63 : Tree 12 := .split 38 0x85baa8b7b781b571b18481939843b7818471819398438471b18481939843847181939843847181939843847181939843847181939843b5439840b740b084b193b08375639143804373414031 1 7 (-90470197523757) box27679_5_gram64 box27679_5_gram65
private theorem box27679_5_gram63_checked : box27679_5_gram63.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram61_right = true :=
  Tree.checkToFrom_split_eq box27679_5_gram63_run box27679_5_gram63_left_eq box27679_5_gram63_right_eq box27679_5_gram64_checked box27679_5_gram65_checked

def box27679_5_gram61 : Tree 12 := .split 2 0x97417541 3 4 (105065641323250) box27679_5_gram62 box27679_5_gram63
private theorem box27679_5_gram61_checked : box27679_5_gram61.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram60_left = true :=
  Tree.checkToFrom_split_eq box27679_5_gram61_run box27679_5_gram61_left_eq box27679_5_gram61_right_eq box27679_5_gram62_checked box27679_5_gram63_checked

private theorem box27679_5_gram66_run : box27679_5_gram60_right.bind (run row27679Orientation.signs 0 0x0) = box27679_5_gram60_right :=
  run_from_zero row27679Orientation.signs 0 box27679_5_gram60_right

private def box27679_5_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram60_right 0 0 3 4 (105065641323250) false).map Grid.toRows)
private def box27679_5_gram66_left : Option (Grid 12) := box27679_5_gram66_leftRows.map Grid.ofRows
private theorem box27679_5_gram66_left_eq : splitChild? row27679Orientation.signs box27679_5_gram60_right 0 0 3 4 (105065641323250) false = box27679_5_gram66_left := by decide +kernel

private def box27679_5_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram60_right 0 0 3 4 (105065641323250) true).map Grid.toRows)
private def box27679_5_gram66_right : Option (Grid 12) := box27679_5_gram66_rightRows.map Grid.ofRows
private theorem box27679_5_gram66_right_eq : splitChild? row27679Orientation.signs box27679_5_gram60_right 0 0 3 4 (105065641323250) true = box27679_5_gram66_right := by decide +kernel

private def box27679_5_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram66_left.bind (run row27679Orientation.signs 32 0x7385538473547583548385437581548185baa8b77563b78163b9b36464b3b19381939843b643b54385439840b384b36454939143804385417541734164315431))).map Grid.toRows)
private def box27679_5_gram67_run0 : Option (Grid 12) := box27679_5_gram67_run0Rows.map Grid.ofRows
private theorem box27679_5_gram67_run0_eq : (box27679_5_gram66_left.bind (run row27679Orientation.signs 32 0x7385538473547583548385437581548185baa8b77563b78163b9b36464b3b19381939843b643b54385439840b384b36454939143804385417541734164315431)) = box27679_5_gram67_run0 := by decide +kernel

private theorem box27679_5_gram67_run : box27679_5_gram66_left.bind (run row27679Orientation.signs 32 0x7385538473547583548385437581548185baa8b77563b78163b9b36464b3b19381939843b643b54385439840b384b36454939143804385417541734164315431) = box27679_5_gram67_run0 :=
  box27679_5_gram67_run0_eq

def box27679_5_gram67 : Tree 12 := .close 32 0x7385538473547583548385437581548185baa8b77563b78163b9b36464b3b19381939843b643b54385439840b384b36454939143804385417541734164315431
private theorem box27679_5_gram67_checked : box27679_5_gram67.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram66_left = true :=
  Tree.checkToFrom_close_eq box27679_5_gram67_run (by decide +kernel)

private def box27679_5_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram66_right.bind (run row27679Orientation.signs 32 0x85baa3877385a175819364539843758154815081a8718571a05185ba84a7a187a175b584819398438043758154815081a8715341a49085ba84a78571a451a051a490a175b5848543758154815081a051754185bab58485435481508185bab5848543548185ba50435481b57185baa18775a1a871a187b571a8b7b7818541b18481939843b5439840b384b1936193756391439043804373414031))).map Grid.toRows)
private def box27679_5_gram68_run0 : Option (Grid 12) := box27679_5_gram68_run0Rows.map Grid.ofRows
private theorem box27679_5_gram68_run0_eq : (box27679_5_gram66_right.bind (run row27679Orientation.signs 32 0x85baa3877385a175819364539843758154815081a8718571a05185ba84a7a187a175b584819398438043758154815081a8715341a49085ba84a78571a451a051a490a175b5848543758154815081a051754185bab58485435481508185bab5848543548185ba50435481b57185baa18775a1a871a187b571a8b7b7818541b18481939843b5439840b384b1936193756391439043804373414031)) = box27679_5_gram68_run0 := by decide +kernel

private def box27679_5_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram68_run0.bind (run row27679Orientation.signs 32 0x85baa3877385a175819364539843758154815081a8718571a05185ba84a7a187a175b584819398438043758154815081a8715341a49085ba84a78571a451a051a490a175b5848543758154815081a051754185bab58485435481))).map Grid.toRows)
private def box27679_5_gram68_run32 : Option (Grid 12) := box27679_5_gram68_run32Rows.map Grid.ofRows
private theorem box27679_5_gram68_run32_eq : (box27679_5_gram68_run0.bind (run row27679Orientation.signs 32 0x85baa3877385a175819364539843758154815081a8718571a05185ba84a7a187a175b584819398438043758154815081a8715341a49085ba84a78571a451a051a490a175b5848543758154815081a051754185bab58485435481)) = box27679_5_gram68_run32 := by decide +kernel

private def box27679_5_gram68_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram68_run32.bind (run row27679Orientation.signs 13 0x85baa3877385a175819364539843758154815081a8718571a051))).map Grid.toRows)
private def box27679_5_gram68_run64 : Option (Grid 12) := box27679_5_gram68_run64Rows.map Grid.ofRows
private theorem box27679_5_gram68_run64_eq : (box27679_5_gram68_run32.bind (run row27679Orientation.signs 13 0x85baa3877385a175819364539843758154815081a8718571a051)) = box27679_5_gram68_run64 := by decide +kernel

private theorem box27679_5_gram68_run : box27679_5_gram66_right.bind (run row27679Orientation.signs 77 0x85baa3877385a175819364539843758154815081a8718571a05185ba84a7a187a175b584819398438043758154815081a8715341a49085ba84a78571a451a051a490a175b5848543758154815081a051754185bab58485435481508185bab5848543548185ba50435481b57185baa18775a1a871a187b571a8b7b7818541b18481939843b5439840b384b1936193756391439043804373414031) = box27679_5_gram68_run64 :=
  run_from_eq row27679Orientation.signs 32 45 0x85baa3877385a175819364539843758154815081a8718571a05185ba84a7a187a175b584819398438043758154815081a8715341a49085ba84a78571a451a051a490a175b5848543758154815081a051754185bab58485435481508185bab5848543548185ba50435481b57185baa18775a1a871a187b571a8b7b7818541b18481939843b5439840b384b1936193756391439043804373414031 box27679_5_gram68_run0_eq (run_from_eq row27679Orientation.signs 32 13 0x85baa3877385a175819364539843758154815081a8718571a05185ba84a7a187a175b584819398438043758154815081a8715341a49085ba84a78571a451a051a490a175b5848543758154815081a051754185bab58485435481 box27679_5_gram68_run32_eq (box27679_5_gram68_run64_eq))

private def box27679_5_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram68_run64 0 0 1 7 (-70045442299165) false).map Grid.toRows)
private def box27679_5_gram68_left : Option (Grid 12) := box27679_5_gram68_leftRows.map Grid.ofRows
private theorem box27679_5_gram68_left_eq : splitChild? row27679Orientation.signs box27679_5_gram68_run64 0 0 1 7 (-70045442299165) false = box27679_5_gram68_left := by decide +kernel

private def box27679_5_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram68_run64 0 0 1 7 (-70045442299165) true).map Grid.toRows)
private def box27679_5_gram68_right : Option (Grid 12) := box27679_5_gram68_rightRows.map Grid.ofRows
private theorem box27679_5_gram68_right_eq : splitChild? row27679Orientation.signs box27679_5_gram68_run64 0 0 1 7 (-70045442299165) true = box27679_5_gram68_right := by decide +kernel

private def box27679_5_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram68_left.bind (run row27679Orientation.signs 14 0x73a57385a354a471547185a7a3877385a17575838571754173415341))).map Grid.toRows)
private def box27679_5_gram69_run0 : Option (Grid 12) := box27679_5_gram69_run0Rows.map Grid.ofRows
private theorem box27679_5_gram69_run0_eq : (box27679_5_gram68_left.bind (run row27679Orientation.signs 14 0x73a57385a354a471547185a7a3877385a17575838571754173415341)) = box27679_5_gram69_run0 := by decide +kernel

private theorem box27679_5_gram69_run : box27679_5_gram68_left.bind (run row27679Orientation.signs 14 0x73a57385a354a471547185a7a3877385a17575838571754173415341) = box27679_5_gram69_run0 :=
  box27679_5_gram69_run0_eq

def box27679_5_gram69 : Tree 12 := .close 14 0x73a57385a354a471547185a7a3877385a17575838571754173415341
private theorem box27679_5_gram69_checked : box27679_5_gram69.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram68_left = true :=
  Tree.checkToFrom_close_eq box27679_5_gram69_run (by decide +kernel)

private def box27679_5_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram68_right.bind (run row27679Orientation.signs 32 0x613063b9b3a5a3956175b38495a3b68375836083867376538453607276327581a3718051705153413270a94085ba86b9a387a087b3a57385a175b584a354985386537653b64375815481a87195718571a4517051974173415341a490))).map Grid.toRows)
private def box27679_5_gram70_run0 : Option (Grid 12) := box27679_5_gram70_run0Rows.map Grid.ofRows
private theorem box27679_5_gram70_run0_eq : (box27679_5_gram68_right.bind (run row27679Orientation.signs 32 0x613063b9b3a5a3956175b38495a3b68375836083867376538453607276327581a3718051705153413270a94085ba86b9a387a087b3a57385a175b584a354985386537653b64375815481a87195718571a4517051974173415341a490)) = box27679_5_gram70_run0 := by decide +kernel

private def box27679_5_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram70_run0.bind (run row27679Orientation.signs 14 0x613063b9b3a5a3956175b38495a3b683758360838673765384536072))).map Grid.toRows)
private def box27679_5_gram70_run32 : Option (Grid 12) := box27679_5_gram70_run32Rows.map Grid.ofRows
private theorem box27679_5_gram70_run32_eq : (box27679_5_gram70_run0.bind (run row27679Orientation.signs 14 0x613063b9b3a5a3956175b38495a3b683758360838673765384536072)) = box27679_5_gram70_run32 := by decide +kernel

private theorem box27679_5_gram70_run : box27679_5_gram68_right.bind (run row27679Orientation.signs 46 0x613063b9b3a5a3956175b38495a3b68375836083867376538453607276327581a3718051705153413270a94085ba86b9a387a087b3a57385a175b584a354985386537653b64375815481a87195718571a4517051974173415341a490) = box27679_5_gram70_run32 :=
  run_from_eq row27679Orientation.signs 32 14 0x613063b9b3a5a3956175b38495a3b68375836083867376538453607276327581a3718051705153413270a94085ba86b9a387a087b3a57385a175b584a354985386537653b64375815481a87195718571a4517051974173415341a490 box27679_5_gram70_run0_eq (box27679_5_gram70_run32_eq)

def box27679_5_gram70 : Tree 12 := .close 46 0x613063b9b3a5a3956175b38495a3b68375836083867376538453607276327581a3718051705153413270a94085ba86b9a387a087b3a57385a175b584a354985386537653b64375815481a87195718571a4517051974173415341a490
private theorem box27679_5_gram70_checked : box27679_5_gram70.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram68_right = true :=
  Tree.checkToFrom_close_eq box27679_5_gram70_run (by decide +kernel)

def box27679_5_gram68 : Tree 12 := .split 77 0x85baa3877385a175819364539843758154815081a8718571a05185ba84a7a187a175b584819398438043758154815081a8715341a49085ba84a78571a451a051a490a175b5848543758154815081a051754185bab58485435481508185bab5848543548185ba50435481b57185baa18775a1a871a187b571a8b7b7818541b18481939843b5439840b384b1936193756391439043804373414031 1 7 (-70045442299165) box27679_5_gram69 box27679_5_gram70
private theorem box27679_5_gram68_checked : box27679_5_gram68.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram66_right = true :=
  Tree.checkToFrom_split_eq box27679_5_gram68_run box27679_5_gram68_left_eq box27679_5_gram68_right_eq box27679_5_gram69_checked box27679_5_gram70_checked

def box27679_5_gram66 : Tree 12 := .split 0 0x0 3 4 (105065641323250) box27679_5_gram67 box27679_5_gram68
private theorem box27679_5_gram66_checked : box27679_5_gram66.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram60_right = true :=
  Tree.checkToFrom_split_eq box27679_5_gram66_run box27679_5_gram66_left_eq box27679_5_gram66_right_eq box27679_5_gram67_checked box27679_5_gram68_checked

def box27679_5_gram60 : Tree 12 := .split 2 0xb3849143 1 7 (-80257819911461) box27679_5_gram61 box27679_5_gram66
private theorem box27679_5_gram60_checked : box27679_5_gram60.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram58_right = true :=
  Tree.checkToFrom_split_eq box27679_5_gram60_run box27679_5_gram60_left_eq box27679_5_gram60_right_eq box27679_5_gram61_checked box27679_5_gram66_checked

def box27679_5_gram58 : Tree 12 := .split 0 0x0 3 4 (84877869871878) box27679_5_gram59 box27679_5_gram60
private theorem box27679_5_gram58_checked : box27679_5_gram58.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram57_left = true :=
  Tree.checkToFrom_split_eq box27679_5_gram58_run box27679_5_gram58_left_eq box27679_5_gram58_right_eq box27679_5_gram59_checked box27679_5_gram60_checked

private theorem box27679_5_gram71_run : box27679_5_gram57_right.bind (run row27679Orientation.signs 0 0x0) = box27679_5_gram57_right :=
  run_from_zero row27679Orientation.signs 0 box27679_5_gram57_right

private def box27679_5_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram57_right 0 0 3 4 (84877869871878) false).map Grid.toRows)
private def box27679_5_gram71_left : Option (Grid 12) := box27679_5_gram71_leftRows.map Grid.ofRows
private theorem box27679_5_gram71_left_eq : splitChild? row27679Orientation.signs box27679_5_gram57_right 0 0 3 4 (84877869871878) false = box27679_5_gram71_left := by decide +kernel

private def box27679_5_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram57_right 0 0 3 4 (84877869871878) true).map Grid.toRows)
private def box27679_5_gram71_right : Option (Grid 12) := box27679_5_gram71_rightRows.map Grid.ofRows
private theorem box27679_5_gram71_right_eq : splitChild? row27679Orientation.signs box27679_5_gram57_right 0 0 3 4 (84877869871878) true = box27679_5_gram71_right := by decide +kernel

private def box27679_5_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram71_left.bind (run row27679Orientation.signs 7 0x319663b46194b384b64391436431))).map Grid.toRows)
private def box27679_5_gram72_run0 : Option (Grid 12) := box27679_5_gram72_run0Rows.map Grid.ofRows
private theorem box27679_5_gram72_run0_eq : (box27679_5_gram71_left.bind (run row27679Orientation.signs 7 0x319663b46194b384b64391436431)) = box27679_5_gram72_run0 := by decide +kernel

private theorem box27679_5_gram72_run : box27679_5_gram71_left.bind (run row27679Orientation.signs 7 0x319663b46194b384b64391436431) = box27679_5_gram72_run0 :=
  box27679_5_gram72_run0_eq

def box27679_5_gram72 : Tree 12 := .close 7 0x319663b46194b384b64391436431
private theorem box27679_5_gram72_checked : box27679_5_gram72.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram71_left = true :=
  Tree.checkToFrom_close_eq box27679_5_gram72_run (by decide +kernel)

private def box27679_5_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram71_right.bind (run row27679Orientation.signs 2 0xb3849143))).map Grid.toRows)
private def box27679_5_gram73_run0 : Option (Grid 12) := box27679_5_gram73_run0Rows.map Grid.ofRows
private theorem box27679_5_gram73_run0_eq : (box27679_5_gram71_right.bind (run row27679Orientation.signs 2 0xb3849143)) = box27679_5_gram73_run0 := by decide +kernel

private theorem box27679_5_gram73_run : box27679_5_gram71_right.bind (run row27679Orientation.signs 2 0xb3849143) = box27679_5_gram73_run0 :=
  box27679_5_gram73_run0_eq

private def box27679_5_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram73_run0 0 0 1 7 (-39408309462278) false).map Grid.toRows)
private def box27679_5_gram73_left : Option (Grid 12) := box27679_5_gram73_leftRows.map Grid.ofRows
private theorem box27679_5_gram73_left_eq : splitChild? row27679Orientation.signs box27679_5_gram73_run0 0 0 1 7 (-39408309462278) false = box27679_5_gram73_left := by decide +kernel

private def box27679_5_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram73_run0 0 0 1 7 (-39408309462278) true).map Grid.toRows)
private def box27679_5_gram73_right : Option (Grid 12) := box27679_5_gram73_rightRows.map Grid.ofRows
private theorem box27679_5_gram73_right_eq : splitChild? row27679Orientation.signs box27679_5_gram73_run0 0 0 1 7 (-39408309462278) true = box27679_5_gram73_right := by decide +kernel

private theorem box27679_5_gram74_run : box27679_5_gram73_left.bind (run row27679Orientation.signs 0 0x0) = box27679_5_gram73_left :=
  run_from_zero row27679Orientation.signs 0 box27679_5_gram73_left

private def box27679_5_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram73_left 0 0 3 4 (105065641323250) false).map Grid.toRows)
private def box27679_5_gram74_left : Option (Grid 12) := box27679_5_gram74_leftRows.map Grid.ofRows
private theorem box27679_5_gram74_left_eq : splitChild? row27679Orientation.signs box27679_5_gram73_left 0 0 3 4 (105065641323250) false = box27679_5_gram74_left := by decide +kernel

private def box27679_5_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram73_left 0 0 3 4 (105065641323250) true).map Grid.toRows)
private def box27679_5_gram74_right : Option (Grid 12) := box27679_5_gram74_rightRows.map Grid.ofRows
private theorem box27679_5_gram74_right_eq : splitChild? row27679Orientation.signs box27679_5_gram73_left 0 0 3 4 (105065641323250) true = box27679_5_gram74_right := by decide +kernel

private def box27679_5_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram74_left.bind (run row27679Orientation.signs 20 0x76207610607270627681608186b9619464b381939843b6439840b384b36491438043704164314031))).map Grid.toRows)
private def box27679_5_gram75_run0 : Option (Grid 12) := box27679_5_gram75_run0Rows.map Grid.ofRows
private theorem box27679_5_gram75_run0_eq : (box27679_5_gram74_left.bind (run row27679Orientation.signs 20 0x76207610607270627681608186b9619464b381939843b6439840b384b36491438043704164314031)) = box27679_5_gram75_run0 := by decide +kernel

private theorem box27679_5_gram75_run : box27679_5_gram74_left.bind (run row27679Orientation.signs 20 0x76207610607270627681608186b9619464b381939843b6439840b384b36491438043704164314031) = box27679_5_gram75_run0 :=
  box27679_5_gram75_run0_eq

def box27679_5_gram75 : Tree 12 := .close 20 0x76207610607270627681608186b9619464b381939843b6439840b384b36491438043704164314031
private theorem box27679_5_gram75_checked : box27679_5_gram75.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram74_left = true :=
  Tree.checkToFrom_close_eq box27679_5_gram75_run (by decide +kernel)

private def box27679_5_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram74_right.bind (run row27679Orientation.signs 32 0x406364536043607254817051534185baa8b784a776536453b781758154815341a49085ba7385b175b78175815481a871b5718571a471a05185bab1a5a175504375a15481a871b57185baa17575a1b571a187a175b54375a1a8b7a187b184b781a8b781939843b7819840b740a175b184b084b193b0837563914390438043734170414031))).map Grid.toRows)
private def box27679_5_gram76_run0 : Option (Grid 12) := box27679_5_gram76_run0Rows.map Grid.ofRows
private theorem box27679_5_gram76_run0_eq : (box27679_5_gram74_right.bind (run row27679Orientation.signs 32 0x406364536043607254817051534185baa8b784a776536453b781758154815341a49085ba7385b175b78175815481a871b5718571a471a05185bab1a5a175504375a15481a871b57185baa17575a1b571a187a175b54375a1a8b7a187b184b781a8b781939843b7819840b740a175b184b084b193b0837563914390438043734170414031)) = box27679_5_gram76_run0 := by decide +kernel

private def box27679_5_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram76_run0.bind (run row27679Orientation.signs 32 0x406364536043607254817051534185baa8b784a776536453b781758154815341a49085ba7385b175b78175815481a871b5718571a471a05185bab1a5a175504375a15481))).map Grid.toRows)
private def box27679_5_gram76_run32 : Option (Grid 12) := box27679_5_gram76_run32Rows.map Grid.ofRows
private theorem box27679_5_gram76_run32_eq : (box27679_5_gram76_run0.bind (run row27679Orientation.signs 32 0x406364536043607254817051534185baa8b784a776536453b781758154815341a49085ba7385b175b78175815481a871b5718571a471a05185bab1a5a175504375a15481)) = box27679_5_gram76_run32 := by decide +kernel

private def box27679_5_gram76_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram76_run32.bind (run row27679Orientation.signs 2 0x40636453))).map Grid.toRows)
private def box27679_5_gram76_run64 : Option (Grid 12) := box27679_5_gram76_run64Rows.map Grid.ofRows
private theorem box27679_5_gram76_run64_eq : (box27679_5_gram76_run32.bind (run row27679Orientation.signs 2 0x40636453)) = box27679_5_gram76_run64 := by decide +kernel

private theorem box27679_5_gram76_run : box27679_5_gram74_right.bind (run row27679Orientation.signs 66 0x406364536043607254817051534185baa8b784a776536453b781758154815341a49085ba7385b175b78175815481a871b5718571a471a05185bab1a5a175504375a15481a871b57185baa17575a1b571a187a175b54375a1a8b7a187b184b781a8b781939843b7819840b740a175b184b084b193b0837563914390438043734170414031) = box27679_5_gram76_run64 :=
  run_from_eq row27679Orientation.signs 32 34 0x406364536043607254817051534185baa8b784a776536453b781758154815341a49085ba7385b175b78175815481a871b5718571a471a05185bab1a5a175504375a15481a871b57185baa17575a1b571a187a175b54375a1a8b7a187b184b781a8b781939843b7819840b740a175b184b084b193b0837563914390438043734170414031 box27679_5_gram76_run0_eq (run_from_eq row27679Orientation.signs 32 2 0x406364536043607254817051534185baa8b784a776536453b781758154815341a49085ba7385b175b78175815481a871b5718571a471a05185bab1a5a175504375a15481 box27679_5_gram76_run32_eq (box27679_5_gram76_run64_eq))

def box27679_5_gram76 : Tree 12 := .close 66 0x406364536043607254817051534185baa8b784a776536453b781758154815341a49085ba7385b175b78175815481a871b5718571a471a05185bab1a5a175504375a15481a871b57185baa17575a1b571a187a175b54375a1a8b7a187b184b781a8b781939843b7819840b740a175b184b084b193b0837563914390438043734170414031
private theorem box27679_5_gram76_checked : box27679_5_gram76.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram74_right = true :=
  Tree.checkToFrom_close_eq box27679_5_gram76_run (by decide +kernel)

def box27679_5_gram74 : Tree 12 := .split 0 0x0 3 4 (105065641323250) box27679_5_gram75 box27679_5_gram76
private theorem box27679_5_gram74_checked : box27679_5_gram74.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram73_left = true :=
  Tree.checkToFrom_split_eq box27679_5_gram74_run box27679_5_gram74_left_eq box27679_5_gram74_right_eq box27679_5_gram75_checked box27679_5_gram76_checked

private def box27679_5_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram73_right.bind (run row27679Orientation.signs 32 0x706270515031765360435043548153716485738586537581857185baa871b571b1a7a187a17575a1b781a871a187a8b4b184b193a4718471a187a8b4b384b174a1748174a47184715471))).map Grid.toRows)
private def box27679_5_gram77_run0 : Option (Grid 12) := box27679_5_gram77_run0Rows.map Grid.ofRows
private theorem box27679_5_gram77_run0_eq : (box27679_5_gram73_right.bind (run row27679Orientation.signs 32 0x706270515031765360435043548153716485738586537581857185baa871b571b1a7a187a17575a1b781a871a187a8b4b184b193a4718471a187a8b4b384b174a1748174a47184715471)) = box27679_5_gram77_run0 := by decide +kernel

private def box27679_5_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram77_run0.bind (run row27679Orientation.signs 5 0x70627051503176536043))).map Grid.toRows)
private def box27679_5_gram77_run32 : Option (Grid 12) := box27679_5_gram77_run32Rows.map Grid.ofRows
private theorem box27679_5_gram77_run32_eq : (box27679_5_gram77_run0.bind (run row27679Orientation.signs 5 0x70627051503176536043)) = box27679_5_gram77_run32 := by decide +kernel

private theorem box27679_5_gram77_run : box27679_5_gram73_right.bind (run row27679Orientation.signs 37 0x706270515031765360435043548153716485738586537581857185baa871b571b1a7a187a17575a1b781a871a187a8b4b184b193a4718471a187a8b4b384b174a1748174a47184715471) = box27679_5_gram77_run32 :=
  run_from_eq row27679Orientation.signs 32 5 0x706270515031765360435043548153716485738586537581857185baa871b571b1a7a187a17575a1b781a871a187a8b4b184b193a4718471a187a8b4b384b174a1748174a47184715471 box27679_5_gram77_run0_eq (box27679_5_gram77_run32_eq)

def box27679_5_gram77 : Tree 12 := .close 37 0x706270515031765360435043548153716485738586537581857185baa871b571b1a7a187a17575a1b781a871a187a8b4b184b193a4718471a187a8b4b384b174a1748174a47184715471
private theorem box27679_5_gram77_checked : box27679_5_gram77.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram73_right = true :=
  Tree.checkToFrom_close_eq box27679_5_gram77_run (by decide +kernel)

def box27679_5_gram73 : Tree 12 := .split 2 0xb3849143 1 7 (-39408309462278) box27679_5_gram74 box27679_5_gram77
private theorem box27679_5_gram73_checked : box27679_5_gram73.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram71_right = true :=
  Tree.checkToFrom_split_eq box27679_5_gram73_run box27679_5_gram73_left_eq box27679_5_gram73_right_eq box27679_5_gram74_checked box27679_5_gram77_checked

def box27679_5_gram71 : Tree 12 := .split 0 0x0 3 4 (84877869871878) box27679_5_gram72 box27679_5_gram73
private theorem box27679_5_gram71_checked : box27679_5_gram71.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram57_right = true :=
  Tree.checkToFrom_split_eq box27679_5_gram71_run box27679_5_gram71_left_eq box27679_5_gram71_right_eq box27679_5_gram72_checked box27679_5_gram73_checked

def box27679_5_gram57 : Tree 12 := .split 2 0x54935431 1 7 (-59833064686869) box27679_5_gram58 box27679_5_gram71
theorem box27679_5_gram57_checked : box27679_5_gram57.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram56_left = true :=
  Tree.checkToFrom_split_eq box27679_5_gram57_run box27679_5_gram57_left_eq box27679_5_gram57_right_eq box27679_5_gram58_checked box27679_5_gram71_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
