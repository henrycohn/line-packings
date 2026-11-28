module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_14_gram1187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1143_right.bind (run row17503Orientation.signs 4 0x903191a8a0818431))).map Grid.toRows)
private def box17503_14_gram1187_run0 : Option (Grid 11) := box17503_14_gram1187_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1187_run0_eq : (box17503_14_gram1143_right.bind (run row17503Orientation.signs 4 0x903191a8a0818431)) = box17503_14_gram1187_run0 := by decide +kernel

private theorem box17503_14_gram1187_run : box17503_14_gram1143_right.bind (run row17503Orientation.signs 4 0x903191a8a0818431) = box17503_14_gram1187_run0 :=
  box17503_14_gram1187_run0_eq

private def box17503_14_gram1187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1187_run0 0 0 1 10 (114367572421611) false).map Grid.toRows)
private def box17503_14_gram1187_left : Option (Grid 11) := box17503_14_gram1187_leftRows.map Grid.ofRows
private theorem box17503_14_gram1187_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1187_run0 0 0 1 10 (114367572421611) false = box17503_14_gram1187_left := by decide +kernel

private def box17503_14_gram1187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1187_run0 0 0 1 10 (114367572421611) true).map Grid.toRows)
private def box17503_14_gram1187_right : Option (Grid 11) := box17503_14_gram1187_rightRows.map Grid.ofRows
private theorem box17503_14_gram1187_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1187_run0 0 0 1 10 (114367572421611) true = box17503_14_gram1187_right := by decide +kernel

private def box17503_14_gram1188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1187_left.bind (run row17503Orientation.signs 5 0xa04140314381a31084a1))).map Grid.toRows)
private def box17503_14_gram1188_run0 : Option (Grid 11) := box17503_14_gram1188_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1188_run0_eq : (box17503_14_gram1187_left.bind (run row17503Orientation.signs 5 0xa04140314381a31084a1)) = box17503_14_gram1188_run0 := by decide +kernel

private theorem box17503_14_gram1188_run : box17503_14_gram1187_left.bind (run row17503Orientation.signs 5 0xa04140314381a31084a1) = box17503_14_gram1188_run0 :=
  box17503_14_gram1188_run0_eq

private def box17503_14_gram1188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1188_run0 0 0 8 10 (-114367572421611) false).map Grid.toRows)
private def box17503_14_gram1188_left : Option (Grid 11) := box17503_14_gram1188_leftRows.map Grid.ofRows
private theorem box17503_14_gram1188_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1188_run0 0 0 8 10 (-114367572421611) false = box17503_14_gram1188_left := by decide +kernel

private def box17503_14_gram1188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1188_run0 0 0 8 10 (-114367572421611) true).map Grid.toRows)
private def box17503_14_gram1188_right : Option (Grid 11) := box17503_14_gram1188_rightRows.map Grid.ofRows
private theorem box17503_14_gram1188_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1188_run0 0 0 8 10 (-114367572421611) true = box17503_14_gram1188_right := by decide +kernel

private def box17503_14_gram1189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1188_left.bind (run row17503Orientation.signs 8 0x95a87483954354a193814381a94153a891a851a887a184a1))).map Grid.toRows)
private def box17503_14_gram1189_run0 : Option (Grid 11) := box17503_14_gram1189_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1189_run0_eq : (box17503_14_gram1188_left.bind (run row17503Orientation.signs 8 0x95a87483954354a193814381a94153a891a851a887a184a1)) = box17503_14_gram1189_run0 := by decide +kernel

private def box17503_14_gram1189_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1189_run0.bind (run row17503Orientation.signs 4 0x95a87483954354a1))).map Grid.toRows)
private def box17503_14_gram1189_run8 : Option (Grid 11) := box17503_14_gram1189_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1189_run8_eq : (box17503_14_gram1189_run0.bind (run row17503Orientation.signs 4 0x95a87483954354a1)) = box17503_14_gram1189_run8 := by decide +kernel

private theorem box17503_14_gram1189_run : box17503_14_gram1188_left.bind (run row17503Orientation.signs 12 0x95a87483954354a193814381a94153a891a851a887a184a1) = box17503_14_gram1189_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x95a87483954354a193814381a94153a891a851a887a184a1 box17503_14_gram1189_run0_eq (box17503_14_gram1189_run8_eq)

private def box17503_14_gram1189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1189_run8 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram1189_left : Option (Grid 11) := box17503_14_gram1189_leftRows.map Grid.ofRows
private theorem box17503_14_gram1189_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1189_run8 0 0 1 8 (188687280159868) false = box17503_14_gram1189_left := by decide +kernel

private def box17503_14_gram1189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1189_run8 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram1189_right : Option (Grid 11) := box17503_14_gram1189_rightRows.map Grid.ofRows
private theorem box17503_14_gram1189_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1189_run8 0 0 1 8 (188687280159868) true = box17503_14_gram1189_right := by decide +kernel

private def box17503_14_gram1190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1189_left.bind (run row17503Orientation.signs 8 0xa25121a0a041403154a143815198718384a1a0818031))).map Grid.toRows)
private def box17503_14_gram1190_run0 : Option (Grid 11) := box17503_14_gram1190_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1190_run0_eq : (box17503_14_gram1189_left.bind (run row17503Orientation.signs 8 0xa25121a0a041403154a143815198718384a1a0818031)) = box17503_14_gram1190_run0 := by decide +kernel

private def box17503_14_gram1190_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1190_run0.bind (run row17503Orientation.signs 3 0xa25121a0a041))).map Grid.toRows)
private def box17503_14_gram1190_run8 : Option (Grid 11) := box17503_14_gram1190_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1190_run8_eq : (box17503_14_gram1190_run0.bind (run row17503Orientation.signs 3 0xa25121a0a041)) = box17503_14_gram1190_run8 := by decide +kernel

private theorem box17503_14_gram1190_run : box17503_14_gram1189_left.bind (run row17503Orientation.signs 11 0xa25121a0a041403154a143815198718384a1a0818031) = box17503_14_gram1190_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa25121a0a041403154a143815198718384a1a0818031 box17503_14_gram1190_run0_eq (box17503_14_gram1190_run8_eq)

private def box17503_14_gram1190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1190_run8 0 0 1 10 (108203419743134) false).map Grid.toRows)
private def box17503_14_gram1190_left : Option (Grid 11) := box17503_14_gram1190_leftRows.map Grid.ofRows
private theorem box17503_14_gram1190_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1190_run8 0 0 1 10 (108203419743134) false = box17503_14_gram1190_left := by decide +kernel

private def box17503_14_gram1190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1190_run8 0 0 1 10 (108203419743134) true).map Grid.toRows)
private def box17503_14_gram1190_right : Option (Grid 11) := box17503_14_gram1190_rightRows.map Grid.ofRows
private theorem box17503_14_gram1190_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1190_run8 0 0 1 10 (108203419743134) true = box17503_14_gram1190_right := by decide +kernel

private def box17503_14_gram1191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1190_left.bind (run row17503Orientation.signs 8 0x2176619464536372654272a142a1a241652121306120321072964276a2858243659292a142a1725132512130321072964276a2858243605292a142a1a251725132512130321072964276504392a1a2517251325121a053a8729692a1a251a341a041403121a0519861944381a25121a064a995a897a175a184a174a140a1a381a2514251a941a04121a0))).map Grid.toRows)
private def box17503_14_gram1191_run0 : Option (Grid 11) := box17503_14_gram1191_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1191_run0_eq : (box17503_14_gram1190_left.bind (run row17503Orientation.signs 8 0x2176619464536372654272a142a1a241652121306120321072964276a2858243659292a142a1725132512130321072964276a2858243605292a142a1a251725132512130321072964276504392a1a2517251325121a053a8729692a1a251a341a041403121a0519861944381a25121a064a995a897a175a184a174a140a1a381a2514251a941a04121a0)) = box17503_14_gram1191_run0 := by decide +kernel

private def box17503_14_gram1191_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1191_run0.bind (run row17503Orientation.signs 8 0x2176619464536372654272a142a1a241652121306120321072964276a2858243659292a142a1725132512130321072964276a2858243605292a142a1a251725132512130321072964276504392a1a2517251325121a053a8729692a1a251a341a041403121a0519861944381a25121a064a995a897a175a184a1))).map Grid.toRows)
private def box17503_14_gram1191_run8 : Option (Grid 11) := box17503_14_gram1191_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1191_run8_eq : (box17503_14_gram1191_run0.bind (run row17503Orientation.signs 8 0x2176619464536372654272a142a1a241652121306120321072964276a2858243659292a142a1725132512130321072964276a2858243605292a142a1a251725132512130321072964276504392a1a2517251325121a053a8729692a1a251a341a041403121a0519861944381a25121a064a995a897a175a184a1)) = box17503_14_gram1191_run8 := by decide +kernel

private def box17503_14_gram1191_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1191_run8.bind (run row17503Orientation.signs 8 0x2176619464536372654272a142a1a241652121306120321072964276a2858243659292a142a1725132512130321072964276a2858243605292a142a1a251725132512130321072964276504392a1a2517251325121a053a8729692a1a251a341a041403121a051986194))).map Grid.toRows)
private def box17503_14_gram1191_run16 : Option (Grid 11) := box17503_14_gram1191_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1191_run16_eq : (box17503_14_gram1191_run8.bind (run row17503Orientation.signs 8 0x2176619464536372654272a142a1a241652121306120321072964276a2858243659292a142a1725132512130321072964276a2858243605292a142a1a251725132512130321072964276504392a1a2517251325121a053a8729692a1a251a341a041403121a051986194)) = box17503_14_gram1191_run16 := by decide +kernel

private def box17503_14_gram1191_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1191_run16.bind (run row17503Orientation.signs 8 0x2176619464536372654272a142a1a241652121306120321072964276a2858243659292a142a1725132512130321072964276a2858243605292a142a1a251725132512130321072964276504392a1a2517251325121a053a87296))).map Grid.toRows)
private def box17503_14_gram1191_run24 : Option (Grid 11) := box17503_14_gram1191_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1191_run24_eq : (box17503_14_gram1191_run16.bind (run row17503Orientation.signs 8 0x2176619464536372654272a142a1a241652121306120321072964276a2858243659292a142a1725132512130321072964276a2858243605292a142a1a251725132512130321072964276504392a1a2517251325121a053a87296)) = box17503_14_gram1191_run24 := by decide +kernel

private def box17503_14_gram1191_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1191_run24.bind (run row17503Orientation.signs 8 0x2176619464536372654272a142a1a241652121306120321072964276a2858243659292a142a1725132512130321072964276a2858243605292a142a1a251725132512130321072964276))).map Grid.toRows)
private def box17503_14_gram1191_run32 : Option (Grid 11) := box17503_14_gram1191_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1191_run32_eq : (box17503_14_gram1191_run24.bind (run row17503Orientation.signs 8 0x2176619464536372654272a142a1a241652121306120321072964276a2858243659292a142a1725132512130321072964276a2858243605292a142a1a251725132512130321072964276)) = box17503_14_gram1191_run32 := by decide +kernel

private def box17503_14_gram1191_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1191_run32.bind (run row17503Orientation.signs 8 0x2176619464536372654272a142a1a241652121306120321072964276a2858243659292a142a1725132512130321072964276a2858243605292a1))).map Grid.toRows)
private def box17503_14_gram1191_run40 : Option (Grid 11) := box17503_14_gram1191_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1191_run40_eq : (box17503_14_gram1191_run32.bind (run row17503Orientation.signs 8 0x2176619464536372654272a142a1a241652121306120321072964276a2858243659292a142a1725132512130321072964276a2858243605292a1)) = box17503_14_gram1191_run40 := by decide +kernel

private def box17503_14_gram1191_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1191_run40.bind (run row17503Orientation.signs 8 0x2176619464536372654272a142a1a241652121306120321072964276a2858243659292a142a172513251))).map Grid.toRows)
private def box17503_14_gram1191_run48 : Option (Grid 11) := box17503_14_gram1191_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1191_run48_eq : (box17503_14_gram1191_run40.bind (run row17503Orientation.signs 8 0x2176619464536372654272a142a1a241652121306120321072964276a2858243659292a142a172513251)) = box17503_14_gram1191_run48 := by decide +kernel

private def box17503_14_gram1191_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1191_run48.bind (run row17503Orientation.signs 8 0x2176619464536372654272a142a1a24165212130612032107296))).map Grid.toRows)
private def box17503_14_gram1191_run56 : Option (Grid 11) := box17503_14_gram1191_run56Rows.map Grid.ofRows
private theorem box17503_14_gram1191_run56_eq : (box17503_14_gram1191_run48.bind (run row17503Orientation.signs 8 0x2176619464536372654272a142a1a24165212130612032107296)) = box17503_14_gram1191_run56 := by decide +kernel

private def box17503_14_gram1191_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1191_run56.bind (run row17503Orientation.signs 5 0x21766194645363726542))).map Grid.toRows)
private def box17503_14_gram1191_run64 : Option (Grid 11) := box17503_14_gram1191_run64Rows.map Grid.ofRows
private theorem box17503_14_gram1191_run64_eq : (box17503_14_gram1191_run56.bind (run row17503Orientation.signs 5 0x21766194645363726542)) = box17503_14_gram1191_run64 := by decide +kernel

private theorem box17503_14_gram1191_run : box17503_14_gram1190_left.bind (run row17503Orientation.signs 69 0x2176619464536372654272a142a1a241652121306120321072964276a2858243659292a142a1725132512130321072964276a2858243605292a142a1a251725132512130321072964276504392a1a2517251325121a053a8729692a1a251a341a041403121a0519861944381a25121a064a995a897a175a184a174a140a1a381a2514251a941a04121a0) = box17503_14_gram1191_run64 :=
  run_from_eq row17503Orientation.signs 8 61 0x2176619464536372654272a142a1a241652121306120321072964276a2858243659292a142a1725132512130321072964276a2858243605292a142a1a251725132512130321072964276504392a1a2517251325121a053a8729692a1a251a341a041403121a0519861944381a25121a064a995a897a175a184a174a140a1a381a2514251a941a04121a0 box17503_14_gram1191_run0_eq (run_from_eq row17503Orientation.signs 8 53 0x2176619464536372654272a142a1a241652121306120321072964276a2858243659292a142a1725132512130321072964276a2858243605292a142a1a251725132512130321072964276504392a1a2517251325121a053a8729692a1a251a341a041403121a0519861944381a25121a064a995a897a175a184a1 box17503_14_gram1191_run8_eq (run_from_eq row17503Orientation.signs 8 45 0x2176619464536372654272a142a1a241652121306120321072964276a2858243659292a142a1725132512130321072964276a2858243605292a142a1a251725132512130321072964276504392a1a2517251325121a053a8729692a1a251a341a041403121a051986194 box17503_14_gram1191_run16_eq (run_from_eq row17503Orientation.signs 8 37 0x2176619464536372654272a142a1a241652121306120321072964276a2858243659292a142a1725132512130321072964276a2858243605292a142a1a251725132512130321072964276504392a1a2517251325121a053a87296 box17503_14_gram1191_run24_eq (run_from_eq row17503Orientation.signs 8 29 0x2176619464536372654272a142a1a241652121306120321072964276a2858243659292a142a1725132512130321072964276a2858243605292a142a1a251725132512130321072964276 box17503_14_gram1191_run32_eq (run_from_eq row17503Orientation.signs 8 21 0x2176619464536372654272a142a1a241652121306120321072964276a2858243659292a142a1725132512130321072964276a2858243605292a1 box17503_14_gram1191_run40_eq (run_from_eq row17503Orientation.signs 8 13 0x2176619464536372654272a142a1a241652121306120321072964276a2858243659292a142a172513251 box17503_14_gram1191_run48_eq (run_from_eq row17503Orientation.signs 8 5 0x2176619464536372654272a142a1a24165212130612032107296 box17503_14_gram1191_run56_eq (box17503_14_gram1191_run64_eq))))))))

def box17503_14_gram1191 : Tree 11 := .close 69 0x2176619464536372654272a142a1a241652121306120321072964276a2858243659292a142a1725132512130321072964276a2858243605292a142a1a251725132512130321072964276504392a1a2517251325121a053a8729692a1a251a341a041403121a0519861944381a25121a064a995a897a175a184a174a140a1a381a2514251a941a04121a0
private theorem box17503_14_gram1191_checked : box17503_14_gram1191.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1190_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1191_run (by decide +kernel)

private def box17503_14_gram1192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1190_right.bind (run row17503Orientation.signs 8 0xa852a24182402130321032a84276a285726172518231403142802130321064a961a932a8729682a5619497a175a174a192a142a14381a251a94121a0a21064a9519891a4718387a184a140a1a381a081a2514251a94121a0))).map Grid.toRows)
private def box17503_14_gram1192_run0 : Option (Grid 11) := box17503_14_gram1192_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1192_run0_eq : (box17503_14_gram1190_right.bind (run row17503Orientation.signs 8 0xa852a24182402130321032a84276a285726172518231403142802130321064a961a932a8729682a5619497a175a174a192a142a14381a251a94121a0a21064a9519891a4718387a184a140a1a381a081a2514251a94121a0)) = box17503_14_gram1192_run0 := by decide +kernel

private def box17503_14_gram1192_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1192_run0.bind (run row17503Orientation.signs 8 0xa852a24182402130321032a84276a285726172518231403142802130321064a961a932a8729682a5619497a175a174a192a142a14381a251a94121a0a21064a9519891a4718387a1))).map Grid.toRows)
private def box17503_14_gram1192_run8 : Option (Grid 11) := box17503_14_gram1192_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1192_run8_eq : (box17503_14_gram1192_run0.bind (run row17503Orientation.signs 8 0xa852a24182402130321032a84276a285726172518231403142802130321064a961a932a8729682a5619497a175a174a192a142a14381a251a94121a0a21064a9519891a4718387a1)) = box17503_14_gram1192_run8 := by decide +kernel

private def box17503_14_gram1192_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1192_run8.bind (run row17503Orientation.signs 8 0xa852a24182402130321032a84276a285726172518231403142802130321064a961a932a8729682a5619497a175a174a192a142a14381a251))).map Grid.toRows)
private def box17503_14_gram1192_run16 : Option (Grid 11) := box17503_14_gram1192_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1192_run16_eq : (box17503_14_gram1192_run8.bind (run row17503Orientation.signs 8 0xa852a24182402130321032a84276a285726172518231403142802130321064a961a932a8729682a5619497a175a174a192a142a14381a251)) = box17503_14_gram1192_run16 := by decide +kernel

private def box17503_14_gram1192_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1192_run16.bind (run row17503Orientation.signs 8 0xa852a24182402130321032a84276a285726172518231403142802130321064a961a932a8729682a5))).map Grid.toRows)
private def box17503_14_gram1192_run24 : Option (Grid 11) := box17503_14_gram1192_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1192_run24_eq : (box17503_14_gram1192_run16.bind (run row17503Orientation.signs 8 0xa852a24182402130321032a84276a285726172518231403142802130321064a961a932a8729682a5)) = box17503_14_gram1192_run24 := by decide +kernel

private def box17503_14_gram1192_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1192_run24.bind (run row17503Orientation.signs 8 0xa852a24182402130321032a84276a2857261725182314031))).map Grid.toRows)
private def box17503_14_gram1192_run32 : Option (Grid 11) := box17503_14_gram1192_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1192_run32_eq : (box17503_14_gram1192_run24.bind (run row17503Orientation.signs 8 0xa852a24182402130321032a84276a2857261725182314031)) = box17503_14_gram1192_run32 := by decide +kernel

private def box17503_14_gram1192_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1192_run32.bind (run row17503Orientation.signs 4 0xa852a24182402130))).map Grid.toRows)
private def box17503_14_gram1192_run40 : Option (Grid 11) := box17503_14_gram1192_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1192_run40_eq : (box17503_14_gram1192_run32.bind (run row17503Orientation.signs 4 0xa852a24182402130)) = box17503_14_gram1192_run40 := by decide +kernel

private theorem box17503_14_gram1192_run : box17503_14_gram1190_right.bind (run row17503Orientation.signs 44 0xa852a24182402130321032a84276a285726172518231403142802130321064a961a932a8729682a5619497a175a174a192a142a14381a251a94121a0a21064a9519891a4718387a184a140a1a381a081a2514251a94121a0) = box17503_14_gram1192_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0xa852a24182402130321032a84276a285726172518231403142802130321064a961a932a8729682a5619497a175a174a192a142a14381a251a94121a0a21064a9519891a4718387a184a140a1a381a081a2514251a94121a0 box17503_14_gram1192_run0_eq (run_from_eq row17503Orientation.signs 8 28 0xa852a24182402130321032a84276a285726172518231403142802130321064a961a932a8729682a5619497a175a174a192a142a14381a251a94121a0a21064a9519891a4718387a1 box17503_14_gram1192_run8_eq (run_from_eq row17503Orientation.signs 8 20 0xa852a24182402130321032a84276a285726172518231403142802130321064a961a932a8729682a5619497a175a174a192a142a14381a251 box17503_14_gram1192_run16_eq (run_from_eq row17503Orientation.signs 8 12 0xa852a24182402130321032a84276a285726172518231403142802130321064a961a932a8729682a5 box17503_14_gram1192_run24_eq (run_from_eq row17503Orientation.signs 8 4 0xa852a24182402130321032a84276a2857261725182314031 box17503_14_gram1192_run32_eq (box17503_14_gram1192_run40_eq)))))

def box17503_14_gram1192 : Tree 11 := .close 44 0xa852a24182402130321032a84276a285726172518231403142802130321064a961a932a8729682a5619497a175a174a192a142a14381a251a94121a0a21064a9519891a4718387a184a140a1a381a081a2514251a94121a0
private theorem box17503_14_gram1192_checked : box17503_14_gram1192.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1190_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1192_run (by decide +kernel)

def box17503_14_gram1190 : Tree 11 := .split 11 0xa25121a0a041403154a143815198718384a1a0818031 1 10 (108203419743134) box17503_14_gram1191 box17503_14_gram1192
private theorem box17503_14_gram1190_checked : box17503_14_gram1190.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1189_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1190_run box17503_14_gram1190_left_eq box17503_14_gram1190_right_eq box17503_14_gram1191_checked box17503_14_gram1192_checked

private def box17503_14_gram1193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1189_right.bind (run row17503Orientation.signs 8 0x312032a882a5a3844381a25121a0a210519884a1a381a0818431))).map Grid.toRows)
private def box17503_14_gram1193_run0 : Option (Grid 11) := box17503_14_gram1193_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1193_run0_eq : (box17503_14_gram1189_right.bind (run row17503Orientation.signs 8 0x312032a882a5a3844381a25121a0a210519884a1a381a0818431)) = box17503_14_gram1193_run0 := by decide +kernel

private def box17503_14_gram1193_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1193_run0.bind (run row17503Orientation.signs 5 0x312032a882a5a3844381))).map Grid.toRows)
private def box17503_14_gram1193_run8 : Option (Grid 11) := box17503_14_gram1193_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1193_run8_eq : (box17503_14_gram1193_run0.bind (run row17503Orientation.signs 5 0x312032a882a5a3844381)) = box17503_14_gram1193_run8 := by decide +kernel

private theorem box17503_14_gram1193_run : box17503_14_gram1189_right.bind (run row17503Orientation.signs 13 0x312032a882a5a3844381a25121a0a210519884a1a381a0818431) = box17503_14_gram1193_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x312032a882a5a3844381a25121a0a210519884a1a381a0818431 box17503_14_gram1193_run0_eq (box17503_14_gram1193_run8_eq)

def box17503_14_gram1193 : Tree 11 := .close 13 0x312032a882a5a3844381a25121a0a210519884a1a381a0818431
private theorem box17503_14_gram1193_checked : box17503_14_gram1193.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1189_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1193_run (by decide +kernel)

def box17503_14_gram1189 : Tree 11 := .split 12 0x95a87483954354a193814381a94153a891a851a887a184a1 1 8 (188687280159868) box17503_14_gram1190 box17503_14_gram1193
private theorem box17503_14_gram1189_checked : box17503_14_gram1189.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1188_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1189_run box17503_14_gram1189_left_eq box17503_14_gram1189_right_eq box17503_14_gram1190_checked box17503_14_gram1193_checked

private def box17503_14_gram1194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1188_right.bind (run row17503Orientation.signs 6 0x54a190a1a94153a891a851a8))).map Grid.toRows)
private def box17503_14_gram1194_run0 : Option (Grid 11) := box17503_14_gram1194_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1194_run0_eq : (box17503_14_gram1188_right.bind (run row17503Orientation.signs 6 0x54a190a1a94153a891a851a8)) = box17503_14_gram1194_run0 := by decide +kernel

private theorem box17503_14_gram1194_run : box17503_14_gram1188_right.bind (run row17503Orientation.signs 6 0x54a190a1a94153a891a851a8) = box17503_14_gram1194_run0 :=
  box17503_14_gram1194_run0_eq

private def box17503_14_gram1194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1194_run0 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram1194_left : Option (Grid 11) := box17503_14_gram1194_leftRows.map Grid.ofRows
private theorem box17503_14_gram1194_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1194_run0 0 0 1 8 (188687280159868) false = box17503_14_gram1194_left := by decide +kernel

private def box17503_14_gram1194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1194_run0 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram1194_right : Option (Grid 11) := box17503_14_gram1194_rightRows.map Grid.ofRows
private theorem box17503_14_gram1194_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1194_run0 0 0 1 8 (188687280159868) true = box17503_14_gram1194_right := by decide +kernel

private def box17503_14_gram1195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1194_left.bind (run row17503Orientation.signs 8 0x745175a140315198954354a1438153a851a884a1a38193818031))).map Grid.toRows)
private def box17503_14_gram1195_run0 : Option (Grid 11) := box17503_14_gram1195_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1195_run0_eq : (box17503_14_gram1194_left.bind (run row17503Orientation.signs 8 0x745175a140315198954354a1438153a851a884a1a38193818031)) = box17503_14_gram1195_run0 := by decide +kernel

private def box17503_14_gram1195_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1195_run0.bind (run row17503Orientation.signs 5 0x745175a1403151989543))).map Grid.toRows)
private def box17503_14_gram1195_run8 : Option (Grid 11) := box17503_14_gram1195_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1195_run8_eq : (box17503_14_gram1195_run0.bind (run row17503Orientation.signs 5 0x745175a1403151989543)) = box17503_14_gram1195_run8 := by decide +kernel

private theorem box17503_14_gram1195_run : box17503_14_gram1194_left.bind (run row17503Orientation.signs 13 0x745175a140315198954354a1438153a851a884a1a38193818031) = box17503_14_gram1195_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x745175a140315198954354a1438153a851a884a1a38193818031 box17503_14_gram1195_run0_eq (box17503_14_gram1195_run8_eq)

private def box17503_14_gram1195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1195_run8 0 0 1 10 (108203419743134) false).map Grid.toRows)
private def box17503_14_gram1195_left : Option (Grid 11) := box17503_14_gram1195_leftRows.map Grid.ofRows
private theorem box17503_14_gram1195_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1195_run8 0 0 1 10 (108203419743134) false = box17503_14_gram1195_left := by decide +kernel

private def box17503_14_gram1195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1195_run8 0 0 1 10 (108203419743134) true).map Grid.toRows)
private def box17503_14_gram1195_right : Option (Grid 11) := box17503_14_gram1195_rightRows.map Grid.ofRows
private theorem box17503_14_gram1195_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1195_run8 0 0 1 10 (108203419743134) true = box17503_14_gram1195_right := by decide +kernel

private def box17503_14_gram1196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1195_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25151a8a081a041))).map Grid.toRows)
private def box17503_14_gram1196_run0 : Option (Grid 11) := box17503_14_gram1196_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1196_run0_eq : (box17503_14_gram1195_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25151a8a081a041)) = box17503_14_gram1196_run0 := by decide +kernel

private def box17503_14_gram1196_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1196_run0.bind (run row17503Orientation.signs 4 0xa25121a0a25121a0))).map Grid.toRows)
private def box17503_14_gram1196_run8 : Option (Grid 11) := box17503_14_gram1196_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1196_run8_eq : (box17503_14_gram1196_run0.bind (run row17503Orientation.signs 4 0xa25121a0a25121a0)) = box17503_14_gram1196_run8 := by decide +kernel

private theorem box17503_14_gram1196_run : box17503_14_gram1195_left.bind (run row17503Orientation.signs 12 0xa25121a0a25121a0a25121a0a25121a0a25151a8a081a041) = box17503_14_gram1196_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa25121a0a25121a0a25121a0a25121a0a25151a8a081a041 box17503_14_gram1196_run0_eq (box17503_14_gram1196_run8_eq)

private def box17503_14_gram1196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1196_run8 0 0 8 10 (-108203419743135) false).map Grid.toRows)
private def box17503_14_gram1196_left : Option (Grid 11) := box17503_14_gram1196_leftRows.map Grid.ofRows
private theorem box17503_14_gram1196_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1196_run8 0 0 8 10 (-108203419743135) false = box17503_14_gram1196_left := by decide +kernel

private def box17503_14_gram1196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1196_run8 0 0 8 10 (-108203419743135) true).map Grid.toRows)
private def box17503_14_gram1196_right : Option (Grid 11) := box17503_14_gram1196_rightRows.map Grid.ofRows
private theorem box17503_14_gram1196_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1196_run8 0 0 8 10 (-108203419743135) true = box17503_14_gram1196_right := by decide +kernel

private def box17503_14_gram1197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1196_left.bind (run row17503Orientation.signs 8 0x217661946453637272a165212130612032107296a2856592605297a192a1a25132518231213032106194435132512130321064a954a13251a941503121a053a891a851a8a381a081))).map Grid.toRows)
private def box17503_14_gram1197_run0 : Option (Grid 11) := box17503_14_gram1197_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1197_run0_eq : (box17503_14_gram1196_left.bind (run row17503Orientation.signs 8 0x217661946453637272a165212130612032107296a2856592605297a192a1a25132518231213032106194435132512130321064a954a13251a941503121a053a891a851a8a381a081)) = box17503_14_gram1197_run0 := by decide +kernel

private def box17503_14_gram1197_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1197_run0.bind (run row17503Orientation.signs 8 0x217661946453637272a165212130612032107296a2856592605297a192a1a25132518231213032106194435132512130321064a954a13251))).map Grid.toRows)
private def box17503_14_gram1197_run8 : Option (Grid 11) := box17503_14_gram1197_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1197_run8_eq : (box17503_14_gram1197_run0.bind (run row17503Orientation.signs 8 0x217661946453637272a165212130612032107296a2856592605297a192a1a25132518231213032106194435132512130321064a954a13251)) = box17503_14_gram1197_run8 := by decide +kernel

private def box17503_14_gram1197_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1197_run8.bind (run row17503Orientation.signs 8 0x217661946453637272a165212130612032107296a2856592605297a192a1a2513251823121303210))).map Grid.toRows)
private def box17503_14_gram1197_run16 : Option (Grid 11) := box17503_14_gram1197_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1197_run16_eq : (box17503_14_gram1197_run8.bind (run row17503Orientation.signs 8 0x217661946453637272a165212130612032107296a2856592605297a192a1a2513251823121303210)) = box17503_14_gram1197_run16 := by decide +kernel

private def box17503_14_gram1197_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1197_run16.bind (run row17503Orientation.signs 8 0x217661946453637272a165212130612032107296a2856592))).map Grid.toRows)
private def box17503_14_gram1197_run24 : Option (Grid 11) := box17503_14_gram1197_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1197_run24_eq : (box17503_14_gram1197_run16.bind (run row17503Orientation.signs 8 0x217661946453637272a165212130612032107296a2856592)) = box17503_14_gram1197_run24 := by decide +kernel

private def box17503_14_gram1197_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1197_run24.bind (run row17503Orientation.signs 4 0x2176619464536372))).map Grid.toRows)
private def box17503_14_gram1197_run32 : Option (Grid 11) := box17503_14_gram1197_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1197_run32_eq : (box17503_14_gram1197_run24.bind (run row17503Orientation.signs 4 0x2176619464536372)) = box17503_14_gram1197_run32 := by decide +kernel

private theorem box17503_14_gram1197_run : box17503_14_gram1196_left.bind (run row17503Orientation.signs 36 0x217661946453637272a165212130612032107296a2856592605297a192a1a25132518231213032106194435132512130321064a954a13251a941503121a053a891a851a8a381a081) = box17503_14_gram1197_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x217661946453637272a165212130612032107296a2856592605297a192a1a25132518231213032106194435132512130321064a954a13251a941503121a053a891a851a8a381a081 box17503_14_gram1197_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x217661946453637272a165212130612032107296a2856592605297a192a1a25132518231213032106194435132512130321064a954a13251 box17503_14_gram1197_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x217661946453637272a165212130612032107296a2856592605297a192a1a2513251823121303210 box17503_14_gram1197_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x217661946453637272a165212130612032107296a2856592 box17503_14_gram1197_run24_eq (box17503_14_gram1197_run32_eq))))

def box17503_14_gram1197 : Tree 11 := .close 36 0x217661946453637272a165212130612032107296a2856592605297a192a1a25132518231213032106194435132512130321064a954a13251a941503121a053a891a851a8a381a081
private theorem box17503_14_gram1197_checked : box17503_14_gram1197.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1196_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1197_run (by decide +kernel)

private def box17503_14_gram1198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1196_right.bind (run row17503Orientation.signs 8 0x312021766194645391a265926372615292a1a25172513251a94191802130321072969762905292a1a251725132515021213032105043435132512130321075a154a13251a94121a095a853a891a851a8908484a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_14_gram1198_run0 : Option (Grid 11) := box17503_14_gram1198_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1198_run0_eq : (box17503_14_gram1196_right.bind (run row17503Orientation.signs 8 0x312021766194645391a265926372615292a1a25172513251a94191802130321072969762905292a1a251725132515021213032105043435132512130321075a154a13251a94121a095a853a891a851a8908484a140a1a381a081a25121a0)) = box17503_14_gram1198_run0 := by decide +kernel

private def box17503_14_gram1198_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1198_run0.bind (run row17503Orientation.signs 8 0x312021766194645391a265926372615292a1a25172513251a94191802130321072969762905292a1a251725132515021213032105043435132512130321075a154a13251a94121a095a853a891a8))).map Grid.toRows)
private def box17503_14_gram1198_run8 : Option (Grid 11) := box17503_14_gram1198_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1198_run8_eq : (box17503_14_gram1198_run0.bind (run row17503Orientation.signs 8 0x312021766194645391a265926372615292a1a25172513251a94191802130321072969762905292a1a251725132515021213032105043435132512130321075a154a13251a94121a095a853a891a8)) = box17503_14_gram1198_run8 := by decide +kernel

private def box17503_14_gram1198_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1198_run8.bind (run row17503Orientation.signs 8 0x312021766194645391a265926372615292a1a25172513251a94191802130321072969762905292a1a2517251325150212130321050434351325121303210))).map Grid.toRows)
private def box17503_14_gram1198_run16 : Option (Grid 11) := box17503_14_gram1198_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1198_run16_eq : (box17503_14_gram1198_run8.bind (run row17503Orientation.signs 8 0x312021766194645391a265926372615292a1a25172513251a94191802130321072969762905292a1a2517251325150212130321050434351325121303210)) = box17503_14_gram1198_run16 := by decide +kernel

private def box17503_14_gram1198_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1198_run16.bind (run row17503Orientation.signs 8 0x312021766194645391a265926372615292a1a25172513251a94191802130321072969762905292a1a25172513251))).map Grid.toRows)
private def box17503_14_gram1198_run24 : Option (Grid 11) := box17503_14_gram1198_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1198_run24_eq : (box17503_14_gram1198_run16.bind (run row17503Orientation.signs 8 0x312021766194645391a265926372615292a1a25172513251a94191802130321072969762905292a1a25172513251)) = box17503_14_gram1198_run24 := by decide +kernel

private def box17503_14_gram1198_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1198_run24.bind (run row17503Orientation.signs 8 0x312021766194645391a265926372615292a1a25172513251a94191802130))).map Grid.toRows)
private def box17503_14_gram1198_run32 : Option (Grid 11) := box17503_14_gram1198_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1198_run32_eq : (box17503_14_gram1198_run24.bind (run row17503Orientation.signs 8 0x312021766194645391a265926372615292a1a25172513251a94191802130)) = box17503_14_gram1198_run32 := by decide +kernel

private def box17503_14_gram1198_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1198_run32.bind (run row17503Orientation.signs 7 0x312021766194645391a265926372))).map Grid.toRows)
private def box17503_14_gram1198_run40 : Option (Grid 11) := box17503_14_gram1198_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1198_run40_eq : (box17503_14_gram1198_run32.bind (run row17503Orientation.signs 7 0x312021766194645391a265926372)) = box17503_14_gram1198_run40 := by decide +kernel

private theorem box17503_14_gram1198_run : box17503_14_gram1196_right.bind (run row17503Orientation.signs 47 0x312021766194645391a265926372615292a1a25172513251a94191802130321072969762905292a1a251725132515021213032105043435132512130321075a154a13251a94121a095a853a891a851a8908484a140a1a381a081a25121a0) = box17503_14_gram1198_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x312021766194645391a265926372615292a1a25172513251a94191802130321072969762905292a1a251725132515021213032105043435132512130321075a154a13251a94121a095a853a891a851a8908484a140a1a381a081a25121a0 box17503_14_gram1198_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x312021766194645391a265926372615292a1a25172513251a94191802130321072969762905292a1a251725132515021213032105043435132512130321075a154a13251a94121a095a853a891a8 box17503_14_gram1198_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x312021766194645391a265926372615292a1a25172513251a94191802130321072969762905292a1a2517251325150212130321050434351325121303210 box17503_14_gram1198_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x312021766194645391a265926372615292a1a25172513251a94191802130321072969762905292a1a25172513251 box17503_14_gram1198_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x312021766194645391a265926372615292a1a25172513251a94191802130 box17503_14_gram1198_run32_eq (box17503_14_gram1198_run40_eq)))))

def box17503_14_gram1198 : Tree 11 := .close 47 0x312021766194645391a265926372615292a1a25172513251a94191802130321072969762905292a1a251725132515021213032105043435132512130321075a154a13251a94121a095a853a891a851a8908484a140a1a381a081a25121a0
private theorem box17503_14_gram1198_checked : box17503_14_gram1198.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1196_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1198_run (by decide +kernel)

def box17503_14_gram1196 : Tree 11 := .split 12 0xa25121a0a25121a0a25121a0a25121a0a25151a8a081a041 8 10 (-108203419743135) box17503_14_gram1197 box17503_14_gram1198
private theorem box17503_14_gram1196_checked : box17503_14_gram1196.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1195_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1196_run box17503_14_gram1196_left_eq box17503_14_gram1196_right_eq box17503_14_gram1197_checked box17503_14_gram1198_checked

private def box17503_14_gram1199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1195_right.bind (run row17503Orientation.signs 8 0x54a1a251a04140315198438195a891a891a484a1a081))).map Grid.toRows)
private def box17503_14_gram1199_run0 : Option (Grid 11) := box17503_14_gram1199_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1199_run0_eq : (box17503_14_gram1195_right.bind (run row17503Orientation.signs 8 0x54a1a251a04140315198438195a891a891a484a1a081)) = box17503_14_gram1199_run0 := by decide +kernel

private def box17503_14_gram1199_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1199_run0.bind (run row17503Orientation.signs 3 0x54a1a251a041))).map Grid.toRows)
private def box17503_14_gram1199_run8 : Option (Grid 11) := box17503_14_gram1199_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1199_run8_eq : (box17503_14_gram1199_run0.bind (run row17503Orientation.signs 3 0x54a1a251a041)) = box17503_14_gram1199_run8 := by decide +kernel

private theorem box17503_14_gram1199_run : box17503_14_gram1195_right.bind (run row17503Orientation.signs 11 0x54a1a251a04140315198438195a891a891a484a1a081) = box17503_14_gram1199_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x54a1a251a04140315198438195a891a891a484a1a081 box17503_14_gram1199_run0_eq (box17503_14_gram1199_run8_eq)

private def box17503_14_gram1199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1199_run8 0 0 8 10 (-108203419743135) false).map Grid.toRows)
private def box17503_14_gram1199_left : Option (Grid 11) := box17503_14_gram1199_leftRows.map Grid.ofRows
private theorem box17503_14_gram1199_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1199_run8 0 0 8 10 (-108203419743135) false = box17503_14_gram1199_left := by decide +kernel

private def box17503_14_gram1199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1199_run8 0 0 8 10 (-108203419743135) true).map Grid.toRows)
private def box17503_14_gram1199_right : Option (Grid 11) := box17503_14_gram1199_rightRows.map Grid.ofRows
private theorem box17503_14_gram1199_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1199_run8 0 0 8 10 (-108203419743135) true = box17503_14_gram1199_right := by decide +kernel

private def box17503_14_gram1200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1199_left.bind (run row17503Orientation.signs 8 0xa251a2412130321032a8427682a5a285824342a1a27172614351a2517251325121306120321053a84296619492433251a34121a06480428053a8429682a5a2854253605265714351a2514251a341a041403121a0321082956194504375a154a192a14351a251a041403121a064a995a8519874a154a193814351a251a94121a095a853a891a861a851a886a7718387a184a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram1200_run0 : Option (Grid 11) := box17503_14_gram1200_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1200_run0_eq : (box17503_14_gram1199_left.bind (run row17503Orientation.signs 8 0xa251a2412130321032a8427682a5a285824342a1a27172614351a2517251325121306120321053a84296619492433251a34121a06480428053a8429682a5a2854253605265714351a2514251a341a041403121a0321082956194504375a154a192a14351a251a041403121a064a995a8519874a154a193814351a251a94121a095a853a891a861a851a886a7718387a184a140a1a381a081)) = box17503_14_gram1200_run0 := by decide +kernel

private def box17503_14_gram1200_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1200_run0.bind (run row17503Orientation.signs 8 0xa251a2412130321032a8427682a5a285824342a1a27172614351a2517251325121306120321053a84296619492433251a34121a06480428053a8429682a5a2854253605265714351a2514251a341a041403121a0321082956194504375a154a192a14351a251a041403121a064a995a8519874a154a193814351a251a94121a095a853a891a861a8))).map Grid.toRows)
private def box17503_14_gram1200_run8 : Option (Grid 11) := box17503_14_gram1200_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1200_run8_eq : (box17503_14_gram1200_run0.bind (run row17503Orientation.signs 8 0xa251a2412130321032a8427682a5a285824342a1a27172614351a2517251325121306120321053a84296619492433251a34121a06480428053a8429682a5a2854253605265714351a2514251a341a041403121a0321082956194504375a154a192a14351a251a041403121a064a995a8519874a154a193814351a251a94121a095a853a891a861a8)) = box17503_14_gram1200_run8 := by decide +kernel

private def box17503_14_gram1200_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1200_run8.bind (run row17503Orientation.signs 8 0xa251a2412130321032a8427682a5a285824342a1a27172614351a2517251325121306120321053a84296619492433251a34121a06480428053a8429682a5a2854253605265714351a2514251a341a041403121a0321082956194504375a154a192a14351a251a041403121a064a995a8519874a154a19381))).map Grid.toRows)
private def box17503_14_gram1200_run16 : Option (Grid 11) := box17503_14_gram1200_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1200_run16_eq : (box17503_14_gram1200_run8.bind (run row17503Orientation.signs 8 0xa251a2412130321032a8427682a5a285824342a1a27172614351a2517251325121306120321053a84296619492433251a34121a06480428053a8429682a5a2854253605265714351a2514251a341a041403121a0321082956194504375a154a192a14351a251a041403121a064a995a8519874a154a19381)) = box17503_14_gram1200_run16 := by decide +kernel

private def box17503_14_gram1200_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1200_run16.bind (run row17503Orientation.signs 8 0xa251a2412130321032a8427682a5a285824342a1a27172614351a2517251325121306120321053a84296619492433251a34121a06480428053a8429682a5a2854253605265714351a2514251a341a041403121a0321082956194504375a154a192a14351a251a041))).map Grid.toRows)
private def box17503_14_gram1200_run24 : Option (Grid 11) := box17503_14_gram1200_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1200_run24_eq : (box17503_14_gram1200_run16.bind (run row17503Orientation.signs 8 0xa251a2412130321032a8427682a5a285824342a1a27172614351a2517251325121306120321053a84296619492433251a34121a06480428053a8429682a5a2854253605265714351a2514251a341a041403121a0321082956194504375a154a192a14351a251a041)) = box17503_14_gram1200_run24 := by decide +kernel

private def box17503_14_gram1200_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1200_run24.bind (run row17503Orientation.signs 8 0xa251a2412130321032a8427682a5a285824342a1a27172614351a2517251325121306120321053a84296619492433251a34121a06480428053a8429682a5a2854253605265714351a2514251a341a041403121a032108295))).map Grid.toRows)
private def box17503_14_gram1200_run32 : Option (Grid 11) := box17503_14_gram1200_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1200_run32_eq : (box17503_14_gram1200_run24.bind (run row17503Orientation.signs 8 0xa251a2412130321032a8427682a5a285824342a1a27172614351a2517251325121306120321053a84296619492433251a34121a06480428053a8429682a5a2854253605265714351a2514251a341a041403121a032108295)) = box17503_14_gram1200_run32 := by decide +kernel

private def box17503_14_gram1200_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1200_run32.bind (run row17503Orientation.signs 8 0xa251a2412130321032a8427682a5a285824342a1a27172614351a2517251325121306120321053a84296619492433251a34121a06480428053a8429682a5a2854253605265714351))).map Grid.toRows)
private def box17503_14_gram1200_run40 : Option (Grid 11) := box17503_14_gram1200_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1200_run40_eq : (box17503_14_gram1200_run32.bind (run row17503Orientation.signs 8 0xa251a2412130321032a8427682a5a285824342a1a27172614351a2517251325121306120321053a84296619492433251a34121a06480428053a8429682a5a2854253605265714351)) = box17503_14_gram1200_run40 := by decide +kernel

private def box17503_14_gram1200_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1200_run40.bind (run row17503Orientation.signs 8 0xa251a2412130321032a8427682a5a285824342a1a27172614351a2517251325121306120321053a84296619492433251a34121a064804280))).map Grid.toRows)
private def box17503_14_gram1200_run48 : Option (Grid 11) := box17503_14_gram1200_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1200_run48_eq : (box17503_14_gram1200_run40.bind (run row17503Orientation.signs 8 0xa251a2412130321032a8427682a5a285824342a1a27172614351a2517251325121306120321053a84296619492433251a34121a064804280)) = box17503_14_gram1200_run48 := by decide +kernel

private def box17503_14_gram1200_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1200_run48.bind (run row17503Orientation.signs 8 0xa251a2412130321032a8427682a5a285824342a1a27172614351a2517251325121306120321053a8))).map Grid.toRows)
private def box17503_14_gram1200_run56 : Option (Grid 11) := box17503_14_gram1200_run56Rows.map Grid.ofRows
private theorem box17503_14_gram1200_run56_eq : (box17503_14_gram1200_run48.bind (run row17503Orientation.signs 8 0xa251a2412130321032a8427682a5a285824342a1a27172614351a2517251325121306120321053a8)) = box17503_14_gram1200_run56 := by decide +kernel

private def box17503_14_gram1200_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1200_run56.bind (run row17503Orientation.signs 8 0xa251a2412130321032a8427682a5a285824342a1a2717261))).map Grid.toRows)
private def box17503_14_gram1200_run64 : Option (Grid 11) := box17503_14_gram1200_run64Rows.map Grid.ofRows
private theorem box17503_14_gram1200_run64_eq : (box17503_14_gram1200_run56.bind (run row17503Orientation.signs 8 0xa251a2412130321032a8427682a5a285824342a1a2717261)) = box17503_14_gram1200_run64 := by decide +kernel

private def box17503_14_gram1200_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1200_run64.bind (run row17503Orientation.signs 4 0xa251a24121303210))).map Grid.toRows)
private def box17503_14_gram1200_run72 : Option (Grid 11) := box17503_14_gram1200_run72Rows.map Grid.ofRows
private theorem box17503_14_gram1200_run72_eq : (box17503_14_gram1200_run64.bind (run row17503Orientation.signs 4 0xa251a24121303210)) = box17503_14_gram1200_run72 := by decide +kernel

private theorem box17503_14_gram1200_run : box17503_14_gram1199_left.bind (run row17503Orientation.signs 76 0xa251a2412130321032a8427682a5a285824342a1a27172614351a2517251325121306120321053a84296619492433251a34121a06480428053a8429682a5a2854253605265714351a2514251a341a041403121a0321082956194504375a154a192a14351a251a041403121a064a995a8519874a154a193814351a251a94121a095a853a891a861a851a886a7718387a184a140a1a381a081) = box17503_14_gram1200_run72 :=
  run_from_eq row17503Orientation.signs 8 68 0xa251a2412130321032a8427682a5a285824342a1a27172614351a2517251325121306120321053a84296619492433251a34121a06480428053a8429682a5a2854253605265714351a2514251a341a041403121a0321082956194504375a154a192a14351a251a041403121a064a995a8519874a154a193814351a251a94121a095a853a891a861a851a886a7718387a184a140a1a381a081 box17503_14_gram1200_run0_eq (run_from_eq row17503Orientation.signs 8 60 0xa251a2412130321032a8427682a5a285824342a1a27172614351a2517251325121306120321053a84296619492433251a34121a06480428053a8429682a5a2854253605265714351a2514251a341a041403121a0321082956194504375a154a192a14351a251a041403121a064a995a8519874a154a193814351a251a94121a095a853a891a861a8 box17503_14_gram1200_run8_eq (run_from_eq row17503Orientation.signs 8 52 0xa251a2412130321032a8427682a5a285824342a1a27172614351a2517251325121306120321053a84296619492433251a34121a06480428053a8429682a5a2854253605265714351a2514251a341a041403121a0321082956194504375a154a192a14351a251a041403121a064a995a8519874a154a19381 box17503_14_gram1200_run16_eq (run_from_eq row17503Orientation.signs 8 44 0xa251a2412130321032a8427682a5a285824342a1a27172614351a2517251325121306120321053a84296619492433251a34121a06480428053a8429682a5a2854253605265714351a2514251a341a041403121a0321082956194504375a154a192a14351a251a041 box17503_14_gram1200_run24_eq (run_from_eq row17503Orientation.signs 8 36 0xa251a2412130321032a8427682a5a285824342a1a27172614351a2517251325121306120321053a84296619492433251a34121a06480428053a8429682a5a2854253605265714351a2514251a341a041403121a032108295 box17503_14_gram1200_run32_eq (run_from_eq row17503Orientation.signs 8 28 0xa251a2412130321032a8427682a5a285824342a1a27172614351a2517251325121306120321053a84296619492433251a34121a06480428053a8429682a5a2854253605265714351 box17503_14_gram1200_run40_eq (run_from_eq row17503Orientation.signs 8 20 0xa251a2412130321032a8427682a5a285824342a1a27172614351a2517251325121306120321053a84296619492433251a34121a064804280 box17503_14_gram1200_run48_eq (run_from_eq row17503Orientation.signs 8 12 0xa251a2412130321032a8427682a5a285824342a1a27172614351a2517251325121306120321053a8 box17503_14_gram1200_run56_eq (run_from_eq row17503Orientation.signs 8 4 0xa251a2412130321032a8427682a5a285824342a1a2717261 box17503_14_gram1200_run64_eq (box17503_14_gram1200_run72_eq)))))))))

def box17503_14_gram1200 : Tree 11 := .close 76 0xa251a2412130321032a8427682a5a285824342a1a27172614351a2517251325121306120321053a84296619492433251a34121a06480428053a8429682a5a2854253605265714351a2514251a341a041403121a0321082956194504375a154a192a14351a251a041403121a064a995a8519874a154a193814351a251a94121a095a853a891a861a851a886a7718387a184a140a1a381a081
private theorem box17503_14_gram1200_checked : box17503_14_gram1200.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1199_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1200_run (by decide +kernel)

private def box17503_14_gram1201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1199_right.bind (run row17503Orientation.signs 8 0x32102176619464536372725132516521213061203210729665929762605292a1a2517251325121303210729675a192a1a25132512130321061944351325121a064a9a251a941503121a053a851a8a381a081a25121a0))).map Grid.toRows)
private def box17503_14_gram1201_run0 : Option (Grid 11) := box17503_14_gram1201_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1201_run0_eq : (box17503_14_gram1199_right.bind (run row17503Orientation.signs 8 0x32102176619464536372725132516521213061203210729665929762605292a1a2517251325121303210729675a192a1a25132512130321061944351325121a064a9a251a941503121a053a851a8a381a081a25121a0)) = box17503_14_gram1201_run0 := by decide +kernel

private def box17503_14_gram1201_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1201_run0.bind (run row17503Orientation.signs 8 0x32102176619464536372725132516521213061203210729665929762605292a1a2517251325121303210729675a192a1a25132512130321061944351325121a064a9a251a941))).map Grid.toRows)
private def box17503_14_gram1201_run8 : Option (Grid 11) := box17503_14_gram1201_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1201_run8_eq : (box17503_14_gram1201_run0.bind (run row17503Orientation.signs 8 0x32102176619464536372725132516521213061203210729665929762605292a1a2517251325121303210729675a192a1a25132512130321061944351325121a064a9a251a941)) = box17503_14_gram1201_run8 := by decide +kernel

private def box17503_14_gram1201_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1201_run8.bind (run row17503Orientation.signs 8 0x32102176619464536372725132516521213061203210729665929762605292a1a2517251325121303210729675a192a1a25132512130))).map Grid.toRows)
private def box17503_14_gram1201_run16 : Option (Grid 11) := box17503_14_gram1201_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1201_run16_eq : (box17503_14_gram1201_run8.bind (run row17503Orientation.signs 8 0x32102176619464536372725132516521213061203210729665929762605292a1a2517251325121303210729675a192a1a25132512130)) = box17503_14_gram1201_run16 := by decide +kernel

private def box17503_14_gram1201_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1201_run16.bind (run row17503Orientation.signs 8 0x32102176619464536372725132516521213061203210729665929762605292a1a25172513251))).map Grid.toRows)
private def box17503_14_gram1201_run24 : Option (Grid 11) := box17503_14_gram1201_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1201_run24_eq : (box17503_14_gram1201_run16.bind (run row17503Orientation.signs 8 0x32102176619464536372725132516521213061203210729665929762605292a1a25172513251)) = box17503_14_gram1201_run24 := by decide +kernel

private def box17503_14_gram1201_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1201_run24.bind (run row17503Orientation.signs 8 0x32102176619464536372725132516521213061203210))).map Grid.toRows)
private def box17503_14_gram1201_run32 : Option (Grid 11) := box17503_14_gram1201_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1201_run32_eq : (box17503_14_gram1201_run24.bind (run row17503Orientation.signs 8 0x32102176619464536372725132516521213061203210)) = box17503_14_gram1201_run32 := by decide +kernel

private def box17503_14_gram1201_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1201_run32.bind (run row17503Orientation.signs 3 0x321021766194))).map Grid.toRows)
private def box17503_14_gram1201_run40 : Option (Grid 11) := box17503_14_gram1201_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1201_run40_eq : (box17503_14_gram1201_run32.bind (run row17503Orientation.signs 3 0x321021766194)) = box17503_14_gram1201_run40 := by decide +kernel

private theorem box17503_14_gram1201_run : box17503_14_gram1199_right.bind (run row17503Orientation.signs 43 0x32102176619464536372725132516521213061203210729665929762605292a1a2517251325121303210729675a192a1a25132512130321061944351325121a064a9a251a941503121a053a851a8a381a081a25121a0) = box17503_14_gram1201_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x32102176619464536372725132516521213061203210729665929762605292a1a2517251325121303210729675a192a1a25132512130321061944351325121a064a9a251a941503121a053a851a8a381a081a25121a0 box17503_14_gram1201_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x32102176619464536372725132516521213061203210729665929762605292a1a2517251325121303210729675a192a1a25132512130321061944351325121a064a9a251a941 box17503_14_gram1201_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x32102176619464536372725132516521213061203210729665929762605292a1a2517251325121303210729675a192a1a25132512130 box17503_14_gram1201_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x32102176619464536372725132516521213061203210729665929762605292a1a25172513251 box17503_14_gram1201_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x32102176619464536372725132516521213061203210 box17503_14_gram1201_run32_eq (box17503_14_gram1201_run40_eq)))))

def box17503_14_gram1201 : Tree 11 := .close 43 0x32102176619464536372725132516521213061203210729665929762605292a1a2517251325121303210729675a192a1a25132512130321061944351325121a064a9a251a941503121a053a851a8a381a081a25121a0
private theorem box17503_14_gram1201_checked : box17503_14_gram1201.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1199_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1201_run (by decide +kernel)

def box17503_14_gram1199 : Tree 11 := .split 11 0x54a1a251a04140315198438195a891a891a484a1a081 8 10 (-108203419743135) box17503_14_gram1200 box17503_14_gram1201
private theorem box17503_14_gram1199_checked : box17503_14_gram1199.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1195_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1199_run box17503_14_gram1199_left_eq box17503_14_gram1199_right_eq box17503_14_gram1200_checked box17503_14_gram1201_checked

def box17503_14_gram1195 : Tree 11 := .split 13 0x745175a140315198954354a1438153a851a884a1a38193818031 1 10 (108203419743134) box17503_14_gram1196 box17503_14_gram1199
private theorem box17503_14_gram1195_checked : box17503_14_gram1195.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1194_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1195_run box17503_14_gram1195_left_eq box17503_14_gram1195_right_eq box17503_14_gram1196_checked box17503_14_gram1199_checked

private def box17503_14_gram1202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1194_right.bind (run row17503Orientation.signs 8 0xa25121a0a251519854a1a041403121a04381a0414031a21095a891a851a8954384a193814381a08184318031))).map Grid.toRows)
private def box17503_14_gram1202_run0 : Option (Grid 11) := box17503_14_gram1202_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1202_run0_eq : (box17503_14_gram1194_right.bind (run row17503Orientation.signs 8 0xa25121a0a251519854a1a041403121a04381a0414031a21095a891a851a8954384a193814381a08184318031)) = box17503_14_gram1202_run0 := by decide +kernel

private def box17503_14_gram1202_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1202_run0.bind (run row17503Orientation.signs 8 0xa25121a0a251519854a1a041403121a04381a0414031a21095a891a8))).map Grid.toRows)
private def box17503_14_gram1202_run8 : Option (Grid 11) := box17503_14_gram1202_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1202_run8_eq : (box17503_14_gram1202_run0.bind (run row17503Orientation.signs 8 0xa25121a0a251519854a1a041403121a04381a0414031a21095a891a8)) = box17503_14_gram1202_run8 := by decide +kernel

private def box17503_14_gram1202_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1202_run8.bind (run row17503Orientation.signs 6 0xa25121a0a251519854a1a041))).map Grid.toRows)
private def box17503_14_gram1202_run16 : Option (Grid 11) := box17503_14_gram1202_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1202_run16_eq : (box17503_14_gram1202_run8.bind (run row17503Orientation.signs 6 0xa25121a0a251519854a1a041)) = box17503_14_gram1202_run16 := by decide +kernel

private theorem box17503_14_gram1202_run : box17503_14_gram1194_right.bind (run row17503Orientation.signs 22 0xa25121a0a251519854a1a041403121a04381a0414031a21095a891a851a8954384a193814381a08184318031) = box17503_14_gram1202_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa25121a0a251519854a1a041403121a04381a0414031a21095a891a851a8954384a193814381a08184318031 box17503_14_gram1202_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa25121a0a251519854a1a041403121a04381a0414031a21095a891a8 box17503_14_gram1202_run8_eq (box17503_14_gram1202_run16_eq))

private def box17503_14_gram1202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1202_run16 0 0 1 10 (108203419743134) false).map Grid.toRows)
private def box17503_14_gram1202_left : Option (Grid 11) := box17503_14_gram1202_leftRows.map Grid.ofRows
private theorem box17503_14_gram1202_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1202_run16 0 0 1 10 (108203419743134) false = box17503_14_gram1202_left := by decide +kernel

private def box17503_14_gram1202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1202_run16 0 0 1 10 (108203419743134) true).map Grid.toRows)
private def box17503_14_gram1202_right : Option (Grid 11) := box17503_14_gram1202_rightRows.map Grid.ofRows
private theorem box17503_14_gram1202_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1202_run16 0 0 1 10 (108203419743134) true = box17503_14_gram1202_right := by decide +kernel

private def box17503_14_gram1203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1202_left.bind (run row17503Orientation.signs 8 0x217661946492648292a172a142a182302130321032a8a285869292a182312130321032a84296a28592438243438121a042804210321064a982a584a142a140a1a381a2514251a941a341a04121a0a210))).map Grid.toRows)
private def box17503_14_gram1203_run0 : Option (Grid 11) := box17503_14_gram1203_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1203_run0_eq : (box17503_14_gram1202_left.bind (run row17503Orientation.signs 8 0x217661946492648292a172a142a182302130321032a8a285869292a182312130321032a84296a28592438243438121a042804210321064a982a584a142a140a1a381a2514251a941a341a04121a0a210)) = box17503_14_gram1203_run0 := by decide +kernel

private def box17503_14_gram1203_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1203_run0.bind (run row17503Orientation.signs 8 0x217661946492648292a172a142a182302130321032a8a285869292a182312130321032a84296a28592438243438121a042804210321064a982a584a142a140a1))).map Grid.toRows)
private def box17503_14_gram1203_run8 : Option (Grid 11) := box17503_14_gram1203_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1203_run8_eq : (box17503_14_gram1203_run0.bind (run row17503Orientation.signs 8 0x217661946492648292a172a142a182302130321032a8a285869292a182312130321032a84296a28592438243438121a042804210321064a982a584a142a140a1)) = box17503_14_gram1203_run8 := by decide +kernel

private def box17503_14_gram1203_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1203_run8.bind (run row17503Orientation.signs 8 0x217661946492648292a172a142a182302130321032a8a285869292a182312130321032a84296a28592438243438121a0))).map Grid.toRows)
private def box17503_14_gram1203_run16 : Option (Grid 11) := box17503_14_gram1203_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1203_run16_eq : (box17503_14_gram1203_run8.bind (run row17503Orientation.signs 8 0x217661946492648292a172a142a182302130321032a8a285869292a182312130321032a84296a28592438243438121a0)) = box17503_14_gram1203_run16 := by decide +kernel

private def box17503_14_gram1203_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1203_run16.bind (run row17503Orientation.signs 8 0x217661946492648292a172a142a182302130321032a8a285869292a182312130))).map Grid.toRows)
private def box17503_14_gram1203_run24 : Option (Grid 11) := box17503_14_gram1203_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1203_run24_eq : (box17503_14_gram1203_run16.bind (run row17503Orientation.signs 8 0x217661946492648292a172a142a182302130321032a8a285869292a182312130)) = box17503_14_gram1203_run24 := by decide +kernel

private def box17503_14_gram1203_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1203_run24.bind (run row17503Orientation.signs 8 0x217661946492648292a172a142a18230))).map Grid.toRows)
private def box17503_14_gram1203_run32 : Option (Grid 11) := box17503_14_gram1203_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1203_run32_eq : (box17503_14_gram1203_run24.bind (run row17503Orientation.signs 8 0x217661946492648292a172a142a18230)) = box17503_14_gram1203_run32 := by decide +kernel

private theorem box17503_14_gram1203_run : box17503_14_gram1202_left.bind (run row17503Orientation.signs 40 0x217661946492648292a172a142a182302130321032a8a285869292a182312130321032a84296a28592438243438121a042804210321064a982a584a142a140a1a381a2514251a941a341a04121a0a210) = box17503_14_gram1203_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x217661946492648292a172a142a182302130321032a8a285869292a182312130321032a84296a28592438243438121a042804210321064a982a584a142a140a1a381a2514251a941a341a04121a0a210 box17503_14_gram1203_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x217661946492648292a172a142a182302130321032a8a285869292a182312130321032a84296a28592438243438121a042804210321064a982a584a142a140a1 box17503_14_gram1203_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x217661946492648292a172a142a182302130321032a8a285869292a182312130321032a84296a28592438243438121a0 box17503_14_gram1203_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x217661946492648292a172a142a182302130321032a8a285869292a182312130 box17503_14_gram1203_run24_eq (box17503_14_gram1203_run32_eq))))

def box17503_14_gram1203 : Tree 11 := .close 40 0x217661946492648292a172a142a182302130321032a8a285869292a182312130321032a84296a28592438243438121a042804210321064a982a584a142a140a1a381a2514251a941a341a04121a0a210
private theorem box17503_14_gram1203_checked : box17503_14_gram1203.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1202_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1203_run (by decide +kernel)

private def box17503_14_gram1204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1202_right.bind (run row17503Orientation.signs 8 0x8064869264826082846286526432603292a1a25165214280328082302130321061a932a882a56194824342a1a251425121a0a2104210321064a940a1a381a081a941))).map Grid.toRows)
private def box17503_14_gram1204_run0 : Option (Grid 11) := box17503_14_gram1204_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1204_run0_eq : (box17503_14_gram1202_right.bind (run row17503Orientation.signs 8 0x8064869264826082846286526432603292a1a25165214280328082302130321061a932a882a56194824342a1a251425121a0a2104210321064a940a1a381a081a941)) = box17503_14_gram1204_run0 := by decide +kernel

private def box17503_14_gram1204_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1204_run0.bind (run row17503Orientation.signs 8 0x8064869264826082846286526432603292a1a25165214280328082302130321061a932a882a56194824342a1a251425121a0))).map Grid.toRows)
private def box17503_14_gram1204_run8 : Option (Grid 11) := box17503_14_gram1204_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1204_run8_eq : (box17503_14_gram1204_run0.bind (run row17503Orientation.signs 8 0x8064869264826082846286526432603292a1a25165214280328082302130321061a932a882a56194824342a1a251425121a0)) = box17503_14_gram1204_run8 := by decide +kernel

private def box17503_14_gram1204_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1204_run8.bind (run row17503Orientation.signs 8 0x8064869264826082846286526432603292a1a25165214280328082302130321061a9))).map Grid.toRows)
private def box17503_14_gram1204_run16 : Option (Grid 11) := box17503_14_gram1204_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1204_run16_eq : (box17503_14_gram1204_run8.bind (run row17503Orientation.signs 8 0x8064869264826082846286526432603292a1a25165214280328082302130321061a9)) = box17503_14_gram1204_run16 := by decide +kernel

private def box17503_14_gram1204_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1204_run16.bind (run row17503Orientation.signs 8 0x8064869264826082846286526432603292a1))).map Grid.toRows)
private def box17503_14_gram1204_run24 : Option (Grid 11) := box17503_14_gram1204_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1204_run24_eq : (box17503_14_gram1204_run16.bind (run row17503Orientation.signs 8 0x8064869264826082846286526432603292a1)) = box17503_14_gram1204_run24 := by decide +kernel

private def box17503_14_gram1204_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1204_run24.bind (run row17503Orientation.signs 1 0x8064))).map Grid.toRows)
private def box17503_14_gram1204_run32 : Option (Grid 11) := box17503_14_gram1204_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1204_run32_eq : (box17503_14_gram1204_run24.bind (run row17503Orientation.signs 1 0x8064)) = box17503_14_gram1204_run32 := by decide +kernel

private theorem box17503_14_gram1204_run : box17503_14_gram1202_right.bind (run row17503Orientation.signs 33 0x8064869264826082846286526432603292a1a25165214280328082302130321061a932a882a56194824342a1a251425121a0a2104210321064a940a1a381a081a941) = box17503_14_gram1204_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x8064869264826082846286526432603292a1a25165214280328082302130321061a932a882a56194824342a1a251425121a0a2104210321064a940a1a381a081a941 box17503_14_gram1204_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x8064869264826082846286526432603292a1a25165214280328082302130321061a932a882a56194824342a1a251425121a0 box17503_14_gram1204_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x8064869264826082846286526432603292a1a25165214280328082302130321061a9 box17503_14_gram1204_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x8064869264826082846286526432603292a1 box17503_14_gram1204_run24_eq (box17503_14_gram1204_run32_eq))))

def box17503_14_gram1204 : Tree 11 := .close 33 0x8064869264826082846286526432603292a1a25165214280328082302130321061a932a882a56194824342a1a251425121a0a2104210321064a940a1a381a081a941
private theorem box17503_14_gram1204_checked : box17503_14_gram1204.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1202_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1204_run (by decide +kernel)

def box17503_14_gram1202 : Tree 11 := .split 22 0xa25121a0a251519854a1a041403121a04381a0414031a21095a891a851a8954384a193814381a08184318031 1 10 (108203419743134) box17503_14_gram1203 box17503_14_gram1204
private theorem box17503_14_gram1202_checked : box17503_14_gram1202.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1194_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1202_run box17503_14_gram1202_left_eq box17503_14_gram1202_right_eq box17503_14_gram1203_checked box17503_14_gram1204_checked

def box17503_14_gram1194 : Tree 11 := .split 6 0x54a190a1a94153a891a851a8 1 8 (188687280159868) box17503_14_gram1195 box17503_14_gram1202
private theorem box17503_14_gram1194_checked : box17503_14_gram1194.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1188_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1194_run box17503_14_gram1194_left_eq box17503_14_gram1194_right_eq box17503_14_gram1195_checked box17503_14_gram1202_checked

def box17503_14_gram1188 : Tree 11 := .split 5 0xa04140314381a31084a1 8 10 (-114367572421611) box17503_14_gram1189 box17503_14_gram1194
private theorem box17503_14_gram1188_checked : box17503_14_gram1188.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1187_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1188_run box17503_14_gram1188_left_eq box17503_14_gram1188_right_eq box17503_14_gram1189_checked box17503_14_gram1194_checked

private def box17503_14_gram1205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1187_right.bind (run row17503Orientation.signs 7 0x95a1a94191a851a891a451a487a1))).map Grid.toRows)
private def box17503_14_gram1205_run0 : Option (Grid 11) := box17503_14_gram1205_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1205_run0_eq : (box17503_14_gram1187_right.bind (run row17503Orientation.signs 7 0x95a1a94191a851a891a451a487a1)) = box17503_14_gram1205_run0 := by decide +kernel

private theorem box17503_14_gram1205_run : box17503_14_gram1187_right.bind (run row17503Orientation.signs 7 0x95a1a94191a851a891a451a487a1) = box17503_14_gram1205_run0 :=
  box17503_14_gram1205_run0_eq

private def box17503_14_gram1205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1205_run0 0 0 8 10 (-114367572421611) false).map Grid.toRows)
private def box17503_14_gram1205_left : Option (Grid 11) := box17503_14_gram1205_leftRows.map Grid.ofRows
private theorem box17503_14_gram1205_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1205_run0 0 0 8 10 (-114367572421611) false = box17503_14_gram1205_left := by decide +kernel

private def box17503_14_gram1205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1205_run0 0 0 8 10 (-114367572421611) true).map Grid.toRows)
private def box17503_14_gram1205_right : Option (Grid 11) := box17503_14_gram1205_rightRows.map Grid.ofRows
private theorem box17503_14_gram1205_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1205_run0 0 0 8 10 (-114367572421611) true = box17503_14_gram1205_right := by decide +kernel

private def box17503_14_gram1206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1205_left.bind (run row17503Orientation.signs 8 0x312032a882a5a285a271726182312130321032a86194a2512130321064a961a932a8519882a5a94121a0a310a21095a891a8a285a081))).map Grid.toRows)
private def box17503_14_gram1206_run0 : Option (Grid 11) := box17503_14_gram1206_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1206_run0_eq : (box17503_14_gram1205_left.bind (run row17503Orientation.signs 8 0x312032a882a5a285a271726182312130321032a86194a2512130321064a961a932a8519882a5a94121a0a310a21095a891a8a285a081)) = box17503_14_gram1206_run0 := by decide +kernel

private def box17503_14_gram1206_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1206_run0.bind (run row17503Orientation.signs 8 0x312032a882a5a285a271726182312130321032a86194a2512130321064a961a932a8519882a5))).map Grid.toRows)
private def box17503_14_gram1206_run8 : Option (Grid 11) := box17503_14_gram1206_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1206_run8_eq : (box17503_14_gram1206_run0.bind (run row17503Orientation.signs 8 0x312032a882a5a285a271726182312130321032a86194a2512130321064a961a932a8519882a5)) = box17503_14_gram1206_run8 := by decide +kernel

private def box17503_14_gram1206_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1206_run8.bind (run row17503Orientation.signs 8 0x312032a882a5a285a271726182312130321032a86194))).map Grid.toRows)
private def box17503_14_gram1206_run16 : Option (Grid 11) := box17503_14_gram1206_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1206_run16_eq : (box17503_14_gram1206_run8.bind (run row17503Orientation.signs 8 0x312032a882a5a285a271726182312130321032a86194)) = box17503_14_gram1206_run16 := by decide +kernel

private def box17503_14_gram1206_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1206_run16.bind (run row17503Orientation.signs 3 0x312032a882a5))).map Grid.toRows)
private def box17503_14_gram1206_run24 : Option (Grid 11) := box17503_14_gram1206_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1206_run24_eq : (box17503_14_gram1206_run16.bind (run row17503Orientation.signs 3 0x312032a882a5)) = box17503_14_gram1206_run24 := by decide +kernel

private theorem box17503_14_gram1206_run : box17503_14_gram1205_left.bind (run row17503Orientation.signs 27 0x312032a882a5a285a271726182312130321032a86194a2512130321064a961a932a8519882a5a94121a0a310a21095a891a8a285a081) = box17503_14_gram1206_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x312032a882a5a285a271726182312130321032a86194a2512130321064a961a932a8519882a5a94121a0a310a21095a891a8a285a081 box17503_14_gram1206_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x312032a882a5a285a271726182312130321032a86194a2512130321064a961a932a8519882a5 box17503_14_gram1206_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x312032a882a5a285a271726182312130321032a86194 box17503_14_gram1206_run16_eq (box17503_14_gram1206_run24_eq)))

def box17503_14_gram1206 : Tree 11 := .close 27 0x312032a882a5a285a271726182312130321032a86194a2512130321064a961a932a8519882a5a94121a0a310a21095a891a8a285a081
private theorem box17503_14_gram1206_checked : box17503_14_gram1206.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1205_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1206_run (by decide +kernel)

private def box17503_14_gram1207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1205_right.bind (run row17503Orientation.signs 3 0x95a891a861a8))).map Grid.toRows)
private def box17503_14_gram1207_run0 : Option (Grid 11) := box17503_14_gram1207_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1207_run0_eq : (box17503_14_gram1205_right.bind (run row17503Orientation.signs 3 0x95a891a861a8)) = box17503_14_gram1207_run0 := by decide +kernel

private theorem box17503_14_gram1207_run : box17503_14_gram1205_right.bind (run row17503Orientation.signs 3 0x95a891a861a8) = box17503_14_gram1207_run0 :=
  box17503_14_gram1207_run0_eq

private def box17503_14_gram1207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1207_run0 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram1207_left : Option (Grid 11) := box17503_14_gram1207_leftRows.map Grid.ofRows
private theorem box17503_14_gram1207_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1207_run0 0 0 1 8 (188687280159868) false = box17503_14_gram1207_left := by decide +kernel

private def box17503_14_gram1207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1207_run0 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram1207_right : Option (Grid 11) := box17503_14_gram1207_rightRows.map Grid.ofRows
private theorem box17503_14_gram1207_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1207_run0 0 0 1 8 (188687280159868) true = box17503_14_gram1207_right := by decide +kernel

private def box17503_14_gram1208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1207_left.bind (run row17503Orientation.signs 8 0xa041403143815198718384a1a0818031))).map Grid.toRows)
private def box17503_14_gram1208_run0 : Option (Grid 11) := box17503_14_gram1208_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1208_run0_eq : (box17503_14_gram1207_left.bind (run row17503Orientation.signs 8 0xa041403143815198718384a1a0818031)) = box17503_14_gram1208_run0 := by decide +kernel

private theorem box17503_14_gram1208_run : box17503_14_gram1207_left.bind (run row17503Orientation.signs 8 0xa041403143815198718384a1a0818031) = box17503_14_gram1208_run0 :=
  box17503_14_gram1208_run0_eq

private def box17503_14_gram1208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1208_run0 0 0 1 10 (120531725100087) false).map Grid.toRows)
private def box17503_14_gram1208_left : Option (Grid 11) := box17503_14_gram1208_leftRows.map Grid.ofRows
private theorem box17503_14_gram1208_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1208_run0 0 0 1 10 (120531725100087) false = box17503_14_gram1208_left := by decide +kernel

private def box17503_14_gram1208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1208_run0 0 0 1 10 (120531725100087) true).map Grid.toRows)
private def box17503_14_gram1208_right : Option (Grid 11) := box17503_14_gram1208_rightRows.map Grid.ofRows
private theorem box17503_14_gram1208_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1208_run0 0 0 1 10 (120531725100087) true = box17503_14_gram1208_right := by decide +kernel

private def box17503_14_gram1209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1208_left.bind (run row17503Orientation.signs 8 0x605265a1a67160717061506165215021618061708630613021306310619460843254605265714251648063803210429686946194605292a16571a25164806120605286716571619421a0648061205043605286716571a251a041403121a0619450434351a25121a064a953a8708375a184a154a170a140a1a381a251a941a041))).map Grid.toRows)
private def box17503_14_gram1209_run0 : Option (Grid 11) := box17503_14_gram1209_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1209_run0_eq : (box17503_14_gram1208_left.bind (run row17503Orientation.signs 8 0x605265a1a67160717061506165215021618061708630613021306310619460843254605265714251648063803210429686946194605292a16571a25164806120605286716571619421a0648061205043605286716571a251a041403121a0619450434351a25121a064a953a8708375a184a154a170a140a1a381a251a941a041)) = box17503_14_gram1209_run0 := by decide +kernel

private def box17503_14_gram1209_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1209_run0.bind (run row17503Orientation.signs 8 0x605265a1a67160717061506165215021618061708630613021306310619460843254605265714251648063803210429686946194605292a16571a25164806120605286716571619421a0648061205043605286716571a251a041403121a0619450434351a25121a064a953a8708375a1))).map Grid.toRows)
private def box17503_14_gram1209_run8 : Option (Grid 11) := box17503_14_gram1209_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1209_run8_eq : (box17503_14_gram1209_run0.bind (run row17503Orientation.signs 8 0x605265a1a67160717061506165215021618061708630613021306310619460843254605265714251648063803210429686946194605292a16571a25164806120605286716571619421a0648061205043605286716571a251a041403121a0619450434351a25121a064a953a8708375a1)) = box17503_14_gram1209_run8 := by decide +kernel

private def box17503_14_gram1209_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1209_run8.bind (run row17503Orientation.signs 8 0x605265a1a67160717061506165215021618061708630613021306310619460843254605265714251648063803210429686946194605292a16571a25164806120605286716571619421a0648061205043605286716571a251a041403121a06194))).map Grid.toRows)
private def box17503_14_gram1209_run16 : Option (Grid 11) := box17503_14_gram1209_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1209_run16_eq : (box17503_14_gram1209_run8.bind (run row17503Orientation.signs 8 0x605265a1a67160717061506165215021618061708630613021306310619460843254605265714251648063803210429686946194605292a16571a25164806120605286716571619421a0648061205043605286716571a251a041403121a06194)) = box17503_14_gram1209_run16 := by decide +kernel

private def box17503_14_gram1209_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1209_run16.bind (run row17503Orientation.signs 8 0x605265a1a67160717061506165215021618061708630613021306310619460843254605265714251648063803210429686946194605292a16571a25164806120605286716571619421a0648061205043))).map Grid.toRows)
private def box17503_14_gram1209_run24 : Option (Grid 11) := box17503_14_gram1209_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1209_run24_eq : (box17503_14_gram1209_run16.bind (run row17503Orientation.signs 8 0x605265a1a67160717061506165215021618061708630613021306310619460843254605265714251648063803210429686946194605292a16571a25164806120605286716571619421a0648061205043)) = box17503_14_gram1209_run24 := by decide +kernel

private def box17503_14_gram1209_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1209_run24.bind (run row17503Orientation.signs 8 0x605265a1a67160717061506165215021618061708630613021306310619460843254605265714251648063803210429686946194605292a16571a25164806120))).map Grid.toRows)
private def box17503_14_gram1209_run32 : Option (Grid 11) := box17503_14_gram1209_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1209_run32_eq : (box17503_14_gram1209_run24.bind (run row17503Orientation.signs 8 0x605265a1a67160717061506165215021618061708630613021306310619460843254605265714251648063803210429686946194605292a16571a25164806120)) = box17503_14_gram1209_run32 := by decide +kernel

private def box17503_14_gram1209_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1209_run32.bind (run row17503Orientation.signs 8 0x605265a1a671607170615061652150216180617086306130213063106194608432546052657142516480638032104296))).map Grid.toRows)
private def box17503_14_gram1209_run40 : Option (Grid 11) := box17503_14_gram1209_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1209_run40_eq : (box17503_14_gram1209_run32.bind (run row17503Orientation.signs 8 0x605265a1a671607170615061652150216180617086306130213063106194608432546052657142516480638032104296)) = box17503_14_gram1209_run40 := by decide +kernel

private def box17503_14_gram1209_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1209_run40.bind (run row17503Orientation.signs 8 0x605265a1a6716071706150616521502161806170863061302130631061946084))).map Grid.toRows)
private def box17503_14_gram1209_run48 : Option (Grid 11) := box17503_14_gram1209_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1209_run48_eq : (box17503_14_gram1209_run40.bind (run row17503Orientation.signs 8 0x605265a1a6716071706150616521502161806170863061302130631061946084)) = box17503_14_gram1209_run48 := by decide +kernel

private def box17503_14_gram1209_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1209_run48.bind (run row17503Orientation.signs 8 0x605265a1a67160717061506165215021))).map Grid.toRows)
private def box17503_14_gram1209_run56 : Option (Grid 11) := box17503_14_gram1209_run56Rows.map Grid.ofRows
private theorem box17503_14_gram1209_run56_eq : (box17503_14_gram1209_run48.bind (run row17503Orientation.signs 8 0x605265a1a67160717061506165215021)) = box17503_14_gram1209_run56 := by decide +kernel

private theorem box17503_14_gram1209_run : box17503_14_gram1208_left.bind (run row17503Orientation.signs 64 0x605265a1a67160717061506165215021618061708630613021306310619460843254605265714251648063803210429686946194605292a16571a25164806120605286716571619421a0648061205043605286716571a251a041403121a0619450434351a25121a064a953a8708375a184a154a170a140a1a381a251a941a041) = box17503_14_gram1209_run56 :=
  run_from_eq row17503Orientation.signs 8 56 0x605265a1a67160717061506165215021618061708630613021306310619460843254605265714251648063803210429686946194605292a16571a25164806120605286716571619421a0648061205043605286716571a251a041403121a0619450434351a25121a064a953a8708375a184a154a170a140a1a381a251a941a041 box17503_14_gram1209_run0_eq (run_from_eq row17503Orientation.signs 8 48 0x605265a1a67160717061506165215021618061708630613021306310619460843254605265714251648063803210429686946194605292a16571a25164806120605286716571619421a0648061205043605286716571a251a041403121a0619450434351a25121a064a953a8708375a1 box17503_14_gram1209_run8_eq (run_from_eq row17503Orientation.signs 8 40 0x605265a1a67160717061506165215021618061708630613021306310619460843254605265714251648063803210429686946194605292a16571a25164806120605286716571619421a0648061205043605286716571a251a041403121a06194 box17503_14_gram1209_run16_eq (run_from_eq row17503Orientation.signs 8 32 0x605265a1a67160717061506165215021618061708630613021306310619460843254605265714251648063803210429686946194605292a16571a25164806120605286716571619421a0648061205043 box17503_14_gram1209_run24_eq (run_from_eq row17503Orientation.signs 8 24 0x605265a1a67160717061506165215021618061708630613021306310619460843254605265714251648063803210429686946194605292a16571a25164806120 box17503_14_gram1209_run32_eq (run_from_eq row17503Orientation.signs 8 16 0x605265a1a671607170615061652150216180617086306130213063106194608432546052657142516480638032104296 box17503_14_gram1209_run40_eq (run_from_eq row17503Orientation.signs 8 8 0x605265a1a6716071706150616521502161806170863061302130631061946084 box17503_14_gram1209_run48_eq (box17503_14_gram1209_run56_eq)))))))

def box17503_14_gram1209 : Tree 11 := .close 64 0x605265a1a67160717061506165215021618061708630613021306310619460843254605265714251648063803210429686946194605292a16571a25164806120605286716571619421a0648061205043605286716571a251a041403121a0619450434351a25121a064a953a8708375a184a154a170a140a1a381a251a941a041
private theorem box17503_14_gram1209_checked : box17503_14_gram1209.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1208_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1209_run (by decide +kernel)

private def box17503_14_gram1210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1208_right.bind (run row17503Orientation.signs 8 0x605265716071706150616521502161806170863021306394619460848673615260526571635132516521502164802130612032105198329561945043605254a192a1867165714351a251403121a064a961a995a851986194504375a154a193814351a251a94121a0a21064a953a891a851a8519891a47183708387a184a154a170a140a1a381a081a941))).map Grid.toRows)
private def box17503_14_gram1210_run0 : Option (Grid 11) := box17503_14_gram1210_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1210_run0_eq : (box17503_14_gram1208_right.bind (run row17503Orientation.signs 8 0x605265716071706150616521502161806170863021306394619460848673615260526571635132516521502164802130612032105198329561945043605254a192a1867165714351a251403121a064a961a995a851986194504375a154a193814351a251a94121a0a21064a953a891a851a8519891a47183708387a184a154a170a140a1a381a081a941)) = box17503_14_gram1210_run0 := by decide +kernel

private def box17503_14_gram1210_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1210_run0.bind (run row17503Orientation.signs 8 0x605265716071706150616521502161806170863021306394619460848673615260526571635132516521502164802130612032105198329561945043605254a192a1867165714351a251403121a064a961a995a851986194504375a154a193814351a251a94121a0a21064a953a891a851a8519891a471837083))).map Grid.toRows)
private def box17503_14_gram1210_run8 : Option (Grid 11) := box17503_14_gram1210_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1210_run8_eq : (box17503_14_gram1210_run0.bind (run row17503Orientation.signs 8 0x605265716071706150616521502161806170863021306394619460848673615260526571635132516521502164802130612032105198329561945043605254a192a1867165714351a251403121a064a961a995a851986194504375a154a193814351a251a94121a0a21064a953a891a851a8519891a471837083)) = box17503_14_gram1210_run8 := by decide +kernel

private def box17503_14_gram1210_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1210_run8.bind (run row17503Orientation.signs 8 0x605265716071706150616521502161806170863021306394619460848673615260526571635132516521502164802130612032105198329561945043605254a192a1867165714351a251403121a064a961a995a851986194504375a154a193814351a251a94121a0a210))).map Grid.toRows)
private def box17503_14_gram1210_run16 : Option (Grid 11) := box17503_14_gram1210_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1210_run16_eq : (box17503_14_gram1210_run8.bind (run row17503Orientation.signs 8 0x605265716071706150616521502161806170863021306394619460848673615260526571635132516521502164802130612032105198329561945043605254a192a1867165714351a251403121a064a961a995a851986194504375a154a193814351a251a94121a0a210)) = box17503_14_gram1210_run16 := by decide +kernel

private def box17503_14_gram1210_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1210_run16.bind (run row17503Orientation.signs 8 0x605265716071706150616521502161806170863021306394619460848673615260526571635132516521502164802130612032105198329561945043605254a192a1867165714351a251403121a064a961a995a8519861945043))).map Grid.toRows)
private def box17503_14_gram1210_run24 : Option (Grid 11) := box17503_14_gram1210_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1210_run24_eq : (box17503_14_gram1210_run16.bind (run row17503Orientation.signs 8 0x605265716071706150616521502161806170863021306394619460848673615260526571635132516521502164802130612032105198329561945043605254a192a1867165714351a251403121a064a961a995a8519861945043)) = box17503_14_gram1210_run24 := by decide +kernel

private def box17503_14_gram1210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1210_run24.bind (run row17503Orientation.signs 8 0x605265716071706150616521502161806170863021306394619460848673615260526571635132516521502164802130612032105198329561945043605254a192a1867165714351a251))).map Grid.toRows)
private def box17503_14_gram1210_run32 : Option (Grid 11) := box17503_14_gram1210_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1210_run32_eq : (box17503_14_gram1210_run24.bind (run row17503Orientation.signs 8 0x605265716071706150616521502161806170863021306394619460848673615260526571635132516521502164802130612032105198329561945043605254a192a1867165714351a251)) = box17503_14_gram1210_run32 := by decide +kernel

private def box17503_14_gram1210_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1210_run32.bind (run row17503Orientation.signs 8 0x60526571607170615061652150216180617086302130639461946084867361526052657163513251652150216480213061203210519832956194))).map Grid.toRows)
private def box17503_14_gram1210_run40 : Option (Grid 11) := box17503_14_gram1210_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1210_run40_eq : (box17503_14_gram1210_run32.bind (run row17503Orientation.signs 8 0x60526571607170615061652150216180617086302130639461946084867361526052657163513251652150216480213061203210519832956194)) = box17503_14_gram1210_run40 := by decide +kernel

private def box17503_14_gram1210_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1210_run40.bind (run row17503Orientation.signs 8 0x605265716071706150616521502161806170863021306394619460848673615260526571635132516521))).map Grid.toRows)
private def box17503_14_gram1210_run48 : Option (Grid 11) := box17503_14_gram1210_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1210_run48_eq : (box17503_14_gram1210_run40.bind (run row17503Orientation.signs 8 0x605265716071706150616521502161806170863021306394619460848673615260526571635132516521)) = box17503_14_gram1210_run48 := by decide +kernel

private def box17503_14_gram1210_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1210_run48.bind (run row17503Orientation.signs 8 0x6052657160717061506165215021618061708630213063946194))).map Grid.toRows)
private def box17503_14_gram1210_run56 : Option (Grid 11) := box17503_14_gram1210_run56Rows.map Grid.ofRows
private theorem box17503_14_gram1210_run56_eq : (box17503_14_gram1210_run48.bind (run row17503Orientation.signs 8 0x6052657160717061506165215021618061708630213063946194)) = box17503_14_gram1210_run56 := by decide +kernel

private def box17503_14_gram1210_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1210_run56.bind (run row17503Orientation.signs 5 0x60526571607170615061))).map Grid.toRows)
private def box17503_14_gram1210_run64 : Option (Grid 11) := box17503_14_gram1210_run64Rows.map Grid.ofRows
private theorem box17503_14_gram1210_run64_eq : (box17503_14_gram1210_run56.bind (run row17503Orientation.signs 5 0x60526571607170615061)) = box17503_14_gram1210_run64 := by decide +kernel

private theorem box17503_14_gram1210_run : box17503_14_gram1208_right.bind (run row17503Orientation.signs 69 0x605265716071706150616521502161806170863021306394619460848673615260526571635132516521502164802130612032105198329561945043605254a192a1867165714351a251403121a064a961a995a851986194504375a154a193814351a251a94121a0a21064a953a891a851a8519891a47183708387a184a154a170a140a1a381a081a941) = box17503_14_gram1210_run64 :=
  run_from_eq row17503Orientation.signs 8 61 0x605265716071706150616521502161806170863021306394619460848673615260526571635132516521502164802130612032105198329561945043605254a192a1867165714351a251403121a064a961a995a851986194504375a154a193814351a251a94121a0a21064a953a891a851a8519891a47183708387a184a154a170a140a1a381a081a941 box17503_14_gram1210_run0_eq (run_from_eq row17503Orientation.signs 8 53 0x605265716071706150616521502161806170863021306394619460848673615260526571635132516521502164802130612032105198329561945043605254a192a1867165714351a251403121a064a961a995a851986194504375a154a193814351a251a94121a0a21064a953a891a851a8519891a471837083 box17503_14_gram1210_run8_eq (run_from_eq row17503Orientation.signs 8 45 0x605265716071706150616521502161806170863021306394619460848673615260526571635132516521502164802130612032105198329561945043605254a192a1867165714351a251403121a064a961a995a851986194504375a154a193814351a251a94121a0a210 box17503_14_gram1210_run16_eq (run_from_eq row17503Orientation.signs 8 37 0x605265716071706150616521502161806170863021306394619460848673615260526571635132516521502164802130612032105198329561945043605254a192a1867165714351a251403121a064a961a995a8519861945043 box17503_14_gram1210_run24_eq (run_from_eq row17503Orientation.signs 8 29 0x605265716071706150616521502161806170863021306394619460848673615260526571635132516521502164802130612032105198329561945043605254a192a1867165714351a251 box17503_14_gram1210_run32_eq (run_from_eq row17503Orientation.signs 8 21 0x60526571607170615061652150216180617086302130639461946084867361526052657163513251652150216480213061203210519832956194 box17503_14_gram1210_run40_eq (run_from_eq row17503Orientation.signs 8 13 0x605265716071706150616521502161806170863021306394619460848673615260526571635132516521 box17503_14_gram1210_run48_eq (run_from_eq row17503Orientation.signs 8 5 0x6052657160717061506165215021618061708630213063946194 box17503_14_gram1210_run56_eq (box17503_14_gram1210_run64_eq))))))))

def box17503_14_gram1210 : Tree 11 := .close 69 0x605265716071706150616521502161806170863021306394619460848673615260526571635132516521502164802130612032105198329561945043605254a192a1867165714351a251403121a064a961a995a851986194504375a154a193814351a251a94121a0a21064a953a891a851a8519891a47183708387a184a154a170a140a1a381a081a941
private theorem box17503_14_gram1210_checked : box17503_14_gram1210.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1208_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1210_run (by decide +kernel)

def box17503_14_gram1208 : Tree 11 := .split 8 0xa041403143815198718384a1a0818031 1 10 (120531725100087) box17503_14_gram1209 box17503_14_gram1210
private theorem box17503_14_gram1208_checked : box17503_14_gram1208.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1207_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1208_run box17503_14_gram1208_left_eq box17503_14_gram1208_right_eq box17503_14_gram1209_checked box17503_14_gram1210_checked

private def box17503_14_gram1211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1207_right.bind (run row17503Orientation.signs 8 0x8132328082302130321032a882a5a25121a0a210a381a0818031))).map Grid.toRows)
private def box17503_14_gram1211_run0 : Option (Grid 11) := box17503_14_gram1211_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1211_run0_eq : (box17503_14_gram1207_right.bind (run row17503Orientation.signs 8 0x8132328082302130321032a882a5a25121a0a210a381a0818031)) = box17503_14_gram1211_run0 := by decide +kernel

private def box17503_14_gram1211_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1211_run0.bind (run row17503Orientation.signs 5 0x81323280823021303210))).map Grid.toRows)
private def box17503_14_gram1211_run8 : Option (Grid 11) := box17503_14_gram1211_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1211_run8_eq : (box17503_14_gram1211_run0.bind (run row17503Orientation.signs 5 0x81323280823021303210)) = box17503_14_gram1211_run8 := by decide +kernel

private theorem box17503_14_gram1211_run : box17503_14_gram1207_right.bind (run row17503Orientation.signs 13 0x8132328082302130321032a882a5a25121a0a210a381a0818031) = box17503_14_gram1211_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x8132328082302130321032a882a5a25121a0a210a381a0818031 box17503_14_gram1211_run0_eq (box17503_14_gram1211_run8_eq)

def box17503_14_gram1211 : Tree 11 := .close 13 0x8132328082302130321032a882a5a25121a0a210a381a0818031
private theorem box17503_14_gram1211_checked : box17503_14_gram1211.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1207_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1211_run (by decide +kernel)

def box17503_14_gram1207 : Tree 11 := .split 3 0x95a891a861a8 1 8 (188687280159868) box17503_14_gram1208 box17503_14_gram1211
private theorem box17503_14_gram1207_checked : box17503_14_gram1207.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1205_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1207_run box17503_14_gram1207_left_eq box17503_14_gram1207_right_eq box17503_14_gram1208_checked box17503_14_gram1211_checked

def box17503_14_gram1205 : Tree 11 := .split 7 0x95a1a94191a851a891a451a487a1 8 10 (-114367572421611) box17503_14_gram1206 box17503_14_gram1207
private theorem box17503_14_gram1205_checked : box17503_14_gram1205.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1187_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1205_run box17503_14_gram1205_left_eq box17503_14_gram1205_right_eq box17503_14_gram1206_checked box17503_14_gram1207_checked

def box17503_14_gram1187 : Tree 11 := .split 4 0x903191a8a0818431 1 10 (114367572421611) box17503_14_gram1188 box17503_14_gram1205
theorem box17503_14_gram1187_checked : box17503_14_gram1187.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1143_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1187_run box17503_14_gram1187_left_eq box17503_14_gram1187_right_eq box17503_14_gram1188_checked box17503_14_gram1205_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
