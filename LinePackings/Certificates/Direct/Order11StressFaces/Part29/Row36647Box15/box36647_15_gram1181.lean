module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

/-! # Gram checks for row 36647 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_15_gram1181_run : box36647_15_gram1111_right.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram1111_right :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram1111_right

private def box36647_15_gram1181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1111_right 0 0 5 6 (78309170554478) false).map Grid.toRows)
private def box36647_15_gram1181_left : Option (Grid 11) := box36647_15_gram1181_leftRows.map Grid.ofRows
private theorem box36647_15_gram1181_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1111_right 0 0 5 6 (78309170554478) false = box36647_15_gram1181_left := by decide +kernel

private def box36647_15_gram1181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1111_right 0 0 5 6 (78309170554478) true).map Grid.toRows)
private def box36647_15_gram1181_right : Option (Grid 11) := box36647_15_gram1181_rightRows.map Grid.ofRows
private theorem box36647_15_gram1181_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1111_right 0 0 5 6 (78309170554478) true = box36647_15_gram1181_right := by decide +kernel

private def box36647_15_gram1182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1181_left.bind (run row36647Orientation.signs 3 0x42a6a2659564))).map Grid.toRows)
private def box36647_15_gram1182_run0 : Option (Grid 11) := box36647_15_gram1182_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1182_run0_eq : (box36647_15_gram1181_left.bind (run row36647Orientation.signs 3 0x42a6a2659564)) = box36647_15_gram1182_run0 := by decide +kernel

private theorem box36647_15_gram1182_run : box36647_15_gram1181_left.bind (run row36647Orientation.signs 3 0x42a6a2659564) = box36647_15_gram1182_run0 :=
  box36647_15_gram1182_run0_eq

private def box36647_15_gram1182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1182_run0 0 0 4 5 (115145091884018) false).map Grid.toRows)
private def box36647_15_gram1182_left : Option (Grid 11) := box36647_15_gram1182_leftRows.map Grid.ofRows
private theorem box36647_15_gram1182_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1182_run0 0 0 4 5 (115145091884018) false = box36647_15_gram1182_left := by decide +kernel

private def box36647_15_gram1182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1182_run0 0 0 4 5 (115145091884018) true).map Grid.toRows)
private def box36647_15_gram1182_right : Option (Grid 11) := box36647_15_gram1182_rightRows.map Grid.ofRows
private theorem box36647_15_gram1182_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1182_run0 0 0 4 5 (115145091884018) true = box36647_15_gram1182_right := by decide +kernel

private def box36647_15_gram1183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1182_left.bind (run row36647Orientation.signs 7 0x54626542425121a6426561949154))).map Grid.toRows)
private def box36647_15_gram1183_run0 : Option (Grid 11) := box36647_15_gram1183_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1183_run0_eq : (box36647_15_gram1182_left.bind (run row36647Orientation.signs 7 0x54626542425121a6426561949154)) = box36647_15_gram1183_run0 := by decide +kernel

private theorem box36647_15_gram1183_run : box36647_15_gram1182_left.bind (run row36647Orientation.signs 7 0x54626542425121a6426561949154) = box36647_15_gram1183_run0 :=
  box36647_15_gram1183_run0_eq

def box36647_15_gram1183 : Tree 11 := .close 7 0x54626542425121a6426561949154
private theorem box36647_15_gram1183_checked : box36647_15_gram1183.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1182_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1183_run (by decide +kernel)

private def box36647_15_gram1184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1182_right.bind (run row36647Orientation.signs 8 0x546264526542425142652154425142a621a6a46561949154))).map Grid.toRows)
private def box36647_15_gram1184_run0 : Option (Grid 11) := box36647_15_gram1184_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1184_run0_eq : (box36647_15_gram1182_right.bind (run row36647Orientation.signs 8 0x546264526542425142652154425142a621a6a46561949154)) = box36647_15_gram1184_run0 := by decide +kernel

private def box36647_15_gram1184_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1184_run0.bind (run row36647Orientation.signs 4 0x5462645265424251))).map Grid.toRows)
private def box36647_15_gram1184_run8 : Option (Grid 11) := box36647_15_gram1184_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1184_run8_eq : (box36647_15_gram1184_run0.bind (run row36647Orientation.signs 4 0x5462645265424251)) = box36647_15_gram1184_run8 := by decide +kernel

private theorem box36647_15_gram1184_run : box36647_15_gram1182_right.bind (run row36647Orientation.signs 12 0x546264526542425142652154425142a621a6a46561949154) = box36647_15_gram1184_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x546264526542425142652154425142a621a6a46561949154 box36647_15_gram1184_run0_eq (box36647_15_gram1184_run8_eq)

def box36647_15_gram1184 : Tree 11 := .close 12 0x546264526542425142652154425142a621a6a46561949154
private theorem box36647_15_gram1184_checked : box36647_15_gram1184.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1182_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1184_run (by decide +kernel)

def box36647_15_gram1182 : Tree 11 := .split 3 0x42a6a2659564 4 5 (115145091884018) box36647_15_gram1183 box36647_15_gram1184
private theorem box36647_15_gram1182_checked : box36647_15_gram1182.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1181_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1182_run box36647_15_gram1182_left_eq box36647_15_gram1182_right_eq box36647_15_gram1183_checked box36647_15_gram1184_checked

private def box36647_15_gram1185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1181_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_15_gram1185_run0 : Option (Grid 11) := box36647_15_gram1185_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1185_run0_eq : (box36647_15_gram1181_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_15_gram1185_run0 := by decide +kernel

private theorem box36647_15_gram1185_run : box36647_15_gram1181_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_15_gram1185_run0 :=
  box36647_15_gram1185_run0_eq

private def box36647_15_gram1185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1185_run0 0 0 4 5 (115145091884018) false).map Grid.toRows)
private def box36647_15_gram1185_left : Option (Grid 11) := box36647_15_gram1185_leftRows.map Grid.ofRows
private theorem box36647_15_gram1185_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1185_run0 0 0 4 5 (115145091884018) false = box36647_15_gram1185_left := by decide +kernel

private def box36647_15_gram1185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1185_run0 0 0 4 5 (115145091884018) true).map Grid.toRows)
private def box36647_15_gram1185_right : Option (Grid 11) := box36647_15_gram1185_rightRows.map Grid.ofRows
private theorem box36647_15_gram1185_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1185_run0 0 0 4 5 (115145091884018) true = box36647_15_gram1185_right := by decide +kernel

private def box36647_15_gram1186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1185_left.bind (run row36647Orientation.signs 8 0x54616154645261526542425121a66194915442a6a4659564))).map Grid.toRows)
private def box36647_15_gram1186_run0 : Option (Grid 11) := box36647_15_gram1186_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1186_run0_eq : (box36647_15_gram1185_left.bind (run row36647Orientation.signs 8 0x54616154645261526542425121a66194915442a6a4659564)) = box36647_15_gram1186_run0 := by decide +kernel

private def box36647_15_gram1186_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1186_run0.bind (run row36647Orientation.signs 4 0x5461615464526152))).map Grid.toRows)
private def box36647_15_gram1186_run8 : Option (Grid 11) := box36647_15_gram1186_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1186_run8_eq : (box36647_15_gram1186_run0.bind (run row36647Orientation.signs 4 0x5461615464526152)) = box36647_15_gram1186_run8 := by decide +kernel

private theorem box36647_15_gram1186_run : box36647_15_gram1185_left.bind (run row36647Orientation.signs 12 0x54616154645261526542425121a66194915442a6a4659564) = box36647_15_gram1186_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x54616154645261526542425121a66194915442a6a4659564 box36647_15_gram1186_run0_eq (box36647_15_gram1186_run8_eq)

def box36647_15_gram1186 : Tree 11 := .close 12 0x54616154645261526542425121a66194915442a6a4659564
private theorem box36647_15_gram1186_checked : box36647_15_gram1186.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1185_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1186_run (by decide +kernel)

private def box36647_15_gram1187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1185_right.bind (run row36647Orientation.signs 3 0x91549564a451))).map Grid.toRows)
private def box36647_15_gram1187_run0 : Option (Grid 11) := box36647_15_gram1187_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1187_run0_eq : (box36647_15_gram1185_right.bind (run row36647Orientation.signs 3 0x91549564a451)) = box36647_15_gram1187_run0 := by decide +kernel

private theorem box36647_15_gram1187_run : box36647_15_gram1185_right.bind (run row36647Orientation.signs 3 0x91549564a451) = box36647_15_gram1187_run0 :=
  box36647_15_gram1187_run0_eq

private def box36647_15_gram1187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1187_run0 0 0 4 6 (-164259653656738) false).map Grid.toRows)
private def box36647_15_gram1187_left : Option (Grid 11) := box36647_15_gram1187_leftRows.map Grid.ofRows
private theorem box36647_15_gram1187_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1187_run0 0 0 4 6 (-164259653656738) false = box36647_15_gram1187_left := by decide +kernel

private def box36647_15_gram1187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1187_run0 0 0 4 6 (-164259653656738) true).map Grid.toRows)
private def box36647_15_gram1187_right : Option (Grid 11) := box36647_15_gram1187_rightRows.map Grid.ofRows
private theorem box36647_15_gram1187_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1187_run0 0 0 4 6 (-164259653656738) true = box36647_15_gram1187_right := by decide +kernel

private def box36647_15_gram1188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1187_left.bind (run row36647Orientation.signs 8 0x716550427691405171655042769171657691405171655042769140517165769171547492504240517496927672a55042a7917691405171955042a961956191646154618482546152a052425181a942a621a6a4656184a964615281a921a9a4967465a9649864956486547654))).map Grid.toRows)
private def box36647_15_gram1188_run0 : Option (Grid 11) := box36647_15_gram1188_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1188_run0_eq : (box36647_15_gram1187_left.bind (run row36647Orientation.signs 8 0x716550427691405171655042769171657691405171655042769140517165769171547492504240517496927672a55042a7917691405171955042a961956191646154618482546152a052425181a942a621a6a4656184a964615281a921a9a4967465a9649864956486547654)) = box36647_15_gram1188_run0 := by decide +kernel

private def box36647_15_gram1188_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1188_run0.bind (run row36647Orientation.signs 8 0x716550427691405171655042769171657691405171655042769140517165769171547492504240517496927672a55042a7917691405171955042a961956191646154618482546152a052425181a942a621a6a4656184a964615281a9))).map Grid.toRows)
private def box36647_15_gram1188_run8 : Option (Grid 11) := box36647_15_gram1188_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1188_run8_eq : (box36647_15_gram1188_run0.bind (run row36647Orientation.signs 8 0x716550427691405171655042769171657691405171655042769140517165769171547492504240517496927672a55042a7917691405171955042a961956191646154618482546152a052425181a942a621a6a4656184a964615281a9)) = box36647_15_gram1188_run8 := by decide +kernel

private def box36647_15_gram1188_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1188_run8.bind (run row36647Orientation.signs 8 0x716550427691405171655042769171657691405171655042769140517165769171547492504240517496927672a55042a7917691405171955042a961956191646154618482546152a0524251))).map Grid.toRows)
private def box36647_15_gram1188_run16 : Option (Grid 11) := box36647_15_gram1188_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1188_run16_eq : (box36647_15_gram1188_run8.bind (run row36647Orientation.signs 8 0x716550427691405171655042769171657691405171655042769140517165769171547492504240517496927672a55042a7917691405171955042a961956191646154618482546152a0524251)) = box36647_15_gram1188_run16 := by decide +kernel

private def box36647_15_gram1188_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1188_run16.bind (run row36647Orientation.signs 8 0x716550427691405171655042769171657691405171655042769140517165769171547492504240517496927672a55042a7917691405171955042a961))).map Grid.toRows)
private def box36647_15_gram1188_run24 : Option (Grid 11) := box36647_15_gram1188_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1188_run24_eq : (box36647_15_gram1188_run16.bind (run row36647Orientation.signs 8 0x716550427691405171655042769171657691405171655042769140517165769171547492504240517496927672a55042a7917691405171955042a961)) = box36647_15_gram1188_run24 := by decide +kernel

private def box36647_15_gram1188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1188_run24.bind (run row36647Orientation.signs 8 0x7165504276914051716550427691716576914051716550427691405171657691715474925042405174969276))).map Grid.toRows)
private def box36647_15_gram1188_run32 : Option (Grid 11) := box36647_15_gram1188_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1188_run32_eq : (box36647_15_gram1188_run24.bind (run row36647Orientation.signs 8 0x7165504276914051716550427691716576914051716550427691405171657691715474925042405174969276)) = box36647_15_gram1188_run32 := by decide +kernel

private def box36647_15_gram1188_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1188_run32.bind (run row36647Orientation.signs 8 0x71655042769140517165504276917165769140517165504276914051))).map Grid.toRows)
private def box36647_15_gram1188_run40 : Option (Grid 11) := box36647_15_gram1188_run40Rows.map Grid.ofRows
private theorem box36647_15_gram1188_run40_eq : (box36647_15_gram1188_run32.bind (run row36647Orientation.signs 8 0x71655042769140517165504276917165769140517165504276914051)) = box36647_15_gram1188_run40 := by decide +kernel

private def box36647_15_gram1188_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1188_run40.bind (run row36647Orientation.signs 6 0x716550427691405171655042))).map Grid.toRows)
private def box36647_15_gram1188_run48 : Option (Grid 11) := box36647_15_gram1188_run48Rows.map Grid.ofRows
private theorem box36647_15_gram1188_run48_eq : (box36647_15_gram1188_run40.bind (run row36647Orientation.signs 6 0x716550427691405171655042)) = box36647_15_gram1188_run48 := by decide +kernel

private theorem box36647_15_gram1188_run : box36647_15_gram1187_left.bind (run row36647Orientation.signs 54 0x716550427691405171655042769171657691405171655042769140517165769171547492504240517496927672a55042a7917691405171955042a961956191646154618482546152a052425181a942a621a6a4656184a964615281a921a9a4967465a9649864956486547654) = box36647_15_gram1188_run48 :=
  run_from_eq row36647Orientation.signs 8 46 0x716550427691405171655042769171657691405171655042769140517165769171547492504240517496927672a55042a7917691405171955042a961956191646154618482546152a052425181a942a621a6a4656184a964615281a921a9a4967465a9649864956486547654 box36647_15_gram1188_run0_eq (run_from_eq row36647Orientation.signs 8 38 0x716550427691405171655042769171657691405171655042769140517165769171547492504240517496927672a55042a7917691405171955042a961956191646154618482546152a052425181a942a621a6a4656184a964615281a9 box36647_15_gram1188_run8_eq (run_from_eq row36647Orientation.signs 8 30 0x716550427691405171655042769171657691405171655042769140517165769171547492504240517496927672a55042a7917691405171955042a961956191646154618482546152a0524251 box36647_15_gram1188_run16_eq (run_from_eq row36647Orientation.signs 8 22 0x716550427691405171655042769171657691405171655042769140517165769171547492504240517496927672a55042a7917691405171955042a961 box36647_15_gram1188_run24_eq (run_from_eq row36647Orientation.signs 8 14 0x7165504276914051716550427691716576914051716550427691405171657691715474925042405174969276 box36647_15_gram1188_run32_eq (run_from_eq row36647Orientation.signs 8 6 0x71655042769140517165504276917165769140517165504276914051 box36647_15_gram1188_run40_eq (box36647_15_gram1188_run48_eq))))))

private def box36647_15_gram1188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1188_run48 0 0 5 6 (90587810997658) false).map Grid.toRows)
private def box36647_15_gram1188_left : Option (Grid 11) := box36647_15_gram1188_leftRows.map Grid.ofRows
private theorem box36647_15_gram1188_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1188_run48 0 0 5 6 (90587810997658) false = box36647_15_gram1188_left := by decide +kernel

private def box36647_15_gram1188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1188_run48 0 0 5 6 (90587810997658) true).map Grid.toRows)
private def box36647_15_gram1188_right : Option (Grid 11) := box36647_15_gram1188_rightRows.map Grid.ofRows
private theorem box36647_15_gram1188_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1188_run48 0 0 5 6 (90587810997658) true = box36647_15_gram1188_right := by decide +kernel

private def box36647_15_gram1189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1188_left.bind (run row36647Orientation.signs 3 0x516461546152))).map Grid.toRows)
private def box36647_15_gram1189_run0 : Option (Grid 11) := box36647_15_gram1189_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1189_run0_eq : (box36647_15_gram1188_left.bind (run row36647Orientation.signs 3 0x516461546152)) = box36647_15_gram1189_run0 := by decide +kernel

private theorem box36647_15_gram1189_run : box36647_15_gram1188_left.bind (run row36647Orientation.signs 3 0x516461546152) = box36647_15_gram1189_run0 :=
  box36647_15_gram1189_run0_eq

def box36647_15_gram1189 : Tree 11 := .close 3 0x516461546152
private theorem box36647_15_gram1189_checked : box36647_15_gram1189.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1188_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1189_run (by decide +kernel)

private def box36647_15_gram1190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1188_right.bind (run row36647Orientation.signs 8 0x742040a8429692647083807374928742a0428042704292a1a4614051502182a642a621a67496927672a5a465a265a165865461546152504276914051))).map Grid.toRows)
private def box36647_15_gram1190_run0 : Option (Grid 11) := box36647_15_gram1190_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1190_run0_eq : (box36647_15_gram1188_right.bind (run row36647Orientation.signs 8 0x742040a8429692647083807374928742a0428042704292a1a4614051502182a642a621a67496927672a5a465a265a165865461546152504276914051)) = box36647_15_gram1190_run0 := by decide +kernel

private def box36647_15_gram1190_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1190_run0.bind (run row36647Orientation.signs 8 0x742040a8429692647083807374928742a0428042704292a1a4614051502182a642a621a67496927672a5a465))).map Grid.toRows)
private def box36647_15_gram1190_run8 : Option (Grid 11) := box36647_15_gram1190_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1190_run8_eq : (box36647_15_gram1190_run0.bind (run row36647Orientation.signs 8 0x742040a8429692647083807374928742a0428042704292a1a4614051502182a642a621a67496927672a5a465)) = box36647_15_gram1190_run8 := by decide +kernel

private def box36647_15_gram1190_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1190_run8.bind (run row36647Orientation.signs 8 0x742040a8429692647083807374928742a0428042704292a1a4614051))).map Grid.toRows)
private def box36647_15_gram1190_run16 : Option (Grid 11) := box36647_15_gram1190_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1190_run16_eq : (box36647_15_gram1190_run8.bind (run row36647Orientation.signs 8 0x742040a8429692647083807374928742a0428042704292a1a4614051)) = box36647_15_gram1190_run16 := by decide +kernel

private def box36647_15_gram1190_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1190_run16.bind (run row36647Orientation.signs 6 0x742040a84296926470838073))).map Grid.toRows)
private def box36647_15_gram1190_run24 : Option (Grid 11) := box36647_15_gram1190_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1190_run24_eq : (box36647_15_gram1190_run16.bind (run row36647Orientation.signs 6 0x742040a84296926470838073)) = box36647_15_gram1190_run24 := by decide +kernel

private theorem box36647_15_gram1190_run : box36647_15_gram1188_right.bind (run row36647Orientation.signs 30 0x742040a8429692647083807374928742a0428042704292a1a4614051502182a642a621a67496927672a5a465a265a165865461546152504276914051) = box36647_15_gram1190_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x742040a8429692647083807374928742a0428042704292a1a4614051502182a642a621a67496927672a5a465a265a165865461546152504276914051 box36647_15_gram1190_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x742040a8429692647083807374928742a0428042704292a1a4614051502182a642a621a67496927672a5a465 box36647_15_gram1190_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x742040a8429692647083807374928742a0428042704292a1a4614051 box36647_15_gram1190_run16_eq (box36647_15_gram1190_run24_eq)))

def box36647_15_gram1190 : Tree 11 := .close 30 0x742040a8429692647083807374928742a0428042704292a1a4614051502182a642a621a67496927672a5a465a265a165865461546152504276914051
private theorem box36647_15_gram1190_checked : box36647_15_gram1190.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1188_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1190_run (by decide +kernel)

def box36647_15_gram1188 : Tree 11 := .split 54 0x716550427691405171655042769171657691405171655042769140517165769171547492504240517496927672a55042a7917691405171955042a961956191646154618482546152a052425181a942a621a6a4656184a964615281a921a9a4967465a9649864956486547654 5 6 (90587810997658) box36647_15_gram1189 box36647_15_gram1190
private theorem box36647_15_gram1188_checked : box36647_15_gram1188.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1187_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1188_run box36647_15_gram1188_left_eq box36647_15_gram1188_right_eq box36647_15_gram1189_checked box36647_15_gram1190_checked

private def box36647_15_gram1191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1187_right.bind (run row36647Orientation.signs 8 0x542142a6a465a26521546542425121a942a6a465a964))).map Grid.toRows)
private def box36647_15_gram1191_run0 : Option (Grid 11) := box36647_15_gram1191_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1191_run0_eq : (box36647_15_gram1187_right.bind (run row36647Orientation.signs 8 0x542142a6a465a26521546542425121a942a6a465a964)) = box36647_15_gram1191_run0 := by decide +kernel

private def box36647_15_gram1191_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1191_run0.bind (run row36647Orientation.signs 3 0x542142a6a465))).map Grid.toRows)
private def box36647_15_gram1191_run8 : Option (Grid 11) := box36647_15_gram1191_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1191_run8_eq : (box36647_15_gram1191_run0.bind (run row36647Orientation.signs 3 0x542142a6a465)) = box36647_15_gram1191_run8 := by decide +kernel

private theorem box36647_15_gram1191_run : box36647_15_gram1187_right.bind (run row36647Orientation.signs 11 0x542142a6a465a26521546542425121a942a6a465a964) = box36647_15_gram1191_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x542142a6a465a26521546542425121a942a6a465a964 box36647_15_gram1191_run0_eq (box36647_15_gram1191_run8_eq)

def box36647_15_gram1191 : Tree 11 := .close 11 0x542142a6a465a26521546542425121a942a6a465a964
private theorem box36647_15_gram1191_checked : box36647_15_gram1191.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1187_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1191_run (by decide +kernel)

def box36647_15_gram1187 : Tree 11 := .split 3 0x91549564a451 4 6 (-164259653656738) box36647_15_gram1188 box36647_15_gram1191
private theorem box36647_15_gram1187_checked : box36647_15_gram1187.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1185_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1187_run box36647_15_gram1187_left_eq box36647_15_gram1187_right_eq box36647_15_gram1188_checked box36647_15_gram1191_checked

def box36647_15_gram1185 : Tree 11 := .split 1 0xa265 4 5 (115145091884018) box36647_15_gram1186 box36647_15_gram1187
private theorem box36647_15_gram1185_checked : box36647_15_gram1185.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1181_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1185_run box36647_15_gram1185_left_eq box36647_15_gram1185_right_eq box36647_15_gram1186_checked box36647_15_gram1187_checked

def box36647_15_gram1181 : Tree 11 := .split 0 0x0 5 6 (78309170554478) box36647_15_gram1182 box36647_15_gram1185
theorem box36647_15_gram1181_checked : box36647_15_gram1181.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1111_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1181_run box36647_15_gram1181_left_eq box36647_15_gram1181_right_eq box36647_15_gram1182_checked box36647_15_gram1185_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
