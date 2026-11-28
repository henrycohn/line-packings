module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_11_gram1172_run : box17503_11_gram1171_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1171_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1171_left

private def box17503_11_gram1172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1171_left 0 0 8 10 (-74612961007905) false).map Grid.toRows)
private def box17503_11_gram1172_left : Option (Grid 11) := box17503_11_gram1172_leftRows.map Grid.ofRows
private theorem box17503_11_gram1172_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1171_left 0 0 8 10 (-74612961007905) false = box17503_11_gram1172_left := by decide +kernel

private def box17503_11_gram1172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1171_left 0 0 8 10 (-74612961007905) true).map Grid.toRows)
private def box17503_11_gram1172_right : Option (Grid 11) := box17503_11_gram1172_rightRows.map Grid.ofRows
private theorem box17503_11_gram1172_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1171_left 0 0 8 10 (-74612961007905) true = box17503_11_gram1172_right := by decide +kernel

private theorem box17503_11_gram1173_run : box17503_11_gram1172_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1172_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1172_left

private def box17503_11_gram1173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1172_left 0 0 1 8 (126722505192529) false).map Grid.toRows)
private def box17503_11_gram1173_left : Option (Grid 11) := box17503_11_gram1173_leftRows.map Grid.ofRows
private theorem box17503_11_gram1173_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1172_left 0 0 1 8 (126722505192529) false = box17503_11_gram1173_left := by decide +kernel

private def box17503_11_gram1173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1172_left 0 0 1 8 (126722505192529) true).map Grid.toRows)
private def box17503_11_gram1173_right : Option (Grid 11) := box17503_11_gram1173_rightRows.map Grid.ofRows
private theorem box17503_11_gram1173_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1172_left 0 0 1 8 (126722505192529) true = box17503_11_gram1173_right := by decide +kernel

private def box17503_11_gram1174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1173_left.bind (run row17503Orientation.signs 8 0x90419184408184a051a85183a08153a8a08384a1a3818031))).map Grid.toRows)
private def box17503_11_gram1174_run0 : Option (Grid 11) := box17503_11_gram1174_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1174_run0_eq : (box17503_11_gram1173_left.bind (run row17503Orientation.signs 8 0x90419184408184a051a85183a08153a8a08384a1a3818031)) = box17503_11_gram1174_run0 := by decide +kernel

private def box17503_11_gram1174_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1174_run0.bind (run row17503Orientation.signs 4 0x90419184408184a0))).map Grid.toRows)
private def box17503_11_gram1174_run8 : Option (Grid 11) := box17503_11_gram1174_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1174_run8_eq : (box17503_11_gram1174_run0.bind (run row17503Orientation.signs 4 0x90419184408184a0)) = box17503_11_gram1174_run8 := by decide +kernel

private theorem box17503_11_gram1174_run : box17503_11_gram1173_left.bind (run row17503Orientation.signs 12 0x90419184408184a051a85183a08153a8a08384a1a3818031) = box17503_11_gram1174_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x90419184408184a051a85183a08153a8a08384a1a3818031 box17503_11_gram1174_run0_eq (box17503_11_gram1174_run8_eq)

private def box17503_11_gram1174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1174_run8 0 0 1 10 (112041907122222) false).map Grid.toRows)
private def box17503_11_gram1174_left : Option (Grid 11) := box17503_11_gram1174_leftRows.map Grid.ofRows
private theorem box17503_11_gram1174_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1174_run8 0 0 1 10 (112041907122222) false = box17503_11_gram1174_left := by decide +kernel

private def box17503_11_gram1174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1174_run8 0 0 1 10 (112041907122222) true).map Grid.toRows)
private def box17503_11_gram1174_right : Option (Grid 11) := box17503_11_gram1174_rightRows.map Grid.ofRows
private theorem box17503_11_gram1174_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1174_run8 0 0 1 10 (112041907122222) true = box17503_11_gram1174_right := by decide +kernel

private def box17503_11_gram1175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1174_left.bind (run row17503Orientation.signs 8 0x92769285728575a1978182a0958050a8a087a285718387a1908182a075a8a2859184908487a384a182a1a381a081a25184a0))).map Grid.toRows)
private def box17503_11_gram1175_run0 : Option (Grid 11) := box17503_11_gram1175_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1175_run0_eq : (box17503_11_gram1174_left.bind (run row17503Orientation.signs 8 0x92769285728575a1978182a0958050a8a087a285718387a1908182a075a8a2859184908487a384a182a1a381a081a25184a0)) = box17503_11_gram1175_run0 := by decide +kernel

private def box17503_11_gram1175_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1175_run0.bind (run row17503Orientation.signs 8 0x92769285728575a1978182a0958050a8a087a285718387a1908182a075a8a2859184))).map Grid.toRows)
private def box17503_11_gram1175_run8 : Option (Grid 11) := box17503_11_gram1175_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1175_run8_eq : (box17503_11_gram1175_run0.bind (run row17503Orientation.signs 8 0x92769285728575a1978182a0958050a8a087a285718387a1908182a075a8a2859184)) = box17503_11_gram1175_run8 := by decide +kernel

private def box17503_11_gram1175_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1175_run8.bind (run row17503Orientation.signs 8 0x92769285728575a1978182a0958050a8a087))).map Grid.toRows)
private def box17503_11_gram1175_run16 : Option (Grid 11) := box17503_11_gram1175_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1175_run16_eq : (box17503_11_gram1175_run8.bind (run row17503Orientation.signs 8 0x92769285728575a1978182a0958050a8a087)) = box17503_11_gram1175_run16 := by decide +kernel

private def box17503_11_gram1175_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1175_run16.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_11_gram1175_run24 : Option (Grid 11) := box17503_11_gram1175_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1175_run24_eq : (box17503_11_gram1175_run16.bind (run row17503Orientation.signs 1 0x9276)) = box17503_11_gram1175_run24 := by decide +kernel

private theorem box17503_11_gram1175_run : box17503_11_gram1174_left.bind (run row17503Orientation.signs 25 0x92769285728575a1978182a0958050a8a087a285718387a1908182a075a8a2859184908487a384a182a1a381a081a25184a0) = box17503_11_gram1175_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x92769285728575a1978182a0958050a8a087a285718387a1908182a075a8a2859184908487a384a182a1a381a081a25184a0 box17503_11_gram1175_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x92769285728575a1978182a0958050a8a087a285718387a1908182a075a8a2859184 box17503_11_gram1175_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x92769285728575a1978182a0958050a8a087 box17503_11_gram1175_run16_eq (box17503_11_gram1175_run24_eq)))

def box17503_11_gram1175 : Tree 11 := .close 25 0x92769285728575a1978182a0958050a8a087a285718387a1908182a075a8a2859184908487a384a182a1a381a081a25184a0
private theorem box17503_11_gram1175_checked : box17503_11_gram1175.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1174_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1175_run (by decide +kernel)

private def box17503_11_gram1176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1174_right.bind (run row17503Orientation.signs 8 0x976297a192a172a121a09180a940a9207296a285905292a1a981408182a021a09580a2859184908484a082a0a285408184a082a0a25151a850a8a041))).map Grid.toRows)
private def box17503_11_gram1176_run0 : Option (Grid 11) := box17503_11_gram1176_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1176_run0_eq : (box17503_11_gram1174_right.bind (run row17503Orientation.signs 8 0x976297a192a172a121a09180a940a9207296a285905292a1a981408182a021a09580a2859184908484a082a0a285408184a082a0a25151a850a8a041)) = box17503_11_gram1176_run0 := by decide +kernel

private def box17503_11_gram1176_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1176_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a121a09180a940a9207296a285905292a1a981408182a021a09580a2859184908484a082a0))).map Grid.toRows)
private def box17503_11_gram1176_run8 : Option (Grid 11) := box17503_11_gram1176_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1176_run8_eq : (box17503_11_gram1176_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a121a09180a940a9207296a285905292a1a981408182a021a09580a2859184908484a082a0)) = box17503_11_gram1176_run8 := by decide +kernel

private def box17503_11_gram1176_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1176_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a121a09180a940a9207296a285905292a1a9814081))).map Grid.toRows)
private def box17503_11_gram1176_run16 : Option (Grid 11) := box17503_11_gram1176_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1176_run16_eq : (box17503_11_gram1176_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a121a09180a940a9207296a285905292a1a9814081)) = box17503_11_gram1176_run16 := by decide +kernel

private def box17503_11_gram1176_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1176_run16.bind (run row17503Orientation.signs 6 0x976297a192a172a121a09180))).map Grid.toRows)
private def box17503_11_gram1176_run24 : Option (Grid 11) := box17503_11_gram1176_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1176_run24_eq : (box17503_11_gram1176_run16.bind (run row17503Orientation.signs 6 0x976297a192a172a121a09180)) = box17503_11_gram1176_run24 := by decide +kernel

private theorem box17503_11_gram1176_run : box17503_11_gram1174_right.bind (run row17503Orientation.signs 30 0x976297a192a172a121a09180a940a9207296a285905292a1a981408182a021a09580a2859184908484a082a0a285408184a082a0a25151a850a8a041) = box17503_11_gram1176_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x976297a192a172a121a09180a940a9207296a285905292a1a981408182a021a09580a2859184908484a082a0a285408184a082a0a25151a850a8a041 box17503_11_gram1176_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x976297a192a172a121a09180a940a9207296a285905292a1a981408182a021a09580a2859184908484a082a0 box17503_11_gram1176_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x976297a192a172a121a09180a940a9207296a285905292a1a9814081 box17503_11_gram1176_run16_eq (box17503_11_gram1176_run24_eq)))

def box17503_11_gram1176 : Tree 11 := .close 30 0x976297a192a172a121a09180a940a9207296a285905292a1a981408182a021a09580a2859184908484a082a0a285408184a082a0a25151a850a8a041
private theorem box17503_11_gram1176_checked : box17503_11_gram1176.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1174_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1176_run (by decide +kernel)

def box17503_11_gram1174 : Tree 11 := .split 12 0x90419184408184a051a85183a08153a8a08384a1a3818031 1 10 (112041907122222) box17503_11_gram1175 box17503_11_gram1176
private theorem box17503_11_gram1174_checked : box17503_11_gram1174.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1173_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1174_run box17503_11_gram1174_left_eq box17503_11_gram1174_right_eq box17503_11_gram1175_checked box17503_11_gram1176_checked

private def box17503_11_gram1177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1173_right.bind (run row17503Orientation.signs 3 0xa083a3818031))).map Grid.toRows)
private def box17503_11_gram1177_run0 : Option (Grid 11) := box17503_11_gram1177_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1177_run0_eq : (box17503_11_gram1173_right.bind (run row17503Orientation.signs 3 0xa083a3818031)) = box17503_11_gram1177_run0 := by decide +kernel

private theorem box17503_11_gram1177_run : box17503_11_gram1173_right.bind (run row17503Orientation.signs 3 0xa083a3818031) = box17503_11_gram1177_run0 :=
  box17503_11_gram1177_run0_eq

private def box17503_11_gram1177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1177_run0 0 0 1 10 (112041907122222) false).map Grid.toRows)
private def box17503_11_gram1177_left : Option (Grid 11) := box17503_11_gram1177_leftRows.map Grid.ofRows
private theorem box17503_11_gram1177_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1177_run0 0 0 1 10 (112041907122222) false = box17503_11_gram1177_left := by decide +kernel

private def box17503_11_gram1177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1177_run0 0 0 1 10 (112041907122222) true).map Grid.toRows)
private def box17503_11_gram1177_right : Option (Grid 11) := box17503_11_gram1177_rightRows.map Grid.ofRows
private theorem box17503_11_gram1177_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1177_run0 0 0 1 10 (112041907122222) true = box17503_11_gram1177_right := by decide +kernel

private def box17503_11_gram1178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1177_left.bind (run row17503Orientation.signs 8 0x9183934232404298927692a172a142a1a98197814381408182a042a021a0a285918484a082a0a28582a0a28582a0a08787a187a582a575a14081a25175a851a887a384a1a381a081a371))).map Grid.toRows)
private def box17503_11_gram1178_run0 : Option (Grid 11) := box17503_11_gram1178_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1178_run0_eq : (box17503_11_gram1177_left.bind (run row17503Orientation.signs 8 0x9183934232404298927692a172a142a1a98197814381408182a042a021a0a285918484a082a0a28582a0a28582a0a08787a187a582a575a14081a25175a851a887a384a1a381a081a371)) = box17503_11_gram1178_run0 := by decide +kernel

private def box17503_11_gram1178_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1178_run0.bind (run row17503Orientation.signs 8 0x9183934232404298927692a172a142a1a98197814381408182a042a021a0a285918484a082a0a28582a0a28582a0a08787a187a582a575a14081))).map Grid.toRows)
private def box17503_11_gram1178_run8 : Option (Grid 11) := box17503_11_gram1178_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1178_run8_eq : (box17503_11_gram1178_run0.bind (run row17503Orientation.signs 8 0x9183934232404298927692a172a142a1a98197814381408182a042a021a0a285918484a082a0a28582a0a28582a0a08787a187a582a575a14081)) = box17503_11_gram1178_run8 := by decide +kernel

private def box17503_11_gram1178_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1178_run8.bind (run row17503Orientation.signs 8 0x9183934232404298927692a172a142a1a98197814381408182a042a021a0a285918484a082a0a28582a0))).map Grid.toRows)
private def box17503_11_gram1178_run16 : Option (Grid 11) := box17503_11_gram1178_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1178_run16_eq : (box17503_11_gram1178_run8.bind (run row17503Orientation.signs 8 0x9183934232404298927692a172a142a1a98197814381408182a042a021a0a285918484a082a0a28582a0)) = box17503_11_gram1178_run16 := by decide +kernel

private def box17503_11_gram1178_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1178_run16.bind (run row17503Orientation.signs 8 0x9183934232404298927692a172a142a1a98197814381408182a0))).map Grid.toRows)
private def box17503_11_gram1178_run24 : Option (Grid 11) := box17503_11_gram1178_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1178_run24_eq : (box17503_11_gram1178_run16.bind (run row17503Orientation.signs 8 0x9183934232404298927692a172a142a1a98197814381408182a0)) = box17503_11_gram1178_run24 := by decide +kernel

private def box17503_11_gram1178_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1178_run24.bind (run row17503Orientation.signs 5 0x91839342324042989276))).map Grid.toRows)
private def box17503_11_gram1178_run32 : Option (Grid 11) := box17503_11_gram1178_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1178_run32_eq : (box17503_11_gram1178_run24.bind (run row17503Orientation.signs 5 0x91839342324042989276)) = box17503_11_gram1178_run32 := by decide +kernel

private theorem box17503_11_gram1178_run : box17503_11_gram1177_left.bind (run row17503Orientation.signs 37 0x9183934232404298927692a172a142a1a98197814381408182a042a021a0a285918484a082a0a28582a0a28582a0a08787a187a582a575a14081a25175a851a887a384a1a381a081a371) = box17503_11_gram1178_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x9183934232404298927692a172a142a1a98197814381408182a042a021a0a285918484a082a0a28582a0a28582a0a08787a187a582a575a14081a25175a851a887a384a1a381a081a371 box17503_11_gram1178_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x9183934232404298927692a172a142a1a98197814381408182a042a021a0a285918484a082a0a28582a0a28582a0a08787a187a582a575a14081 box17503_11_gram1178_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x9183934232404298927692a172a142a1a98197814381408182a042a021a0a285918484a082a0a28582a0 box17503_11_gram1178_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x9183934232404298927692a172a142a1a98197814381408182a0 box17503_11_gram1178_run24_eq (box17503_11_gram1178_run32_eq))))

def box17503_11_gram1178 : Tree 11 := .close 37 0x9183934232404298927692a172a142a1a98197814381408182a042a021a0a285918484a082a0a28582a0a28582a0a08787a187a582a575a14081a25175a851a887a384a1a381a081a371
private theorem box17503_11_gram1178_checked : box17503_11_gram1178.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1177_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1178_run (by decide +kernel)

private def box17503_11_gram1179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1177_right.bind (run row17503Orientation.signs 3 0x408151a484a1))).map Grid.toRows)
private def box17503_11_gram1179_run0 : Option (Grid 11) := box17503_11_gram1179_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1179_run0_eq : (box17503_11_gram1177_right.bind (run row17503Orientation.signs 3 0x408151a484a1)) = box17503_11_gram1179_run0 := by decide +kernel

private theorem box17503_11_gram1179_run : box17503_11_gram1177_right.bind (run row17503Orientation.signs 3 0x408151a484a1) = box17503_11_gram1179_run0 :=
  box17503_11_gram1179_run0_eq

private def box17503_11_gram1179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1179_run0 0 0 8 10 (-87089276379344) false).map Grid.toRows)
private def box17503_11_gram1179_left : Option (Grid 11) := box17503_11_gram1179_leftRows.map Grid.ofRows
private theorem box17503_11_gram1179_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1179_run0 0 0 8 10 (-87089276379344) false = box17503_11_gram1179_left := by decide +kernel

private def box17503_11_gram1179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1179_run0 0 0 8 10 (-87089276379344) true).map Grid.toRows)
private def box17503_11_gram1179_right : Option (Grid 11) := box17503_11_gram1179_rightRows.map Grid.ofRows
private theorem box17503_11_gram1179_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1179_run0 0 0 8 10 (-87089276379344) true = box17503_11_gram1179_right := by decide +kernel

private def box17503_11_gram1180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1179_left.bind (run row17503Orientation.signs 8 0xa28582a0a285904182a0a25151a8918484a1a081))).map Grid.toRows)
private def box17503_11_gram1180_run0 : Option (Grid 11) := box17503_11_gram1180_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1180_run0_eq : (box17503_11_gram1179_left.bind (run row17503Orientation.signs 8 0xa28582a0a285904182a0a25151a8918484a1a081)) = box17503_11_gram1180_run0 := by decide +kernel

private def box17503_11_gram1180_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1180_run0.bind (run row17503Orientation.signs 2 0xa28582a0))).map Grid.toRows)
private def box17503_11_gram1180_run8 : Option (Grid 11) := box17503_11_gram1180_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1180_run8_eq : (box17503_11_gram1180_run0.bind (run row17503Orientation.signs 2 0xa28582a0)) = box17503_11_gram1180_run8 := by decide +kernel

private theorem box17503_11_gram1180_run : box17503_11_gram1179_left.bind (run row17503Orientation.signs 10 0xa28582a0a285904182a0a25151a8918484a1a081) = box17503_11_gram1180_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa28582a0a285904182a0a25151a8918484a1a081 box17503_11_gram1180_run0_eq (box17503_11_gram1180_run8_eq)

private def box17503_11_gram1180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1180_run8 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram1180_left : Option (Grid 11) := box17503_11_gram1180_leftRows.map Grid.ofRows
private theorem box17503_11_gram1180_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1180_run8 0 0 1 8 (138831440114157) false = box17503_11_gram1180_left := by decide +kernel

private def box17503_11_gram1180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1180_run8 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram1180_right : Option (Grid 11) := box17503_11_gram1180_rightRows.map Grid.ofRows
private theorem box17503_11_gram1180_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1180_run8 0 0 1 8 (138831440114157) true = box17503_11_gram1180_right := by decide +kernel

private def box17503_11_gram1181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1180_left.bind (run row17503Orientation.signs 8 0x8094905292a1a98121a0958050a89184908484a1a08140818031))).map Grid.toRows)
private def box17503_11_gram1181_run0 : Option (Grid 11) := box17503_11_gram1181_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1181_run0_eq : (box17503_11_gram1180_left.bind (run row17503Orientation.signs 8 0x8094905292a1a98121a0958050a89184908484a1a08140818031)) = box17503_11_gram1181_run0 := by decide +kernel

private def box17503_11_gram1181_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1181_run0.bind (run row17503Orientation.signs 5 0x8094905292a1a98121a0))).map Grid.toRows)
private def box17503_11_gram1181_run8 : Option (Grid 11) := box17503_11_gram1181_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1181_run8_eq : (box17503_11_gram1181_run0.bind (run row17503Orientation.signs 5 0x8094905292a1a98121a0)) = box17503_11_gram1181_run8 := by decide +kernel

private theorem box17503_11_gram1181_run : box17503_11_gram1180_left.bind (run row17503Orientation.signs 13 0x8094905292a1a98121a0958050a89184908484a1a08140818031) = box17503_11_gram1181_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x8094905292a1a98121a0958050a89184908484a1a08140818031 box17503_11_gram1181_run0_eq (box17503_11_gram1181_run8_eq)

def box17503_11_gram1181 : Tree 11 := .close 13 0x8094905292a1a98121a0958050a89184908484a1a08140818031
private theorem box17503_11_gram1181_checked : box17503_11_gram1181.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1180_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1181_run (by decide +kernel)

private def box17503_11_gram1182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1180_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a0958050a89184908484a1a0818031))).map Grid.toRows)
private def box17503_11_gram1182_run0 : Option (Grid 11) := box17503_11_gram1182_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1182_run0_eq : (box17503_11_gram1180_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a0958050a89184908484a1a0818031)) = box17503_11_gram1182_run0 := by decide +kernel

private def box17503_11_gram1182_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1182_run0.bind (run row17503Orientation.signs 6 0x809490a2905292a1a9814081))).map Grid.toRows)
private def box17503_11_gram1182_run8 : Option (Grid 11) := box17503_11_gram1182_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1182_run8_eq : (box17503_11_gram1182_run0.bind (run row17503Orientation.signs 6 0x809490a2905292a1a9814081)) = box17503_11_gram1182_run8 := by decide +kernel

private theorem box17503_11_gram1182_run : box17503_11_gram1180_right.bind (run row17503Orientation.signs 14 0x809490a2905292a1a981408121a0958050a89184908484a1a0818031) = box17503_11_gram1182_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x809490a2905292a1a981408121a0958050a89184908484a1a0818031 box17503_11_gram1182_run0_eq (box17503_11_gram1182_run8_eq)

def box17503_11_gram1182 : Tree 11 := .close 14 0x809490a2905292a1a981408121a0958050a89184908484a1a0818031
private theorem box17503_11_gram1182_checked : box17503_11_gram1182.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1180_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1182_run (by decide +kernel)

def box17503_11_gram1180 : Tree 11 := .split 10 0xa28582a0a285904182a0a25151a8918484a1a081 1 8 (138831440114157) box17503_11_gram1181 box17503_11_gram1182
private theorem box17503_11_gram1180_checked : box17503_11_gram1180.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1179_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1180_run box17503_11_gram1180_left_eq box17503_11_gram1180_right_eq box17503_11_gram1181_checked box17503_11_gram1182_checked

private def box17503_11_gram1183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1179_right.bind (run row17503Orientation.signs 8 0xa092a94292a142a19081a941a9212130a920321042989276a28521a48294924391a2905292a172a142a1a98197819381438121a0324042989276a2859184908492a172a1a9819781408184a082a042a021a0a28591844381408182a0a28584a082a087a14081a251904151a850a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_11_gram1183_run0 : Option (Grid 11) := box17503_11_gram1183_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1183_run0_eq : (box17503_11_gram1179_right.bind (run row17503Orientation.signs 8 0xa092a94292a142a19081a941a9212130a920321042989276a28521a48294924391a2905292a172a142a1a98197819381438121a0324042989276a2859184908492a172a1a9819781408184a082a042a021a0a28591844381408182a0a28584a082a087a14081a251904151a850a8918487a384a1a381a081)) = box17503_11_gram1183_run0 := by decide +kernel

private def box17503_11_gram1183_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1183_run0.bind (run row17503Orientation.signs 8 0xa092a94292a142a19081a941a9212130a920321042989276a28521a48294924391a2905292a172a142a1a98197819381438121a0324042989276a2859184908492a172a1a9819781408184a082a042a021a0a28591844381408182a0a28584a082a087a14081a251))).map Grid.toRows)
private def box17503_11_gram1183_run8 : Option (Grid 11) := box17503_11_gram1183_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1183_run8_eq : (box17503_11_gram1183_run0.bind (run row17503Orientation.signs 8 0xa092a94292a142a19081a941a9212130a920321042989276a28521a48294924391a2905292a172a142a1a98197819381438121a0324042989276a2859184908492a172a1a9819781408184a082a042a021a0a28591844381408182a0a28584a082a087a14081a251)) = box17503_11_gram1183_run8 := by decide +kernel

private def box17503_11_gram1183_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1183_run8.bind (run row17503Orientation.signs 8 0xa092a94292a142a19081a941a9212130a920321042989276a28521a48294924391a2905292a172a142a1a98197819381438121a0324042989276a2859184908492a172a1a9819781408184a082a042a021a0a28591844381))).map Grid.toRows)
private def box17503_11_gram1183_run16 : Option (Grid 11) := box17503_11_gram1183_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1183_run16_eq : (box17503_11_gram1183_run8.bind (run row17503Orientation.signs 8 0xa092a94292a142a19081a941a9212130a920321042989276a28521a48294924391a2905292a172a142a1a98197819381438121a0324042989276a2859184908492a172a1a9819781408184a082a042a021a0a28591844381)) = box17503_11_gram1183_run16 := by decide +kernel

private def box17503_11_gram1183_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1183_run16.bind (run row17503Orientation.signs 8 0xa092a94292a142a19081a941a9212130a920321042989276a28521a48294924391a2905292a172a142a1a98197819381438121a0324042989276a2859184908492a172a1a9819781))).map Grid.toRows)
private def box17503_11_gram1183_run24 : Option (Grid 11) := box17503_11_gram1183_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1183_run24_eq : (box17503_11_gram1183_run16.bind (run row17503Orientation.signs 8 0xa092a94292a142a19081a941a9212130a920321042989276a28521a48294924391a2905292a172a142a1a98197819381438121a0324042989276a2859184908492a172a1a9819781)) = box17503_11_gram1183_run24 := by decide +kernel

private def box17503_11_gram1183_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1183_run24.bind (run row17503Orientation.signs 8 0xa092a94292a142a19081a941a9212130a920321042989276a28521a48294924391a2905292a172a142a1a98197819381438121a032404298))).map Grid.toRows)
private def box17503_11_gram1183_run32 : Option (Grid 11) := box17503_11_gram1183_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1183_run32_eq : (box17503_11_gram1183_run24.bind (run row17503Orientation.signs 8 0xa092a94292a142a19081a941a9212130a920321042989276a28521a48294924391a2905292a172a142a1a98197819381438121a032404298)) = box17503_11_gram1183_run32 := by decide +kernel

private def box17503_11_gram1183_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1183_run32.bind (run row17503Orientation.signs 8 0xa092a94292a142a19081a941a9212130a920321042989276a28521a48294924391a2905292a172a1))).map Grid.toRows)
private def box17503_11_gram1183_run40 : Option (Grid 11) := box17503_11_gram1183_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1183_run40_eq : (box17503_11_gram1183_run32.bind (run row17503Orientation.signs 8 0xa092a94292a142a19081a941a9212130a920321042989276a28521a48294924391a2905292a172a1)) = box17503_11_gram1183_run40 := by decide +kernel

private def box17503_11_gram1183_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1183_run40.bind (run row17503Orientation.signs 8 0xa092a94292a142a19081a941a9212130a920321042989276))).map Grid.toRows)
private def box17503_11_gram1183_run48 : Option (Grid 11) := box17503_11_gram1183_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1183_run48_eq : (box17503_11_gram1183_run40.bind (run row17503Orientation.signs 8 0xa092a94292a142a19081a941a9212130a920321042989276)) = box17503_11_gram1183_run48 := by decide +kernel

private def box17503_11_gram1183_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1183_run48.bind (run row17503Orientation.signs 4 0xa092a94292a142a1))).map Grid.toRows)
private def box17503_11_gram1183_run56 : Option (Grid 11) := box17503_11_gram1183_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1183_run56_eq : (box17503_11_gram1183_run48.bind (run row17503Orientation.signs 4 0xa092a94292a142a1)) = box17503_11_gram1183_run56 := by decide +kernel

private theorem box17503_11_gram1183_run : box17503_11_gram1179_right.bind (run row17503Orientation.signs 60 0xa092a94292a142a19081a941a9212130a920321042989276a28521a48294924391a2905292a172a142a1a98197819381438121a0324042989276a2859184908492a172a1a9819781408184a082a042a021a0a28591844381408182a0a28584a082a087a14081a251904151a850a8918487a384a1a381a081) = box17503_11_gram1183_run56 :=
  run_from_eq row17503Orientation.signs 8 52 0xa092a94292a142a19081a941a9212130a920321042989276a28521a48294924391a2905292a172a142a1a98197819381438121a0324042989276a2859184908492a172a1a9819781408184a082a042a021a0a28591844381408182a0a28584a082a087a14081a251904151a850a8918487a384a1a381a081 box17503_11_gram1183_run0_eq (run_from_eq row17503Orientation.signs 8 44 0xa092a94292a142a19081a941a9212130a920321042989276a28521a48294924391a2905292a172a142a1a98197819381438121a0324042989276a2859184908492a172a1a9819781408184a082a042a021a0a28591844381408182a0a28584a082a087a14081a251 box17503_11_gram1183_run8_eq (run_from_eq row17503Orientation.signs 8 36 0xa092a94292a142a19081a941a9212130a920321042989276a28521a48294924391a2905292a172a142a1a98197819381438121a0324042989276a2859184908492a172a1a9819781408184a082a042a021a0a28591844381 box17503_11_gram1183_run16_eq (run_from_eq row17503Orientation.signs 8 28 0xa092a94292a142a19081a941a9212130a920321042989276a28521a48294924391a2905292a172a142a1a98197819381438121a0324042989276a2859184908492a172a1a9819781 box17503_11_gram1183_run24_eq (run_from_eq row17503Orientation.signs 8 20 0xa092a94292a142a19081a941a9212130a920321042989276a28521a48294924391a2905292a172a142a1a98197819381438121a032404298 box17503_11_gram1183_run32_eq (run_from_eq row17503Orientation.signs 8 12 0xa092a94292a142a19081a941a9212130a920321042989276a28521a48294924391a2905292a172a1 box17503_11_gram1183_run40_eq (run_from_eq row17503Orientation.signs 8 4 0xa092a94292a142a19081a941a9212130a920321042989276 box17503_11_gram1183_run48_eq (box17503_11_gram1183_run56_eq)))))))

def box17503_11_gram1183 : Tree 11 := .close 60 0xa092a94292a142a19081a941a9212130a920321042989276a28521a48294924391a2905292a172a142a1a98197819381438121a0324042989276a2859184908492a172a1a9819781408184a082a042a021a0a28591844381408182a0a28584a082a087a14081a251904151a850a8918487a384a1a381a081
private theorem box17503_11_gram1183_checked : box17503_11_gram1183.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1179_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1183_run (by decide +kernel)

def box17503_11_gram1179 : Tree 11 := .split 3 0x408151a484a1 8 10 (-87089276379344) box17503_11_gram1180 box17503_11_gram1183
private theorem box17503_11_gram1179_checked : box17503_11_gram1179.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1177_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1179_run box17503_11_gram1179_left_eq box17503_11_gram1179_right_eq box17503_11_gram1180_checked box17503_11_gram1183_checked

def box17503_11_gram1177 : Tree 11 := .split 3 0xa083a3818031 1 10 (112041907122222) box17503_11_gram1178 box17503_11_gram1179
private theorem box17503_11_gram1177_checked : box17503_11_gram1177.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1173_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1177_run box17503_11_gram1177_left_eq box17503_11_gram1177_right_eq box17503_11_gram1178_checked box17503_11_gram1179_checked

def box17503_11_gram1173 : Tree 11 := .split 0 0x0 1 8 (126722505192529) box17503_11_gram1174 box17503_11_gram1177
private theorem box17503_11_gram1173_checked : box17503_11_gram1173.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1172_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1173_run box17503_11_gram1173_left_eq box17503_11_gram1173_right_eq box17503_11_gram1174_checked box17503_11_gram1177_checked

private def box17503_11_gram1184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1172_right.bind (run row17503Orientation.signs 2 0xa083a381))).map Grid.toRows)
private def box17503_11_gram1184_run0 : Option (Grid 11) := box17503_11_gram1184_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1184_run0_eq : (box17503_11_gram1172_right.bind (run row17503Orientation.signs 2 0xa083a381)) = box17503_11_gram1184_run0 := by decide +kernel

private theorem box17503_11_gram1184_run : box17503_11_gram1172_right.bind (run row17503Orientation.signs 2 0xa083a381) = box17503_11_gram1184_run0 :=
  box17503_11_gram1184_run0_eq

private def box17503_11_gram1184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1184_run0 0 0 1 8 (126722505192529) false).map Grid.toRows)
private def box17503_11_gram1184_left : Option (Grid 11) := box17503_11_gram1184_leftRows.map Grid.ofRows
private theorem box17503_11_gram1184_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1184_run0 0 0 1 8 (126722505192529) false = box17503_11_gram1184_left := by decide +kernel

private def box17503_11_gram1184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1184_run0 0 0 1 8 (126722505192529) true).map Grid.toRows)
private def box17503_11_gram1184_right : Option (Grid 11) := box17503_11_gram1184_rightRows.map Grid.ofRows
private theorem box17503_11_gram1184_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1184_run0 0 0 1 8 (126722505192529) true = box17503_11_gram1184_right := by decide +kernel

private def box17503_11_gram1185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1184_left.bind (run row17503Orientation.signs 4 0x51a050a8a0818031))).map Grid.toRows)
private def box17503_11_gram1185_run0 : Option (Grid 11) := box17503_11_gram1185_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1185_run0_eq : (box17503_11_gram1184_left.bind (run row17503Orientation.signs 4 0x51a050a8a0818031)) = box17503_11_gram1185_run0 := by decide +kernel

private theorem box17503_11_gram1185_run : box17503_11_gram1184_left.bind (run row17503Orientation.signs 4 0x51a050a8a0818031) = box17503_11_gram1185_run0 :=
  box17503_11_gram1185_run0_eq

private def box17503_11_gram1185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1185_run0 0 0 1 10 (112041907122222) false).map Grid.toRows)
private def box17503_11_gram1185_left : Option (Grid 11) := box17503_11_gram1185_leftRows.map Grid.ofRows
private theorem box17503_11_gram1185_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1185_run0 0 0 1 10 (112041907122222) false = box17503_11_gram1185_left := by decide +kernel

private def box17503_11_gram1185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1185_run0 0 0 1 10 (112041907122222) true).map Grid.toRows)
private def box17503_11_gram1185_right : Option (Grid 11) := box17503_11_gram1185_rightRows.map Grid.ofRows
private theorem box17503_11_gram1185_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1185_run0 0 0 1 10 (112041907122222) true = box17503_11_gram1185_right := by decide +kernel

private def box17503_11_gram1186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1185_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381))).map Grid.toRows)
private def box17503_11_gram1186_run0 : Option (Grid 11) := box17503_11_gram1186_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1186_run0_eq : (box17503_11_gram1185_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381)) = box17503_11_gram1186_run0 := by decide +kernel

private theorem box17503_11_gram1186_run : box17503_11_gram1185_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381) = box17503_11_gram1186_run0 :=
  box17503_11_gram1186_run0_eq

def box17503_11_gram1186 : Tree 11 := .close 4 0x817387a187a3a381
private theorem box17503_11_gram1186_checked : box17503_11_gram1186.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1185_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1186_run (by decide +kernel)

private def box17503_11_gram1187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1185_right.bind (run row17503Orientation.signs 8 0x9276728575a197818731923182a032a021a02130a310321075a85187a087918487a175a19381a25184a021a075a851a8918487a384a140a1a381a041))).map Grid.toRows)
private def box17503_11_gram1187_run0 : Option (Grid 11) := box17503_11_gram1187_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1187_run0_eq : (box17503_11_gram1185_right.bind (run row17503Orientation.signs 8 0x9276728575a197818731923182a032a021a02130a310321075a85187a087918487a175a19381a25184a021a075a851a8918487a384a140a1a381a041)) = box17503_11_gram1187_run0 := by decide +kernel

private def box17503_11_gram1187_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1187_run0.bind (run row17503Orientation.signs 8 0x9276728575a197818731923182a032a021a02130a310321075a85187a087918487a175a19381a25184a021a0))).map Grid.toRows)
private def box17503_11_gram1187_run8 : Option (Grid 11) := box17503_11_gram1187_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1187_run8_eq : (box17503_11_gram1187_run0.bind (run row17503Orientation.signs 8 0x9276728575a197818731923182a032a021a02130a310321075a85187a087918487a175a19381a25184a021a0)) = box17503_11_gram1187_run8 := by decide +kernel

private def box17503_11_gram1187_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1187_run8.bind (run row17503Orientation.signs 8 0x9276728575a197818731923182a032a021a02130a310321075a85187))).map Grid.toRows)
private def box17503_11_gram1187_run16 : Option (Grid 11) := box17503_11_gram1187_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1187_run16_eq : (box17503_11_gram1187_run8.bind (run row17503Orientation.signs 8 0x9276728575a197818731923182a032a021a02130a310321075a85187)) = box17503_11_gram1187_run16 := by decide +kernel

private def box17503_11_gram1187_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1187_run16.bind (run row17503Orientation.signs 6 0x9276728575a1978187319231))).map Grid.toRows)
private def box17503_11_gram1187_run24 : Option (Grid 11) := box17503_11_gram1187_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1187_run24_eq : (box17503_11_gram1187_run16.bind (run row17503Orientation.signs 6 0x9276728575a1978187319231)) = box17503_11_gram1187_run24 := by decide +kernel

private theorem box17503_11_gram1187_run : box17503_11_gram1185_right.bind (run row17503Orientation.signs 30 0x9276728575a197818731923182a032a021a02130a310321075a85187a087918487a175a19381a25184a021a075a851a8918487a384a140a1a381a041) = box17503_11_gram1187_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x9276728575a197818731923182a032a021a02130a310321075a85187a087918487a175a19381a25184a021a075a851a8918487a384a140a1a381a041 box17503_11_gram1187_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x9276728575a197818731923182a032a021a02130a310321075a85187a087918487a175a19381a25184a021a0 box17503_11_gram1187_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x9276728575a197818731923182a032a021a02130a310321075a85187 box17503_11_gram1187_run16_eq (box17503_11_gram1187_run24_eq)))

def box17503_11_gram1187 : Tree 11 := .close 30 0x9276728575a197818731923182a032a021a02130a310321075a85187a087918487a175a19381a25184a021a075a851a8918487a384a140a1a381a041
private theorem box17503_11_gram1187_checked : box17503_11_gram1187.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1185_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1187_run (by decide +kernel)

def box17503_11_gram1185 : Tree 11 := .split 4 0x51a050a8a0818031 1 10 (112041907122222) box17503_11_gram1186 box17503_11_gram1187
private theorem box17503_11_gram1185_checked : box17503_11_gram1185.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1184_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1185_run box17503_11_gram1185_left_eq box17503_11_gram1185_right_eq box17503_11_gram1186_checked box17503_11_gram1187_checked

private def box17503_11_gram1188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1184_right.bind (run row17503Orientation.signs 5 0x518353a8a381a0818031))).map Grid.toRows)
private def box17503_11_gram1188_run0 : Option (Grid 11) := box17503_11_gram1188_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1188_run0_eq : (box17503_11_gram1184_right.bind (run row17503Orientation.signs 5 0x518353a8a381a0818031)) = box17503_11_gram1188_run0 := by decide +kernel

private theorem box17503_11_gram1188_run : box17503_11_gram1184_right.bind (run row17503Orientation.signs 5 0x518353a8a381a0818031) = box17503_11_gram1188_run0 :=
  box17503_11_gram1188_run0_eq

private def box17503_11_gram1188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1188_run0 0 0 1 10 (112041907122222) false).map Grid.toRows)
private def box17503_11_gram1188_left : Option (Grid 11) := box17503_11_gram1188_leftRows.map Grid.ofRows
private theorem box17503_11_gram1188_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1188_run0 0 0 1 10 (112041907122222) false = box17503_11_gram1188_left := by decide +kernel

private def box17503_11_gram1188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1188_run0 0 0 1 10 (112041907122222) true).map Grid.toRows)
private def box17503_11_gram1188_right : Option (Grid 11) := box17503_11_gram1188_rightRows.map Grid.ofRows
private theorem box17503_11_gram1188_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1188_run0 0 0 1 10 (112041907122222) true = box17503_11_gram1188_right := by decide +kernel

private def box17503_11_gram1189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1188_left.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a97475a174a19781748184a082a0a0879184718387a14081a25175a851a887a384a1a381a081))).map Grid.toRows)
private def box17503_11_gram1189_run0 : Option (Grid 11) := box17503_11_gram1189_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1189_run0_eq : (box17503_11_gram1188_left.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a97475a174a19781748184a082a0a0879184718387a14081a25175a851a887a384a1a381a081)) = box17503_11_gram1189_run0 := by decide +kernel

private def box17503_11_gram1189_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1189_run0.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a97475a174a19781748184a082a0a0879184718387a1))).map Grid.toRows)
private def box17503_11_gram1189_run8 : Option (Grid 11) := box17503_11_gram1189_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1189_run8_eq : (box17503_11_gram1189_run0.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a97475a174a19781748184a082a0a0879184718387a1)) = box17503_11_gram1189_run8 := by decide +kernel

private def box17503_11_gram1189_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1189_run8.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a97475a174a1))).map Grid.toRows)
private def box17503_11_gram1189_run16 : Option (Grid 11) := box17503_11_gram1189_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1189_run16_eq : (box17503_11_gram1189_run8.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a97475a174a1)) = box17503_11_gram1189_run16 := by decide +kernel

private def box17503_11_gram1189_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1189_run16.bind (run row17503Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17503_11_gram1189_run24 : Option (Grid 11) := box17503_11_gram1189_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1189_run24_eq : (box17503_11_gram1189_run16.bind (run row17503Orientation.signs 1 0x3120)) = box17503_11_gram1189_run24 := by decide +kernel

private theorem box17503_11_gram1189_run : box17503_11_gram1188_left.bind (run row17503Orientation.signs 25 0x312021a99276a28572859184a97475a174a19781748184a082a0a0879184718387a14081a25175a851a887a384a1a381a081) = box17503_11_gram1189_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x312021a99276a28572859184a97475a174a19781748184a082a0a0879184718387a14081a25175a851a887a384a1a381a081 box17503_11_gram1189_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x312021a99276a28572859184a97475a174a19781748184a082a0a0879184718387a1 box17503_11_gram1189_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x312021a99276a28572859184a97475a174a1 box17503_11_gram1189_run16_eq (box17503_11_gram1189_run24_eq)))

def box17503_11_gram1189 : Tree 11 := .close 25 0x312021a99276a28572859184a97475a174a19781748184a082a0a0879184718387a14081a25175a851a887a384a1a381a081
private theorem box17503_11_gram1189_checked : box17503_11_gram1189.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1188_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1189_run (by decide +kernel)

private def box17503_11_gram1190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1188_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a25151a884a1a041))).map Grid.toRows)
private def box17503_11_gram1190_run0 : Option (Grid 11) := box17503_11_gram1190_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1190_run0_eq : (box17503_11_gram1188_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a25151a884a1a041)) = box17503_11_gram1190_run0 := by decide +kernel

private theorem box17503_11_gram1190_run : box17503_11_gram1188_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a25151a884a1a041) = box17503_11_gram1190_run0 :=
  box17503_11_gram1190_run0_eq

private def box17503_11_gram1190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1190_run0 0 0 8 10 (-62136645636466) false).map Grid.toRows)
private def box17503_11_gram1190_left : Option (Grid 11) := box17503_11_gram1190_leftRows.map Grid.ofRows
private theorem box17503_11_gram1190_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1190_run0 0 0 8 10 (-62136645636466) false = box17503_11_gram1190_left := by decide +kernel

private def box17503_11_gram1190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1190_run0 0 0 8 10 (-62136645636466) true).map Grid.toRows)
private def box17503_11_gram1190_right : Option (Grid 11) := box17503_11_gram1190_rightRows.map Grid.ofRows
private theorem box17503_11_gram1190_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1190_run0 0 0 8 10 (-62136645636466) true = box17503_11_gram1190_right := by decide +kernel

private def box17503_11_gram1191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1190_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a172a1a981978182a021a0a087a285918487a184a082a0a28587a3a381408182a0))).map Grid.toRows)
private def box17503_11_gram1191_run0 : Option (Grid 11) := box17503_11_gram1191_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1191_run0_eq : (box17503_11_gram1190_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a172a1a981978182a021a0a087a285918487a184a082a0a28587a3a381408182a0)) = box17503_11_gram1191_run0 := by decide +kernel

private def box17503_11_gram1191_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1191_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a172a1a981978182a021a0a087a2859184))).map Grid.toRows)
private def box17503_11_gram1191_run8 : Option (Grid 11) := box17503_11_gram1191_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1191_run8_eq : (box17503_11_gram1191_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a172a1a981978182a021a0a087a2859184)) = box17503_11_gram1191_run8 := by decide +kernel

private def box17503_11_gram1191_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1191_run8.bind (run row17503Orientation.signs 7 0x21a7219772969276a285976292a1))).map Grid.toRows)
private def box17503_11_gram1191_run16 : Option (Grid 11) := box17503_11_gram1191_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1191_run16_eq : (box17503_11_gram1191_run8.bind (run row17503Orientation.signs 7 0x21a7219772969276a285976292a1)) = box17503_11_gram1191_run16 := by decide +kernel

private theorem box17503_11_gram1191_run : box17503_11_gram1190_left.bind (run row17503Orientation.signs 23 0x21a7219772969276a285976292a172a1a981978182a021a0a087a285918487a184a082a0a28587a3a381408182a0) = box17503_11_gram1191_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x21a7219772969276a285976292a172a1a981978182a021a0a087a285918487a184a082a0a28587a3a381408182a0 box17503_11_gram1191_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x21a7219772969276a285976292a172a1a981978182a021a0a087a2859184 box17503_11_gram1191_run8_eq (box17503_11_gram1191_run16_eq))

def box17503_11_gram1191 : Tree 11 := .close 23 0x21a7219772969276a285976292a172a1a981978182a021a0a087a285918487a184a082a0a28587a3a381408182a0
private theorem box17503_11_gram1191_checked : box17503_11_gram1191.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1190_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1191_run (by decide +kernel)

private def box17503_11_gram1192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1190_right.bind (run row17503Orientation.signs 8 0x927692a172a1a981978121a0a087a2859184718387a184a082a0a28587a384a1a381a081408182a0))).map Grid.toRows)
private def box17503_11_gram1192_run0 : Option (Grid 11) := box17503_11_gram1192_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1192_run0_eq : (box17503_11_gram1190_right.bind (run row17503Orientation.signs 8 0x927692a172a1a981978121a0a087a2859184718387a184a082a0a28587a384a1a381a081408182a0)) = box17503_11_gram1192_run0 := by decide +kernel

private def box17503_11_gram1192_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1192_run0.bind (run row17503Orientation.signs 8 0x927692a172a1a981978121a0a087a2859184718387a184a0))).map Grid.toRows)
private def box17503_11_gram1192_run8 : Option (Grid 11) := box17503_11_gram1192_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1192_run8_eq : (box17503_11_gram1192_run0.bind (run row17503Orientation.signs 8 0x927692a172a1a981978121a0a087a2859184718387a184a0)) = box17503_11_gram1192_run8 := by decide +kernel

private def box17503_11_gram1192_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1192_run8.bind (run row17503Orientation.signs 4 0x927692a172a1a981))).map Grid.toRows)
private def box17503_11_gram1192_run16 : Option (Grid 11) := box17503_11_gram1192_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1192_run16_eq : (box17503_11_gram1192_run8.bind (run row17503Orientation.signs 4 0x927692a172a1a981)) = box17503_11_gram1192_run16 := by decide +kernel

private theorem box17503_11_gram1192_run : box17503_11_gram1190_right.bind (run row17503Orientation.signs 20 0x927692a172a1a981978121a0a087a2859184718387a184a082a0a28587a384a1a381a081408182a0) = box17503_11_gram1192_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x927692a172a1a981978121a0a087a2859184718387a184a082a0a28587a384a1a381a081408182a0 box17503_11_gram1192_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x927692a172a1a981978121a0a087a2859184718387a184a0 box17503_11_gram1192_run8_eq (box17503_11_gram1192_run16_eq))

def box17503_11_gram1192 : Tree 11 := .close 20 0x927692a172a1a981978121a0a087a2859184718387a184a082a0a28587a384a1a381a081408182a0
private theorem box17503_11_gram1192_checked : box17503_11_gram1192.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1190_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1192_run (by decide +kernel)

def box17503_11_gram1190 : Tree 11 := .split 8 0xa28582a0a28582a0a25151a884a1a041 8 10 (-62136645636466) box17503_11_gram1191 box17503_11_gram1192
private theorem box17503_11_gram1190_checked : box17503_11_gram1190.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1188_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1190_run box17503_11_gram1190_left_eq box17503_11_gram1190_right_eq box17503_11_gram1191_checked box17503_11_gram1192_checked

def box17503_11_gram1188 : Tree 11 := .split 5 0x518353a8a381a0818031 1 10 (112041907122222) box17503_11_gram1189 box17503_11_gram1190
private theorem box17503_11_gram1188_checked : box17503_11_gram1188.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1184_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1188_run box17503_11_gram1188_left_eq box17503_11_gram1188_right_eq box17503_11_gram1189_checked box17503_11_gram1190_checked

def box17503_11_gram1184 : Tree 11 := .split 2 0xa083a381 1 8 (126722505192529) box17503_11_gram1185 box17503_11_gram1188
private theorem box17503_11_gram1184_checked : box17503_11_gram1184.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1172_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1184_run box17503_11_gram1184_left_eq box17503_11_gram1184_right_eq box17503_11_gram1185_checked box17503_11_gram1188_checked

def box17503_11_gram1172 : Tree 11 := .split 0 0x0 8 10 (-74612961007905) box17503_11_gram1173 box17503_11_gram1184
theorem box17503_11_gram1172_checked : box17503_11_gram1172.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1171_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1172_run box17503_11_gram1172_left_eq box17503_11_gram1172_right_eq box17503_11_gram1173_checked box17503_11_gram1184_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
