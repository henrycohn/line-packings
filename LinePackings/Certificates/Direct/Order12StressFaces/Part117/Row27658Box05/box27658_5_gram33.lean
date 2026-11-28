module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box05.Bounds

/-! # Gram checks for row 27658 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram25_right.bind (run row27658Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27658_5_gram33_run0 : Option (Grid 12) := box27658_5_gram33_run0Rows.map Grid.ofRows
private theorem box27658_5_gram33_run0_eq : (box27658_5_gram25_right.bind (run row27658Orientation.signs 1 0x5471)) = box27658_5_gram33_run0 := by decide +kernel

private theorem box27658_5_gram33_run : box27658_5_gram25_right.bind (run row27658Orientation.signs 1 0x5471) = box27658_5_gram33_run0 :=
  box27658_5_gram33_run0_eq

private def box27658_5_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram33_run0 0 0 0 7 (77427599344693) false).map Grid.toRows)
private def box27658_5_gram33_left : Option (Grid 12) := box27658_5_gram33_leftRows.map Grid.ofRows
private theorem box27658_5_gram33_left_eq : splitChild? row27658Orientation.signs box27658_5_gram33_run0 0 0 0 7 (77427599344693) false = box27658_5_gram33_left := by decide +kernel

private def box27658_5_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram33_run0 0 0 0 7 (77427599344693) true).map Grid.toRows)
private def box27658_5_gram33_right : Option (Grid 12) := box27658_5_gram33_rightRows.map Grid.ofRows
private theorem box27658_5_gram33_right_eq : splitChild? row27658Orientation.signs box27658_5_gram33_run0 0 0 0 7 (77427599344693) true = box27658_5_gram33_right := by decide +kernel

private def box27658_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram33_left.bind (run row27658Orientation.signs 4 0xb384213032707310))).map Grid.toRows)
private def box27658_5_gram34_run0 : Option (Grid 12) := box27658_5_gram34_run0Rows.map Grid.ofRows
private theorem box27658_5_gram34_run0_eq : (box27658_5_gram33_left.bind (run row27658Orientation.signs 4 0xb384213032707310)) = box27658_5_gram34_run0 := by decide +kernel

private theorem box27658_5_gram34_run : box27658_5_gram33_left.bind (run row27658Orientation.signs 4 0xb384213032707310) = box27658_5_gram34_run0 :=
  box27658_5_gram34_run0_eq

private def box27658_5_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram34_run0 0 0 1 7 (-113198003868428) false).map Grid.toRows)
private def box27658_5_gram34_left : Option (Grid 12) := box27658_5_gram34_leftRows.map Grid.ofRows
private theorem box27658_5_gram34_left_eq : splitChild? row27658Orientation.signs box27658_5_gram34_run0 0 0 1 7 (-113198003868428) false = box27658_5_gram34_left := by decide +kernel

private def box27658_5_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram34_run0 0 0 1 7 (-113198003868428) true).map Grid.toRows)
private def box27658_5_gram34_right : Option (Grid 12) := box27658_5_gram34_rightRows.map Grid.ofRows
private theorem box27658_5_gram34_right_eq : splitChild? row27658Orientation.signs box27658_5_gram34_run0 0 0 1 7 (-113198003868428) true = box27658_5_gram34_right := by decide +kernel

private def box27658_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram34_left.bind (run row27658Orientation.signs 12 0x405150712130b08380735073547180715341437032707310))).map Grid.toRows)
private def box27658_5_gram35_run0 : Option (Grid 12) := box27658_5_gram35_run0Rows.map Grid.ofRows
private theorem box27658_5_gram35_run0_eq : (box27658_5_gram34_left.bind (run row27658Orientation.signs 12 0x405150712130b08380735073547180715341437032707310)) = box27658_5_gram35_run0 := by decide +kernel

private theorem box27658_5_gram35_run : box27658_5_gram34_left.bind (run row27658Orientation.signs 12 0x405150712130b08380735073547180715341437032707310) = box27658_5_gram35_run0 :=
  box27658_5_gram35_run0_eq

private def box27658_5_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram35_run0 0 0 0 7 (71583194833992) false).map Grid.toRows)
private def box27658_5_gram35_left : Option (Grid 12) := box27658_5_gram35_leftRows.map Grid.ofRows
private theorem box27658_5_gram35_left_eq : splitChild? row27658Orientation.signs box27658_5_gram35_run0 0 0 0 7 (71583194833992) false = box27658_5_gram35_left := by decide +kernel

private def box27658_5_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram35_run0 0 0 0 7 (71583194833992) true).map Grid.toRows)
private def box27658_5_gram35_right : Option (Grid 12) := box27658_5_gram35_rightRows.map Grid.ofRows
private theorem box27658_5_gram35_right_eq : splitChild? row27658Orientation.signs box27658_5_gram35_run0 0 0 0 7 (71583194833992) true = box27658_5_gram35_right := by decide +kernel

private def box27658_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram35_left.bind (run row27658Orientation.signs 32 0x21b8b2a5b593b1a2b352b152a152b281a296b2a5b593a952b352a950a296b2a5b593a0529270a9509540a296b3849073534143709270a95097409540b184b19390734051b2909270827091709740b384b08490738073a05243715271507140715021217097407310))).map Grid.toRows)
private def box27658_5_gram36_run0 : Option (Grid 12) := box27658_5_gram36_run0Rows.map Grid.ofRows
private theorem box27658_5_gram36_run0_eq : (box27658_5_gram35_left.bind (run row27658Orientation.signs 32 0x21b8b2a5b593b1a2b352b152a152b281a296b2a5b593a952b352a950a296b2a5b593a0529270a9509540a296b3849073534143709270a95097409540b184b19390734051b2909270827091709740b384b08490738073a05243715271507140715021217097407310)) = box27658_5_gram36_run0 := by decide +kernel

private def box27658_5_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram36_run0.bind (run row27658Orientation.signs 20 0x21b8b2a5b593b1a2b352b152a152b281a296b2a5b593a952b352a950a296b2a5b593a0529270a950))).map Grid.toRows)
private def box27658_5_gram36_run32 : Option (Grid 12) := box27658_5_gram36_run32Rows.map Grid.ofRows
private theorem box27658_5_gram36_run32_eq : (box27658_5_gram36_run0.bind (run row27658Orientation.signs 20 0x21b8b2a5b593b1a2b352b152a152b281a296b2a5b593a952b352a950a296b2a5b593a0529270a950)) = box27658_5_gram36_run32 := by decide +kernel

private theorem box27658_5_gram36_run : box27658_5_gram35_left.bind (run row27658Orientation.signs 52 0x21b8b2a5b593b1a2b352b152a152b281a296b2a5b593a952b352a950a296b2a5b593a0529270a9509540a296b3849073534143709270a95097409540b184b19390734051b2909270827091709740b384b08490738073a05243715271507140715021217097407310) = box27658_5_gram36_run32 :=
  run_from_eq row27658Orientation.signs 32 20 0x21b8b2a5b593b1a2b352b152a152b281a296b2a5b593a952b352a950a296b2a5b593a0529270a9509540a296b3849073534143709270a95097409540b184b19390734051b2909270827091709740b384b08490738073a05243715271507140715021217097407310 box27658_5_gram36_run0_eq (box27658_5_gram36_run32_eq)

def box27658_5_gram36 : Tree 12 := .close 52 0x21b8b2a5b593b1a2b352b152a152b281a296b2a5b593a952b352a950a296b2a5b593a0529270a9509540a296b3849073534143709270a95097409540b184b19390734051b2909270827091709740b384b08490738073a05243715271507140715021217097407310
private theorem box27658_5_gram36_checked : box27658_5_gram36.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram35_left = true :=
  Tree.checkToFrom_close_eq box27658_5_gram36_run (by decide +kernel)

private def box27658_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram35_right.bind (run row27658Orientation.signs 27 0xa321a351a152a29691749270a9509540907340515341b29092709740b084b19391739073a05243715271807150713270217097407310))).map Grid.toRows)
private def box27658_5_gram37_run0 : Option (Grid 12) := box27658_5_gram37_run0Rows.map Grid.ofRows
private theorem box27658_5_gram37_run0_eq : (box27658_5_gram35_right.bind (run row27658Orientation.signs 27 0xa321a351a152a29691749270a9509540907340515341b29092709740b084b19391739073a05243715271807150713270217097407310)) = box27658_5_gram37_run0 := by decide +kernel

private theorem box27658_5_gram37_run : box27658_5_gram35_right.bind (run row27658Orientation.signs 27 0xa321a351a152a29691749270a9509540907340515341b29092709740b084b19391739073a05243715271807150713270217097407310) = box27658_5_gram37_run0 :=
  box27658_5_gram37_run0_eq

private def box27658_5_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram37_run0 0 0 1 7 (-118028630489282) false).map Grid.toRows)
private def box27658_5_gram37_left : Option (Grid 12) := box27658_5_gram37_leftRows.map Grid.ofRows
private theorem box27658_5_gram37_left_eq : splitChild? row27658Orientation.signs box27658_5_gram37_run0 0 0 1 7 (-118028630489282) false = box27658_5_gram37_left := by decide +kernel

private def box27658_5_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram37_run0 0 0 1 7 (-118028630489282) true).map Grid.toRows)
private def box27658_5_gram37_right : Option (Grid 12) := box27658_5_gram37_rightRows.map Grid.ofRows
private theorem box27658_5_gram37_right_eq : splitChild? row27658Orientation.signs box27658_5_gram37_run0 0 0 1 7 (-118028630489282) true = box27658_5_gram37_right := by decide +kernel

private def box27658_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram37_left.bind (run row27658Orientation.signs 32 0xb253b5a2b352b2a1b281a296b2a5b1a5a175b593b1939173a763a952a3527632a26153419270a95097409540a3b96397b38461739073a152a05276326132547143718271527150714071327021707310))).map Grid.toRows)
private def box27658_5_gram38_run0 : Option (Grid 12) := box27658_5_gram38_run0Rows.map Grid.ofRows
private theorem box27658_5_gram38_run0_eq : (box27658_5_gram37_left.bind (run row27658Orientation.signs 32 0xb253b5a2b352b2a1b281a296b2a5b1a5a175b593b1939173a763a952a3527632a26153419270a95097409540a3b96397b38461739073a152a05276326132547143718271527150714071327021707310)) = box27658_5_gram38_run0 := by decide +kernel

private def box27658_5_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram38_run0.bind (run row27658Orientation.signs 8 0xb253b5a2b352b2a1b281a296b2a5b1a5))).map Grid.toRows)
private def box27658_5_gram38_run32 : Option (Grid 12) := box27658_5_gram38_run32Rows.map Grid.ofRows
private theorem box27658_5_gram38_run32_eq : (box27658_5_gram38_run0.bind (run row27658Orientation.signs 8 0xb253b5a2b352b2a1b281a296b2a5b1a5)) = box27658_5_gram38_run32 := by decide +kernel

private theorem box27658_5_gram38_run : box27658_5_gram37_left.bind (run row27658Orientation.signs 40 0xb253b5a2b352b2a1b281a296b2a5b1a5a175b593b1939173a763a952a3527632a26153419270a95097409540a3b96397b38461739073a152a05276326132547143718271527150714071327021707310) = box27658_5_gram38_run32 :=
  run_from_eq row27658Orientation.signs 32 8 0xb253b5a2b352b2a1b281a296b2a5b1a5a175b593b1939173a763a952a3527632a26153419270a95097409540a3b96397b38461739073a152a05276326132547143718271527150714071327021707310 box27658_5_gram38_run0_eq (box27658_5_gram38_run32_eq)

def box27658_5_gram38 : Tree 12 := .close 40 0xb253b5a2b352b2a1b281a296b2a5b1a5a175b593b1939173a763a952a3527632a26153419270a95097409540a3b96397b38461739073a152a05276326132547143718271527150714071327021707310
private theorem box27658_5_gram38_checked : box27658_5_gram38.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram37_left = true :=
  Tree.checkToFrom_close_eq box27658_5_gram38_run (by decide +kernel)

private def box27658_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram37_right.bind (run row27658Orientation.signs 27 0x21baa296b2a5b284b184b152a152b281a2618470927082704270a950b54090738073a152a05261325271507140714251327021707310))).map Grid.toRows)
private def box27658_5_gram39_run0 : Option (Grid 12) := box27658_5_gram39_run0Rows.map Grid.ofRows
private theorem box27658_5_gram39_run0_eq : (box27658_5_gram37_right.bind (run row27658Orientation.signs 27 0x21baa296b2a5b284b184b152a152b281a2618470927082704270a950b54090738073a152a05261325271507140714251327021707310)) = box27658_5_gram39_run0 := by decide +kernel

private theorem box27658_5_gram39_run : box27658_5_gram37_right.bind (run row27658Orientation.signs 27 0x21baa296b2a5b284b184b152a152b281a2618470927082704270a950b54090738073a152a05261325271507140714251327021707310) = box27658_5_gram39_run0 :=
  box27658_5_gram39_run0_eq

def box27658_5_gram39 : Tree 12 := .close 27 0x21baa296b2a5b284b184b152a152b281a2618470927082704270a950b54090738073a152a05261325271507140714251327021707310
private theorem box27658_5_gram39_checked : box27658_5_gram39.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram37_right = true :=
  Tree.checkToFrom_close_eq box27658_5_gram39_run (by decide +kernel)

def box27658_5_gram37 : Tree 12 := .split 27 0xa321a351a152a29691749270a9509540907340515341b29092709740b084b19391739073a05243715271807150713270217097407310 1 7 (-118028630489282) box27658_5_gram38 box27658_5_gram39
private theorem box27658_5_gram37_checked : box27658_5_gram37.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram35_right = true :=
  Tree.checkToFrom_split_eq box27658_5_gram37_run box27658_5_gram37_left_eq box27658_5_gram37_right_eq box27658_5_gram38_checked box27658_5_gram39_checked

def box27658_5_gram35 : Tree 12 := .split 12 0x405150712130b08380735073547180715341437032707310 0 7 (71583194833992) box27658_5_gram36 box27658_5_gram37
private theorem box27658_5_gram35_checked : box27658_5_gram35.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram34_left = true :=
  Tree.checkToFrom_split_eq box27658_5_gram35_run box27658_5_gram35_left_eq box27658_5_gram35_right_eq box27658_5_gram36_checked box27658_5_gram37_checked

private def box27658_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram34_right.bind (run row27658Orientation.signs 32 0x956395626352954065bab621b296b18481936152b6219870927065ba6197b296b28491749073b281b62197406197b296b18491749073b281b6909270b170b7409740b5406097b184b084847061324051615276326532507142515321b29092708270427097403210b084b08380735073765354715271407142515021327021707310))).map Grid.toRows)
private def box27658_5_gram40_run0 : Option (Grid 12) := box27658_5_gram40_run0Rows.map Grid.ofRows
private theorem box27658_5_gram40_run0_eq : (box27658_5_gram34_right.bind (run row27658Orientation.signs 32 0x956395626352954065bab621b296b18481936152b6219870927065ba6197b296b28491749073b281b62197406197b296b18491749073b281b6909270b170b7409740b5406097b184b084847061324051615276326532507142515321b29092708270427097403210b084b08380735073765354715271407142515021327021707310)) = box27658_5_gram40_run0 := by decide +kernel

private def box27658_5_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram40_run0.bind (run row27658Orientation.signs 32 0x956395626352954065bab621b296b18481936152b6219870927065ba6197b296b28491749073b281b62197406197b296b18491749073b281b6909270b170b7409740))).map Grid.toRows)
private def box27658_5_gram40_run32 : Option (Grid 12) := box27658_5_gram40_run32Rows.map Grid.ofRows
private theorem box27658_5_gram40_run32_eq : (box27658_5_gram40_run0.bind (run row27658Orientation.signs 32 0x956395626352954065bab621b296b18481936152b6219870927065ba6197b296b28491749073b281b62197406197b296b18491749073b281b6909270b170b7409740)) = box27658_5_gram40_run32 := by decide +kernel

private def box27658_5_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram40_run32.bind (run row27658Orientation.signs 1 0x9563))).map Grid.toRows)
private def box27658_5_gram40_run64 : Option (Grid 12) := box27658_5_gram40_run64Rows.map Grid.ofRows
private theorem box27658_5_gram40_run64_eq : (box27658_5_gram40_run32.bind (run row27658Orientation.signs 1 0x9563)) = box27658_5_gram40_run64 := by decide +kernel

private theorem box27658_5_gram40_run : box27658_5_gram34_right.bind (run row27658Orientation.signs 65 0x956395626352954065bab621b296b18481936152b6219870927065ba6197b296b28491749073b281b62197406197b296b18491749073b281b6909270b170b7409740b5406097b184b084847061324051615276326532507142515321b29092708270427097403210b084b08380735073765354715271407142515021327021707310) = box27658_5_gram40_run64 :=
  run_from_eq row27658Orientation.signs 32 33 0x956395626352954065bab621b296b18481936152b6219870927065ba6197b296b28491749073b281b62197406197b296b18491749073b281b6909270b170b7409740b5406097b184b084847061324051615276326532507142515321b29092708270427097403210b084b08380735073765354715271407142515021327021707310 box27658_5_gram40_run0_eq (run_from_eq row27658Orientation.signs 32 1 0x956395626352954065bab621b296b18481936152b6219870927065ba6197b296b28491749073b281b62197406197b296b18491749073b281b6909270b170b7409740 box27658_5_gram40_run32_eq (box27658_5_gram40_run64_eq))

def box27658_5_gram40 : Tree 12 := .close 65 0x956395626352954065bab621b296b18481936152b6219870927065ba6197b296b28491749073b281b62197406197b296b18491749073b281b6909270b170b7409740b5406097b184b084847061324051615276326532507142515321b29092708270427097403210b084b08380735073765354715271407142515021327021707310
private theorem box27658_5_gram40_checked : box27658_5_gram40.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram34_right = true :=
  Tree.checkToFrom_close_eq box27658_5_gram40_run (by decide +kernel)

def box27658_5_gram34 : Tree 12 := .split 4 0xb384213032707310 1 7 (-113198003868428) box27658_5_gram35 box27658_5_gram40
private theorem box27658_5_gram34_checked : box27658_5_gram34.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram33_left = true :=
  Tree.checkToFrom_split_eq box27658_5_gram34_run box27658_5_gram34_left_eq box27658_5_gram34_right_eq box27658_5_gram35_checked box27658_5_gram40_checked

private def box27658_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram33_right.bind (run row27658Orientation.signs 4 0xb384807143707310))).map Grid.toRows)
private def box27658_5_gram41_run0 : Option (Grid 12) := box27658_5_gram41_run0Rows.map Grid.ofRows
private theorem box27658_5_gram41_run0_eq : (box27658_5_gram33_right.bind (run row27658Orientation.signs 4 0xb384807143707310)) = box27658_5_gram41_run0 := by decide +kernel

private theorem box27658_5_gram41_run : box27658_5_gram33_right.bind (run row27658Orientation.signs 4 0xb384807143707310) = box27658_5_gram41_run0 :=
  box27658_5_gram41_run0_eq

private def box27658_5_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram41_run0 0 0 1 7 (-113198003868428) false).map Grid.toRows)
private def box27658_5_gram41_left : Option (Grid 12) := box27658_5_gram41_leftRows.map Grid.ofRows
private theorem box27658_5_gram41_left_eq : splitChild? row27658Orientation.signs box27658_5_gram41_run0 0 0 1 7 (-113198003868428) false = box27658_5_gram41_left := by decide +kernel

private def box27658_5_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram41_run0 0 0 1 7 (-113198003868428) true).map Grid.toRows)
private def box27658_5_gram41_right : Option (Grid 12) := box27658_5_gram41_rightRows.map Grid.ofRows
private theorem box27658_5_gram41_right_eq : splitChild? row27658Orientation.signs box27658_5_gram41_run0 0 0 1 7 (-113198003868428) true = box27658_5_gram41_right := by decide +kernel

private def box27658_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram41_left.bind (run row27658Orientation.signs 23 0x954065bab593907397409540b184b1939173907340519740534150414031a175b384b08354714371827150717310))).map Grid.toRows)
private def box27658_5_gram42_run0 : Option (Grid 12) := box27658_5_gram42_run0Rows.map Grid.ofRows
private theorem box27658_5_gram42_run0_eq : (box27658_5_gram41_left.bind (run row27658Orientation.signs 23 0x954065bab593907397409540b184b1939173907340519740534150414031a175b384b08354714371827150717310)) = box27658_5_gram42_run0 := by decide +kernel

private theorem box27658_5_gram42_run : box27658_5_gram41_left.bind (run row27658Orientation.signs 23 0x954065bab593907397409540b184b1939173907340519740534150414031a175b384b08354714371827150717310) = box27658_5_gram42_run0 :=
  box27658_5_gram42_run0_eq

private def box27658_5_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram42_run0 0 0 0 7 (83272003855394) false).map Grid.toRows)
private def box27658_5_gram42_left : Option (Grid 12) := box27658_5_gram42_leftRows.map Grid.ofRows
private theorem box27658_5_gram42_left_eq : splitChild? row27658Orientation.signs box27658_5_gram42_run0 0 0 0 7 (83272003855394) false = box27658_5_gram42_left := by decide +kernel

private def box27658_5_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram42_run0 0 0 0 7 (83272003855394) true).map Grid.toRows)
private def box27658_5_gram42_right : Option (Grid 12) := box27658_5_gram42_rightRows.map Grid.ofRows
private theorem box27658_5_gram42_right_eq : splitChild? row27658Orientation.signs box27658_5_gram42_run0 0 0 0 7 (83272003855394) true = box27658_5_gram42_right := by decide +kernel

private def box27658_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram42_left.bind (run row27658Orientation.signs 32 0xa296a97676a5a965a765926565a3a763a753a253a952a3527632a261a3b96397a9b6b6a5b3a5a175a365b593a763b352a352763265326132a32192709740954065baa3b96397a9b6b296a296b6a5b5939073b35276326532a3519270a9509740954065ba6397a9b6b296b6a5a165b593527390735073a062763265326132405153414031b290927097409540213065ba6397b384b084b59352736173907380736073507376324371534140314370327097407310))).map Grid.toRows)
private def box27658_5_gram43_run0 : Option (Grid 12) := box27658_5_gram43_run0Rows.map Grid.ofRows
private theorem box27658_5_gram43_run0_eq : (box27658_5_gram42_left.bind (run row27658Orientation.signs 32 0xa296a97676a5a965a765926565a3a763a753a253a952a3527632a261a3b96397a9b6b6a5b3a5a175a365b593a763b352a352763265326132a32192709740954065baa3b96397a9b6b296a296b6a5b5939073b35276326532a3519270a9509740954065ba6397a9b6b296b6a5a165b593527390735073a062763265326132405153414031b290927097409540213065ba6397b384b084b59352736173907380736073507376324371534140314370327097407310)) = box27658_5_gram43_run0 := by decide +kernel

private def box27658_5_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram43_run0.bind (run row27658Orientation.signs 32 0xa296a97676a5a965a765926565a3a763a753a253a952a3527632a261a3b96397a9b6b6a5b3a5a175a365b593a763b352a352763265326132a32192709740954065baa3b96397a9b6b296a296b6a5b5939073b35276326532a3519270a9509740954065ba6397a9b6b296b6a5a165b59352739073))).map Grid.toRows)
private def box27658_5_gram43_run32 : Option (Grid 12) := box27658_5_gram43_run32Rows.map Grid.ofRows
private theorem box27658_5_gram43_run32_eq : (box27658_5_gram43_run0.bind (run row27658Orientation.signs 32 0xa296a97676a5a965a765926565a3a763a753a253a952a3527632a261a3b96397a9b6b6a5b3a5a175a365b593a763b352a352763265326132a32192709740954065baa3b96397a9b6b296a296b6a5b5939073b35276326532a3519270a9509740954065ba6397a9b6b296b6a5a165b59352739073)) = box27658_5_gram43_run32 := by decide +kernel

private def box27658_5_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram43_run32.bind (run row27658Orientation.signs 26 0xa296a97676a5a965a765926565a3a763a753a253a952a3527632a261a3b96397a9b6b6a5b3a5a175a365b593a763b352a3527632))).map Grid.toRows)
private def box27658_5_gram43_run64 : Option (Grid 12) := box27658_5_gram43_run64Rows.map Grid.ofRows
private theorem box27658_5_gram43_run64_eq : (box27658_5_gram43_run32.bind (run row27658Orientation.signs 26 0xa296a97676a5a965a765926565a3a763a753a253a952a3527632a261a3b96397a9b6b6a5b3a5a175a365b593a763b352a3527632)) = box27658_5_gram43_run64 := by decide +kernel

private theorem box27658_5_gram43_run : box27658_5_gram42_left.bind (run row27658Orientation.signs 90 0xa296a97676a5a965a765926565a3a763a753a253a952a3527632a261a3b96397a9b6b6a5b3a5a175a365b593a763b352a352763265326132a32192709740954065baa3b96397a9b6b296a296b6a5b5939073b35276326532a3519270a9509740954065ba6397a9b6b296b6a5a165b593527390735073a062763265326132405153414031b290927097409540213065ba6397b384b084b59352736173907380736073507376324371534140314370327097407310) = box27658_5_gram43_run64 :=
  run_from_eq row27658Orientation.signs 32 58 0xa296a97676a5a965a765926565a3a763a753a253a952a3527632a261a3b96397a9b6b6a5b3a5a175a365b593a763b352a352763265326132a32192709740954065baa3b96397a9b6b296a296b6a5b5939073b35276326532a3519270a9509740954065ba6397a9b6b296b6a5a165b593527390735073a062763265326132405153414031b290927097409540213065ba6397b384b084b59352736173907380736073507376324371534140314370327097407310 box27658_5_gram43_run0_eq (run_from_eq row27658Orientation.signs 32 26 0xa296a97676a5a965a765926565a3a763a753a253a952a3527632a261a3b96397a9b6b6a5b3a5a175a365b593a763b352a352763265326132a32192709740954065baa3b96397a9b6b296a296b6a5b5939073b35276326532a3519270a9509740954065ba6397a9b6b296b6a5a165b59352739073 box27658_5_gram43_run32_eq (box27658_5_gram43_run64_eq))

def box27658_5_gram43 : Tree 12 := .close 90 0xa296a97676a5a965a765926565a3a763a753a253a952a3527632a261a3b96397a9b6b6a5b3a5a175a365b593a763b352a352763265326132a32192709740954065baa3b96397a9b6b296a296b6a5b5939073b35276326532a3519270a9509740954065ba6397a9b6b296b6a5a165b593527390735073a062763265326132405153414031b290927097409540213065ba6397b384b084b59352736173907380736073507376324371534140314370327097407310
private theorem box27658_5_gram43_checked : box27658_5_gram43.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram42_left = true :=
  Tree.checkToFrom_close_eq box27658_5_gram43_run (by decide +kernel)

private def box27658_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram42_right.bind (run row27658Orientation.signs 32 0xb2a5a26565a3b59365735273a3527632b281a2615341a321b290927095402130a3b96397a9b6b6a5a265a165b384b084b593657382735273617390738073763243715071a35153414370327097407310))).map Grid.toRows)
private def box27658_5_gram44_run0 : Option (Grid 12) := box27658_5_gram44_run0Rows.map Grid.ofRows
private theorem box27658_5_gram44_run0_eq : (box27658_5_gram42_right.bind (run row27658Orientation.signs 32 0xb2a5a26565a3b59365735273a3527632b281a2615341a321b290927095402130a3b96397a9b6b6a5a265a165b384b084b593657382735273617390738073763243715071a35153414370327097407310)) = box27658_5_gram44_run0 := by decide +kernel

private def box27658_5_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram44_run0.bind (run row27658Orientation.signs 8 0xb2a5a26565a3b59365735273a3527632))).map Grid.toRows)
private def box27658_5_gram44_run32 : Option (Grid 12) := box27658_5_gram44_run32Rows.map Grid.ofRows
private theorem box27658_5_gram44_run32_eq : (box27658_5_gram44_run0.bind (run row27658Orientation.signs 8 0xb2a5a26565a3b59365735273a3527632)) = box27658_5_gram44_run32 := by decide +kernel

private theorem box27658_5_gram44_run : box27658_5_gram42_right.bind (run row27658Orientation.signs 40 0xb2a5a26565a3b59365735273a3527632b281a2615341a321b290927095402130a3b96397a9b6b6a5a265a165b384b084b593657382735273617390738073763243715071a35153414370327097407310) = box27658_5_gram44_run32 :=
  run_from_eq row27658Orientation.signs 32 8 0xb2a5a26565a3b59365735273a3527632b281a2615341a321b290927095402130a3b96397a9b6b6a5a265a165b384b084b593657382735273617390738073763243715071a35153414370327097407310 box27658_5_gram44_run0_eq (box27658_5_gram44_run32_eq)

def box27658_5_gram44 : Tree 12 := .close 40 0xb2a5a26565a3b59365735273a3527632b281a2615341a321b290927095402130a3b96397a9b6b6a5a265a165b384b084b593657382735273617390738073763243715071a35153414370327097407310
private theorem box27658_5_gram44_checked : box27658_5_gram44.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram42_right = true :=
  Tree.checkToFrom_close_eq box27658_5_gram44_run (by decide +kernel)

def box27658_5_gram42 : Tree 12 := .split 23 0x954065bab593907397409540b184b1939173907340519740534150414031a175b384b08354714371827150717310 0 7 (83272003855394) box27658_5_gram43 box27658_5_gram44
private theorem box27658_5_gram42_checked : box27658_5_gram42.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram41_left = true :=
  Tree.checkToFrom_split_eq box27658_5_gram42_run box27658_5_gram42_left_eq box27658_5_gram42_right_eq box27658_5_gram43_checked box27658_5_gram44_checked

private def box27658_5_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram41_right.bind (run row27658Orientation.signs 6 0xb08350735341547143714071))).map Grid.toRows)
private def box27658_5_gram45_run0 : Option (Grid 12) := box27658_5_gram45_run0Rows.map Grid.ofRows
private theorem box27658_5_gram45_run0_eq : (box27658_5_gram41_right.bind (run row27658Orientation.signs 6 0xb08350735341547143714071)) = box27658_5_gram45_run0 := by decide +kernel

private theorem box27658_5_gram45_run : box27658_5_gram41_right.bind (run row27658Orientation.signs 6 0xb08350735341547143714071) = box27658_5_gram45_run0 :=
  box27658_5_gram45_run0_eq

private def box27658_5_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram45_run0 0 0 0 7 (83272003855394) false).map Grid.toRows)
private def box27658_5_gram45_left : Option (Grid 12) := box27658_5_gram45_leftRows.map Grid.ofRows
private theorem box27658_5_gram45_left_eq : splitChild? row27658Orientation.signs box27658_5_gram45_run0 0 0 0 7 (83272003855394) false = box27658_5_gram45_left := by decide +kernel

private def box27658_5_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram45_run0 0 0 0 7 (83272003855394) true).map Grid.toRows)
private def box27658_5_gram45_right : Option (Grid 12) := box27658_5_gram45_rightRows.map Grid.ofRows
private theorem box27658_5_gram45_right_eq : splitChild? row27658Orientation.signs box27658_5_gram45_run0 0 0 0 7 (83272003855394) true = box27658_5_gram45_right := by decide +kernel

private def box27658_5_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram45_left.bind (run row27658Orientation.signs 32 0xb2a5a265b59365939562b352635265bab296b621b5409540b296b284b184b084b1939173b281425153418470927042709740b193917390736132527142514051b290927082709170217097402130b384b08491739073807361727632437150714071327097407310))).map Grid.toRows)
private def box27658_5_gram46_run0 : Option (Grid 12) := box27658_5_gram46_run0Rows.map Grid.ofRows
private theorem box27658_5_gram46_run0_eq : (box27658_5_gram45_left.bind (run row27658Orientation.signs 32 0xb2a5a265b59365939562b352635265bab296b621b5409540b296b284b184b084b1939173b281425153418470927042709740b193917390736132527142514051b290927082709170217097402130b384b08491739073807361727632437150714071327097407310)) = box27658_5_gram46_run0 := by decide +kernel

private def box27658_5_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram46_run0.bind (run row27658Orientation.signs 20 0xb2a5a265b59365939562b352635265bab296b621b5409540b296b284b184b084b1939173b2814251))).map Grid.toRows)
private def box27658_5_gram46_run32 : Option (Grid 12) := box27658_5_gram46_run32Rows.map Grid.ofRows
private theorem box27658_5_gram46_run32_eq : (box27658_5_gram46_run0.bind (run row27658Orientation.signs 20 0xb2a5a265b59365939562b352635265bab296b621b5409540b296b284b184b084b1939173b2814251)) = box27658_5_gram46_run32 := by decide +kernel

private theorem box27658_5_gram46_run : box27658_5_gram45_left.bind (run row27658Orientation.signs 52 0xb2a5a265b59365939562b352635265bab296b621b5409540b296b284b184b084b1939173b281425153418470927042709740b193917390736132527142514051b290927082709170217097402130b384b08491739073807361727632437150714071327097407310) = box27658_5_gram46_run32 :=
  run_from_eq row27658Orientation.signs 32 20 0xb2a5a265b59365939562b352635265bab296b621b5409540b296b284b184b084b1939173b281425153418470927042709740b193917390736132527142514051b290927082709170217097402130b384b08491739073807361727632437150714071327097407310 box27658_5_gram46_run0_eq (box27658_5_gram46_run32_eq)

def box27658_5_gram46 : Tree 12 := .close 52 0xb2a5a265b59365939562b352635265bab296b621b5409540b296b284b184b084b1939173b281425153418470927042709740b193917390736132527142514051b290927082709170217097402130b384b08491739073807361727632437150714071327097407310
private theorem box27658_5_gram46_checked : box27658_5_gram46.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram45_left = true :=
  Tree.checkToFrom_close_eq box27658_5_gram46_run (by decide +kernel)

private def box27658_5_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram45_right.bind (run row27658Orientation.signs 31 0xb29092709540b0849053405197409540b184b1939173905350715341974095402130b3849174907380735073437180715071407153414370327097407310))).map Grid.toRows)
private def box27658_5_gram47_run0 : Option (Grid 12) := box27658_5_gram47_run0Rows.map Grid.ofRows
private theorem box27658_5_gram47_run0_eq : (box27658_5_gram45_right.bind (run row27658Orientation.signs 31 0xb29092709540b0849053405197409540b184b1939173905350715341974095402130b3849174907380735073437180715071407153414370327097407310)) = box27658_5_gram47_run0 := by decide +kernel

private theorem box27658_5_gram47_run : box27658_5_gram45_right.bind (run row27658Orientation.signs 31 0xb29092709540b0849053405197409540b184b1939173905350715341974095402130b3849174907380735073437180715071407153414370327097407310) = box27658_5_gram47_run0 :=
  box27658_5_gram47_run0_eq

private def box27658_5_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram47_run0 0 0 1 7 (-108367377247574) false).map Grid.toRows)
private def box27658_5_gram47_left : Option (Grid 12) := box27658_5_gram47_leftRows.map Grid.ofRows
private theorem box27658_5_gram47_left_eq : splitChild? row27658Orientation.signs box27658_5_gram47_run0 0 0 1 7 (-108367377247574) false = box27658_5_gram47_left := by decide +kernel

private def box27658_5_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram47_run0 0 0 1 7 (-108367377247574) true).map Grid.toRows)
private def box27658_5_gram47_right : Option (Grid 12) := box27658_5_gram47_rightRows.map Grid.ofRows
private theorem box27658_5_gram47_right_eq : splitChild? row27658Orientation.signs box27658_5_gram47_run0 0 0 1 7 (-108367377247574) true = box27658_5_gram47_right := by decide +kernel

private def box27658_5_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram47_left.bind (run row27658Orientation.signs 32 0xb2a5a26565a3b593b352a352a3b9a9b6b2a6a296b6a5b593527392536532b281a3515341b2909270a950954065baa165b384b59361739053a0527632653254714371827152715071407153414370327021707310))).map Grid.toRows)
private def box27658_5_gram48_run0 : Option (Grid 12) := box27658_5_gram48_run0Rows.map Grid.ofRows
private theorem box27658_5_gram48_run0_eq : (box27658_5_gram47_left.bind (run row27658Orientation.signs 32 0xb2a5a26565a3b593b352a352a3b9a9b6b2a6a296b6a5b593527392536532b281a3515341b2909270a950954065baa165b384b59361739053a0527632653254714371827152715071407153414370327021707310)) = box27658_5_gram48_run0 := by decide +kernel

private def box27658_5_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram48_run0.bind (run row27658Orientation.signs 10 0xb2a5a26565a3b593b352a352a3b9a9b6b2a6a296))).map Grid.toRows)
private def box27658_5_gram48_run32 : Option (Grid 12) := box27658_5_gram48_run32Rows.map Grid.ofRows
private theorem box27658_5_gram48_run32_eq : (box27658_5_gram48_run0.bind (run row27658Orientation.signs 10 0xb2a5a26565a3b593b352a352a3b9a9b6b2a6a296)) = box27658_5_gram48_run32 := by decide +kernel

private theorem box27658_5_gram48_run : box27658_5_gram47_left.bind (run row27658Orientation.signs 42 0xb2a5a26565a3b593b352a352a3b9a9b6b2a6a296b6a5b593527392536532b281a3515341b2909270a950954065baa165b384b59361739053a0527632653254714371827152715071407153414370327021707310) = box27658_5_gram48_run32 :=
  run_from_eq row27658Orientation.signs 32 10 0xb2a5a26565a3b593b352a352a3b9a9b6b2a6a296b6a5b593527392536532b281a3515341b2909270a950954065baa165b384b59361739053a0527632653254714371827152715071407153414370327021707310 box27658_5_gram48_run0_eq (box27658_5_gram48_run32_eq)

def box27658_5_gram48 : Tree 12 := .close 42 0xb2a5a26565a3b593b352a352a3b9a9b6b2a6a296b6a5b593527392536532b281a3515341b2909270a950954065baa165b384b59361739053a0527632653254714371827152715071407153414370327021707310
private theorem box27658_5_gram48_checked : box27658_5_gram48.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram47_left = true :=
  Tree.checkToFrom_close_eq box27658_5_gram48_run (by decide +kernel)

private def box27658_5_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram47_right.bind (run row27658Orientation.signs 32 0x52bab5a6b296a296b6a5b284b59392535341b62184708270a950954065bab296b6a5b384b284b184b5938273807392539053a05265326132b28184715471437182715271427150714071425153414370327021707310))).map Grid.toRows)
private def box27658_5_gram49_run0 : Option (Grid 12) := box27658_5_gram49_run0Rows.map Grid.ofRows
private theorem box27658_5_gram49_run0_eq : (box27658_5_gram47_right.bind (run row27658Orientation.signs 32 0x52bab5a6b296a296b6a5b284b59392535341b62184708270a950954065bab296b6a5b384b284b184b5938273807392539053a05265326132b28184715471437182715271427150714071425153414370327021707310)) = box27658_5_gram49_run0 := by decide +kernel

private def box27658_5_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram49_run0.bind (run row27658Orientation.signs 11 0x52bab5a6b296a296b6a5b284b59392535341b6218470))).map Grid.toRows)
private def box27658_5_gram49_run32 : Option (Grid 12) := box27658_5_gram49_run32Rows.map Grid.ofRows
private theorem box27658_5_gram49_run32_eq : (box27658_5_gram49_run0.bind (run row27658Orientation.signs 11 0x52bab5a6b296a296b6a5b284b59392535341b6218470)) = box27658_5_gram49_run32 := by decide +kernel

private theorem box27658_5_gram49_run : box27658_5_gram47_right.bind (run row27658Orientation.signs 43 0x52bab5a6b296a296b6a5b284b59392535341b62184708270a950954065bab296b6a5b384b284b184b5938273807392539053a05265326132b28184715471437182715271427150714071425153414370327021707310) = box27658_5_gram49_run32 :=
  run_from_eq row27658Orientation.signs 32 11 0x52bab5a6b296a296b6a5b284b59392535341b62184708270a950954065bab296b6a5b384b284b184b5938273807392539053a05265326132b28184715471437182715271427150714071425153414370327021707310 box27658_5_gram49_run0_eq (box27658_5_gram49_run32_eq)

def box27658_5_gram49 : Tree 12 := .close 43 0x52bab5a6b296a296b6a5b284b59392535341b62184708270a950954065bab296b6a5b384b284b184b5938273807392539053a05265326132b28184715471437182715271427150714071425153414370327021707310
private theorem box27658_5_gram49_checked : box27658_5_gram49.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram47_right = true :=
  Tree.checkToFrom_close_eq box27658_5_gram49_run (by decide +kernel)

def box27658_5_gram47 : Tree 12 := .split 31 0xb29092709540b0849053405197409540b184b1939173905350715341974095402130b3849174907380735073437180715071407153414370327097407310 1 7 (-108367377247574) box27658_5_gram48 box27658_5_gram49
private theorem box27658_5_gram47_checked : box27658_5_gram47.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram45_right = true :=
  Tree.checkToFrom_split_eq box27658_5_gram47_run box27658_5_gram47_left_eq box27658_5_gram47_right_eq box27658_5_gram48_checked box27658_5_gram49_checked

def box27658_5_gram45 : Tree 12 := .split 6 0xb08350735341547143714071 0 7 (83272003855394) box27658_5_gram46 box27658_5_gram47
private theorem box27658_5_gram45_checked : box27658_5_gram45.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram41_right = true :=
  Tree.checkToFrom_split_eq box27658_5_gram45_run box27658_5_gram45_left_eq box27658_5_gram45_right_eq box27658_5_gram46_checked box27658_5_gram47_checked

def box27658_5_gram41 : Tree 12 := .split 4 0xb384807143707310 1 7 (-113198003868428) box27658_5_gram42 box27658_5_gram45
private theorem box27658_5_gram41_checked : box27658_5_gram41.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram33_right = true :=
  Tree.checkToFrom_split_eq box27658_5_gram41_run box27658_5_gram41_left_eq box27658_5_gram41_right_eq box27658_5_gram42_checked box27658_5_gram45_checked

def box27658_5_gram33 : Tree 12 := .split 1 0x5471 0 7 (77427599344693) box27658_5_gram34 box27658_5_gram41
theorem box27658_5_gram33_checked : box27658_5_gram33.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram25_right = true :=
  Tree.checkToFrom_split_eq box27658_5_gram33_run box27658_5_gram33_left_eq box27658_5_gram33_right_eq box27658_5_gram34_checked box27658_5_gram41_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
