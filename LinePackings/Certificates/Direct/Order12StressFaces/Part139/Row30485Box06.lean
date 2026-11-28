module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30485 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30485_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30485Pattern row30485Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box30485_6_start : Option (Grid 12) := box30485_6_startRows.map Grid.ofRows
private theorem box30485_6_start_eq : (some (angleStart row30485Pattern row30485Cuts (206004498580110, 206373934487043))) = box30485_6_start := by decide +kernel

private def box30485_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_6_start.bind (run row30485Orientation.signs 2 0xa2745472))).map Grid.toRows)
private def box30485_6_gram0_run0 : Option (Grid 12) := box30485_6_gram0_run0Rows.map Grid.ofRows
private theorem box30485_6_gram0_run0_eq : (box30485_6_start.bind (run row30485Orientation.signs 2 0xa2745472)) = box30485_6_gram0_run0 := by decide +kernel

private theorem box30485_6_gram0_run : box30485_6_start.bind (run row30485Orientation.signs 2 0xa2745472) = box30485_6_gram0_run0 :=
  box30485_6_gram0_run0_eq

private def box30485_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_6_gram0_run0 0 0 5 6 (115447380884958) false).map Grid.toRows)
private def box30485_6_gram0_left : Option (Grid 12) := box30485_6_gram0_leftRows.map Grid.ofRows
private theorem box30485_6_gram0_left_eq : splitChild? row30485Orientation.signs box30485_6_gram0_run0 0 0 5 6 (115447380884958) false = box30485_6_gram0_left := by decide +kernel

private def box30485_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_6_gram0_run0 0 0 5 6 (115447380884958) true).map Grid.toRows)
private def box30485_6_gram0_right : Option (Grid 12) := box30485_6_gram0_rightRows.map Grid.ofRows
private theorem box30485_6_gram0_right_eq : splitChild? row30485Orientation.signs box30485_6_gram0_run0 0 0 5 6 (115447380884958) true = box30485_6_gram0_right := by decide +kernel

private def box30485_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_6_gram0_left.bind (run row30485Orientation.signs 9 0x96a7769496a7769496a74072706550627652))).map Grid.toRows)
private def box30485_6_gram1_run0 : Option (Grid 12) := box30485_6_gram1_run0Rows.map Grid.ofRows
private theorem box30485_6_gram1_run0_eq : (box30485_6_gram0_left.bind (run row30485Orientation.signs 9 0x96a7769496a7769496a74072706550627652)) = box30485_6_gram1_run0 := by decide +kernel

private theorem box30485_6_gram1_run : box30485_6_gram0_left.bind (run row30485Orientation.signs 9 0x96a7769496a7769496a74072706550627652) = box30485_6_gram1_run0 :=
  box30485_6_gram1_run0_eq

private def box30485_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_6_gram1_run0 0 0 4 5 (99960511574775) false).map Grid.toRows)
private def box30485_6_gram1_left : Option (Grid 12) := box30485_6_gram1_leftRows.map Grid.ofRows
private theorem box30485_6_gram1_left_eq : splitChild? row30485Orientation.signs box30485_6_gram1_run0 0 0 4 5 (99960511574775) false = box30485_6_gram1_left := by decide +kernel

private def box30485_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_6_gram1_run0 0 0 4 5 (99960511574775) true).map Grid.toRows)
private def box30485_6_gram1_right : Option (Grid 12) := box30485_6_gram1_rightRows.map Grid.ofRows
private theorem box30485_6_gram1_right_eq : splitChild? row30485Orientation.signs box30485_6_gram1_run0 0 0 4 5 (99960511574775) true = box30485_6_gram1_right := by decide +kernel

private def box30485_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_6_gram1_left.bind (run row30485Orientation.signs 5 0x769496a7769496a77694))).map Grid.toRows)
private def box30485_6_gram2_run0 : Option (Grid 12) := box30485_6_gram2_run0Rows.map Grid.ofRows
private theorem box30485_6_gram2_run0_eq : (box30485_6_gram1_left.bind (run row30485Orientation.signs 5 0x769496a7769496a77694)) = box30485_6_gram2_run0 := by decide +kernel

private theorem box30485_6_gram2_run : box30485_6_gram1_left.bind (run row30485Orientation.signs 5 0x769496a7769496a77694) = box30485_6_gram2_run0 :=
  box30485_6_gram2_run0_eq

private def box30485_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_6_gram2_run0 0 0 5 6 (69984104083915) false).map Grid.toRows)
private def box30485_6_gram2_left : Option (Grid 12) := box30485_6_gram2_leftRows.map Grid.ofRows
private theorem box30485_6_gram2_left_eq : splitChild? row30485Orientation.signs box30485_6_gram2_run0 0 0 5 6 (69984104083915) false = box30485_6_gram2_left := by decide +kernel

private def box30485_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_6_gram2_run0 0 0 5 6 (69984104083915) true).map Grid.toRows)
private def box30485_6_gram2_right : Option (Grid 12) := box30485_6_gram2_rightRows.map Grid.ofRows
private theorem box30485_6_gram2_right_eq : splitChild? row30485Orientation.signs box30485_6_gram2_run0 0 0 5 6 (69984104083915) true = box30485_6_gram2_right := by decide +kernel

private def box30485_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_6_gram2_left.bind (run row30485Orientation.signs 10 0x74a5746575a4a564546161506510506260525061))).map Grid.toRows)
private def box30485_6_gram3_run0 : Option (Grid 12) := box30485_6_gram3_run0Rows.map Grid.ofRows
private theorem box30485_6_gram3_run0_eq : (box30485_6_gram2_left.bind (run row30485Orientation.signs 10 0x74a5746575a4a564546161506510506260525061)) = box30485_6_gram3_run0 := by decide +kernel

private theorem box30485_6_gram3_run : box30485_6_gram2_left.bind (run row30485Orientation.signs 10 0x74a5746575a4a564546161506510506260525061) = box30485_6_gram3_run0 :=
  box30485_6_gram3_run0_eq

def box30485_6_gram3 : Tree 12 := .close 10 0x74a5746575a4a564546161506510506260525061
private theorem box30485_6_gram3_checked : box30485_6_gram3.checkToFrom row30485Orientation.signs (fun _ => false) box30485_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box30485_6_gram3_run (by decide +kernel)

private def box30485_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_6_gram2_right.bind (run row30485Orientation.signs 3 0xb76295b6b265))).map Grid.toRows)
private def box30485_6_gram4_run0 : Option (Grid 12) := box30485_6_gram4_run0Rows.map Grid.ofRows
private theorem box30485_6_gram4_run0_eq : (box30485_6_gram2_right.bind (run row30485Orientation.signs 3 0xb76295b6b265)) = box30485_6_gram4_run0 := by decide +kernel

private theorem box30485_6_gram4_run : box30485_6_gram2_right.bind (run row30485Orientation.signs 3 0xb76295b6b265) = box30485_6_gram4_run0 :=
  box30485_6_gram4_run0_eq

private def box30485_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_6_gram4_run0 0 0 4 5 (60012309830376) false).map Grid.toRows)
private def box30485_6_gram4_left : Option (Grid 12) := box30485_6_gram4_leftRows.map Grid.ofRows
private theorem box30485_6_gram4_left_eq : splitChild? row30485Orientation.signs box30485_6_gram4_run0 0 0 4 5 (60012309830376) false = box30485_6_gram4_left := by decide +kernel

private def box30485_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_6_gram4_run0 0 0 4 5 (60012309830376) true).map Grid.toRows)
private def box30485_6_gram4_right : Option (Grid 12) := box30485_6_gram4_rightRows.map Grid.ofRows
private theorem box30485_6_gram4_right_eq : splitChild? row30485Orientation.signs box30485_6_gram4_run0 0 0 4 5 (60012309830376) true = box30485_6_gram4_right := by decide +kernel

private def box30485_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_6_gram4_left.bind (run row30485Orientation.signs 32 0xb754b762754274b954b995b7b49742b6b795b295b475957492747492b76297427542b7a9b2a995b7a29742b692b5b295b475ba64a964b762b2a995b796a7b497a29796b592b5b475a964b762b7a9b2a995b796a7b794a964b762b452b2a996a7a29792b696b5a96495b796a796b59274a9649254b76295b796a795b696b5957476547542))).map Grid.toRows)
private def box30485_6_gram5_run0 : Option (Grid 12) := box30485_6_gram5_run0Rows.map Grid.ofRows
private theorem box30485_6_gram5_run0_eq : (box30485_6_gram4_left.bind (run row30485Orientation.signs 32 0xb754b762754274b954b995b7b49742b6b795b295b475957492747492b76297427542b7a9b2a995b7a29742b692b5b295b475ba64a964b762b2a995b796a7b497a29796b592b5b475a964b762b7a9b2a995b796a7b794a964b762b452b2a996a7a29792b696b5a96495b796a796b59274a9649254b76295b796a795b696b5957476547542)) = box30485_6_gram5_run0 := by decide +kernel

private def box30485_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_6_gram5_run0.bind (run row30485Orientation.signs 32 0xb754b762754274b954b995b7b49742b6b795b295b475957492747492b76297427542b7a9b2a995b7a29742b692b5b295b475ba64a964b762b2a995b796a7b497a29796b5))).map Grid.toRows)
private def box30485_6_gram5_run32 : Option (Grid 12) := box30485_6_gram5_run32Rows.map Grid.ofRows
private theorem box30485_6_gram5_run32_eq : (box30485_6_gram5_run0.bind (run row30485Orientation.signs 32 0xb754b762754274b954b995b7b49742b6b795b295b475957492747492b76297427542b7a9b2a995b7a29742b692b5b295b475ba64a964b762b2a995b796a7b497a29796b5)) = box30485_6_gram5_run32 := by decide +kernel

private def box30485_6_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_6_gram5_run32.bind (run row30485Orientation.signs 2 0xb754b762))).map Grid.toRows)
private def box30485_6_gram5_run64 : Option (Grid 12) := box30485_6_gram5_run64Rows.map Grid.ofRows
private theorem box30485_6_gram5_run64_eq : (box30485_6_gram5_run32.bind (run row30485Orientation.signs 2 0xb754b762)) = box30485_6_gram5_run64 := by decide +kernel

private theorem box30485_6_gram5_run : box30485_6_gram4_left.bind (run row30485Orientation.signs 66 0xb754b762754274b954b995b7b49742b6b795b295b475957492747492b76297427542b7a9b2a995b7a29742b692b5b295b475ba64a964b762b2a995b796a7b497a29796b592b5b475a964b762b7a9b2a995b796a7b794a964b762b452b2a996a7a29792b696b5a96495b796a796b59274a9649254b76295b796a795b696b5957476547542) = box30485_6_gram5_run64 :=
  run_from_eq row30485Orientation.signs 32 34 0xb754b762754274b954b995b7b49742b6b795b295b475957492747492b76297427542b7a9b2a995b7a29742b692b5b295b475ba64a964b762b2a995b796a7b497a29796b592b5b475a964b762b7a9b2a995b796a7b794a964b762b452b2a996a7a29792b696b5a96495b796a796b59274a9649254b76295b796a795b696b5957476547542 box30485_6_gram5_run0_eq (run_from_eq row30485Orientation.signs 32 2 0xb754b762754274b954b995b7b49742b6b795b295b475957492747492b76297427542b7a9b2a995b7a29742b692b5b295b475ba64a964b762b2a995b796a7b497a29796b5 box30485_6_gram5_run32_eq (box30485_6_gram5_run64_eq))

def box30485_6_gram5 : Tree 12 := .close 66 0xb754b762754274b954b995b7b49742b6b795b295b475957492747492b76297427542b7a9b2a995b7a29742b692b5b295b475ba64a964b762b2a995b796a7b497a29796b592b5b475a964b762b7a9b2a995b796a7b794a964b762b452b2a996a7a29792b696b5a96495b796a796b59274a9649254b76295b796a795b696b5957476547542
private theorem box30485_6_gram5_checked : box30485_6_gram5.checkToFrom row30485Orientation.signs (fun _ => false) box30485_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box30485_6_gram5_run (by decide +kernel)

private def box30485_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_6_gram4_right.bind (run row30485Orientation.signs 18 0x407140517120507471547054547174517541712021602150705460525041407270544051))).map Grid.toRows)
private def box30485_6_gram6_run0 : Option (Grid 12) := box30485_6_gram6_run0Rows.map Grid.ofRows
private theorem box30485_6_gram6_run0_eq : (box30485_6_gram4_right.bind (run row30485Orientation.signs 18 0x407140517120507471547054547174517541712021602150705460525041407270544051)) = box30485_6_gram6_run0 := by decide +kernel

private theorem box30485_6_gram6_run : box30485_6_gram4_right.bind (run row30485Orientation.signs 18 0x407140517120507471547054547174517541712021602150705460525041407270544051) = box30485_6_gram6_run0 :=
  box30485_6_gram6_run0_eq

def box30485_6_gram6 : Tree 12 := .close 18 0x407140517120507471547054547174517541712021602150705460525041407270544051
private theorem box30485_6_gram6_checked : box30485_6_gram6.checkToFrom row30485Orientation.signs (fun _ => false) box30485_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box30485_6_gram6_run (by decide +kernel)

def box30485_6_gram4 : Tree 12 := .split 3 0xb76295b6b265 4 5 (60012309830376) box30485_6_gram5 box30485_6_gram6
private theorem box30485_6_gram4_checked : box30485_6_gram4.checkToFrom row30485Orientation.signs (fun _ => false) box30485_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box30485_6_gram4_run box30485_6_gram4_left_eq box30485_6_gram4_right_eq box30485_6_gram5_checked box30485_6_gram6_checked

def box30485_6_gram2 : Tree 12 := .split 5 0x769496a7769496a77694 5 6 (69984104083915) box30485_6_gram3 box30485_6_gram4
private theorem box30485_6_gram2_checked : box30485_6_gram2.checkToFrom row30485Orientation.signs (fun _ => false) box30485_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box30485_6_gram2_run box30485_6_gram2_left_eq box30485_6_gram2_right_eq box30485_6_gram3_checked box30485_6_gram4_checked

private def box30485_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_6_gram1_right.bind (run row30485Orientation.signs 4 0x7054704240515041))).map Grid.toRows)
private def box30485_6_gram7_run0 : Option (Grid 12) := box30485_6_gram7_run0Rows.map Grid.ofRows
private theorem box30485_6_gram7_run0_eq : (box30485_6_gram1_right.bind (run row30485Orientation.signs 4 0x7054704240515041)) = box30485_6_gram7_run0 := by decide +kernel

private theorem box30485_6_gram7_run : box30485_6_gram1_right.bind (run row30485Orientation.signs 4 0x7054704240515041) = box30485_6_gram7_run0 :=
  box30485_6_gram7_run0_eq

def box30485_6_gram7 : Tree 12 := .close 4 0x7054704240515041
private theorem box30485_6_gram7_checked : box30485_6_gram7.checkToFrom row30485Orientation.signs (fun _ => false) box30485_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box30485_6_gram7_run (by decide +kernel)

def box30485_6_gram1 : Tree 12 := .split 9 0x96a7769496a7769496a74072706550627652 4 5 (99960511574775) box30485_6_gram2 box30485_6_gram7
private theorem box30485_6_gram1_checked : box30485_6_gram1.checkToFrom row30485Orientation.signs (fun _ => false) box30485_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box30485_6_gram1_run box30485_6_gram1_left_eq box30485_6_gram1_right_eq box30485_6_gram2_checked box30485_6_gram7_checked

private def box30485_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_6_gram0_right.bind (run row30485Orientation.signs 15 0x95b696a7769496a7769496a7769496a7769496a7769496a776a565a45461))).map Grid.toRows)
private def box30485_6_gram8_run0 : Option (Grid 12) := box30485_6_gram8_run0Rows.map Grid.ofRows
private theorem box30485_6_gram8_run0_eq : (box30485_6_gram0_right.bind (run row30485Orientation.signs 15 0x95b696a7769496a7769496a7769496a7769496a7769496a776a565a45461)) = box30485_6_gram8_run0 := by decide +kernel

private theorem box30485_6_gram8_run : box30485_6_gram0_right.bind (run row30485Orientation.signs 15 0x95b696a7769496a7769496a7769496a7769496a7769496a776a565a45461) = box30485_6_gram8_run0 :=
  box30485_6_gram8_run0_eq

private def box30485_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_6_gram8_run0 0 0 4 5 (76974812011838) false).map Grid.toRows)
private def box30485_6_gram8_left : Option (Grid 12) := box30485_6_gram8_leftRows.map Grid.ofRows
private theorem box30485_6_gram8_left_eq : splitChild? row30485Orientation.signs box30485_6_gram8_run0 0 0 4 5 (76974812011838) false = box30485_6_gram8_left := by decide +kernel

private def box30485_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_6_gram8_run0 0 0 4 5 (76974812011838) true).map Grid.toRows)
private def box30485_6_gram8_right : Option (Grid 12) := box30485_6_gram8_rightRows.map Grid.ofRows
private theorem box30485_6_gram8_right_eq : splitChild? row30485Orientation.signs box30485_6_gram8_run0 0 0 4 5 (76974812011838) true = box30485_6_gram8_right := by decide +kernel

private def box30485_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_6_gram8_left.bind (run row30485Orientation.signs 32 0x52b6b29696b592b5b26565a4b29495749274756292ba92a7a597a29795b692b696b5a275b26565a49574a9649254756276a9b4a996a7a59795b696b576949574a964756296a795b696b576949574756296a795b696b565a476949574a5647562))).map Grid.toRows)
private def box30485_6_gram9_run0 : Option (Grid 12) := box30485_6_gram9_run0Rows.map Grid.ofRows
private theorem box30485_6_gram9_run0_eq : (box30485_6_gram8_left.bind (run row30485Orientation.signs 32 0x52b6b29696b592b5b26565a4b29495749274756292ba92a7a597a29795b692b696b5a275b26565a49574a9649254756276a9b4a996a7a59795b696b576949574a964756296a795b696b576949574756296a795b696b565a476949574a5647562)) = box30485_6_gram9_run0 := by decide +kernel

private def box30485_6_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_6_gram9_run0.bind (run row30485Orientation.signs 16 0x52b6b29696b592b5b26565a4b29495749274756292ba92a7a597a29795b692b6))).map Grid.toRows)
private def box30485_6_gram9_run32 : Option (Grid 12) := box30485_6_gram9_run32Rows.map Grid.ofRows
private theorem box30485_6_gram9_run32_eq : (box30485_6_gram9_run0.bind (run row30485Orientation.signs 16 0x52b6b29696b592b5b26565a4b29495749274756292ba92a7a597a29795b692b6)) = box30485_6_gram9_run32 := by decide +kernel

private theorem box30485_6_gram9_run : box30485_6_gram8_left.bind (run row30485Orientation.signs 48 0x52b6b29696b592b5b26565a4b29495749274756292ba92a7a597a29795b692b696b5a275b26565a49574a9649254756276a9b4a996a7a59795b696b576949574a964756296a795b696b576949574756296a795b696b565a476949574a5647562) = box30485_6_gram9_run32 :=
  run_from_eq row30485Orientation.signs 32 16 0x52b6b29696b592b5b26565a4b29495749274756292ba92a7a597a29795b692b696b5a275b26565a49574a9649254756276a9b4a996a7a59795b696b576949574a964756296a795b696b576949574756296a795b696b565a476949574a5647562 box30485_6_gram9_run0_eq (box30485_6_gram9_run32_eq)

def box30485_6_gram9 : Tree 12 := .close 48 0x52b6b29696b592b5b26565a4b29495749274756292ba92a7a597a29795b692b696b5a275b26565a49574a9649254756276a9b4a996a7a59795b696b576949574a964756296a795b696b576949574756296a795b696b565a476949574a5647562
private theorem box30485_6_gram9_checked : box30485_6_gram9.checkToFrom row30485Orientation.signs (fun _ => false) box30485_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box30485_6_gram9_run (by decide +kernel)

private def box30485_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_6_gram8_right.bind (run row30485Orientation.signs 7 0xa2b9a29792b6b26565a492749254))).map Grid.toRows)
private def box30485_6_gram10_run0 : Option (Grid 12) := box30485_6_gram10_run0Rows.map Grid.ofRows
private theorem box30485_6_gram10_run0_eq : (box30485_6_gram8_right.bind (run row30485Orientation.signs 7 0xa2b9a29792b6b26565a492749254)) = box30485_6_gram10_run0 := by decide +kernel

private theorem box30485_6_gram10_run : box30485_6_gram8_right.bind (run row30485Orientation.signs 7 0xa2b9a29792b6b26565a492749254) = box30485_6_gram10_run0 :=
  box30485_6_gram10_run0_eq

def box30485_6_gram10 : Tree 12 := .close 7 0xa2b9a29792b6b26565a492749254
private theorem box30485_6_gram10_checked : box30485_6_gram10.checkToFrom row30485Orientation.signs (fun _ => false) box30485_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box30485_6_gram10_run (by decide +kernel)

def box30485_6_gram8 : Tree 12 := .split 15 0x95b696a7769496a7769496a7769496a7769496a7769496a776a565a45461 4 5 (76974812011838) box30485_6_gram9 box30485_6_gram10
private theorem box30485_6_gram8_checked : box30485_6_gram8.checkToFrom row30485Orientation.signs (fun _ => false) box30485_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box30485_6_gram8_run box30485_6_gram8_left_eq box30485_6_gram8_right_eq box30485_6_gram9_checked box30485_6_gram10_checked

def box30485_6_gram0 : Tree 12 := .split 2 0xa2745472 5 6 (115447380884958) box30485_6_gram1 box30485_6_gram8
private theorem box30485_6_gram0_checked : box30485_6_gram0.checkToFrom row30485Orientation.signs (fun _ => false) box30485_6_start = true :=
  Tree.checkToFrom_split_eq box30485_6_gram0_run box30485_6_gram0_left_eq box30485_6_gram0_right_eq box30485_6_gram1_checked box30485_6_gram8_checked

def box30485_6 : CoherenceTree 12 := .box box30485_6_gram0

theorem box30485_6_checked : box30485_6.withAngles row30485Pattern row30485Orientation.signs row30485Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30485Pattern) (s := row30485Orientation.signs) (cuts := row30485Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box30485_6_gram0)
    box30485_6_start_eq box30485_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
