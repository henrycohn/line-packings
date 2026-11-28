module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27074Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27074Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27074 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27074_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27074Pattern row27074Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box27074_2_start : Option (Grid 12) := box27074_2_startRows.map Grid.ofRows
private theorem box27074_2_start_eq : (some (angleStart row27074Pattern row27074Cuts (204526754952379, 204896190859312))) = box27074_2_start := by decide +kernel

private def box27074_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_2_start.bind (run row27074Orientation.signs 6 0xa253321050212150a0435021))).map Grid.toRows)
private def box27074_2_gram0_run0 : Option (Grid 12) := box27074_2_gram0_run0Rows.map Grid.ofRows
private theorem box27074_2_gram0_run0_eq : (box27074_2_start.bind (run row27074Orientation.signs 6 0xa253321050212150a0435021)) = box27074_2_gram0_run0 := by decide +kernel

private theorem box27074_2_gram0_run : box27074_2_start.bind (run row27074Orientation.signs 6 0xa253321050212150a0435021) = box27074_2_gram0_run0 :=
  box27074_2_gram0_run0_eq

private def box27074_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_2_gram0_run0 0 0 0 7 (110324860391599) false).map Grid.toRows)
private def box27074_2_gram0_left : Option (Grid 12) := box27074_2_gram0_leftRows.map Grid.ofRows
private theorem box27074_2_gram0_left_eq : splitChild? row27074Orientation.signs box27074_2_gram0_run0 0 0 0 7 (110324860391599) false = box27074_2_gram0_left := by decide +kernel

private def box27074_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_2_gram0_run0 0 0 0 7 (110324860391599) true).map Grid.toRows)
private def box27074_2_gram0_right : Option (Grid 12) := box27074_2_gram0_rightRows.map Grid.ofRows
private theorem box27074_2_gram0_right_eq : splitChild? row27074Orientation.signs box27074_2_gram0_run0 0 0 0 7 (110324860391599) true = box27074_2_gram0_right := by decide +kernel

private theorem box27074_2_gram1_run : box27074_2_gram0_left.bind (run row27074Orientation.signs 0 0x0) = box27074_2_gram0_left :=
  run_from_zero row27074Orientation.signs 0 box27074_2_gram0_left

private def box27074_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_2_gram0_left 0 0 4 7 (-110324860391599) false).map Grid.toRows)
private def box27074_2_gram1_left : Option (Grid 12) := box27074_2_gram1_leftRows.map Grid.ofRows
private theorem box27074_2_gram1_left_eq : splitChild? row27074Orientation.signs box27074_2_gram0_left 0 0 4 7 (-110324860391599) false = box27074_2_gram1_left := by decide +kernel

private def box27074_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_2_gram0_left 0 0 4 7 (-110324860391599) true).map Grid.toRows)
private def box27074_2_gram1_right : Option (Grid 12) := box27074_2_gram1_rightRows.map Grid.ofRows
private theorem box27074_2_gram1_right_eq : splitChild? row27074Orientation.signs box27074_2_gram0_left 0 0 4 7 (-110324860391599) true = box27074_2_gram1_right := by decide +kernel

private theorem box27074_2_gram2_run : box27074_2_gram1_left.bind (run row27074Orientation.signs 0 0x0) = box27074_2_gram1_left :=
  run_from_zero row27074Orientation.signs 0 box27074_2_gram1_left

private def box27074_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_2_gram1_left 0 0 0 7 (63039195157742) false).map Grid.toRows)
private def box27074_2_gram2_left : Option (Grid 12) := box27074_2_gram2_leftRows.map Grid.ofRows
private theorem box27074_2_gram2_left_eq : splitChild? row27074Orientation.signs box27074_2_gram1_left 0 0 0 7 (63039195157742) false = box27074_2_gram2_left := by decide +kernel

private def box27074_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_2_gram1_left 0 0 0 7 (63039195157742) true).map Grid.toRows)
private def box27074_2_gram2_right : Option (Grid 12) := box27074_2_gram2_rightRows.map Grid.ofRows
private theorem box27074_2_gram2_right_eq : splitChild? row27074Orientation.signs box27074_2_gram1_left 0 0 0 7 (63039195157742) true = box27074_2_gram2_right := by decide +kernel

private def box27074_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_2_gram2_left.bind (run row27074Orientation.signs 15 0xa043a372735073403240423042a732a770a4a074a2735073a07273407430))).map Grid.toRows)
private def box27074_2_gram3_run0 : Option (Grid 12) := box27074_2_gram3_run0Rows.map Grid.ofRows
private theorem box27074_2_gram3_run0_eq : (box27074_2_gram2_left.bind (run row27074Orientation.signs 15 0xa043a372735073403240423042a732a770a4a074a2735073a07273407430)) = box27074_2_gram3_run0 := by decide +kernel

private theorem box27074_2_gram3_run : box27074_2_gram2_left.bind (run row27074Orientation.signs 15 0xa043a372735073403240423042a732a770a4a074a2735073a07273407430) = box27074_2_gram3_run0 :=
  box27074_2_gram3_run0_eq

def box27074_2_gram3 : Tree 12 := .close 15 0xa043a372735073403240423042a732a770a4a074a2735073a07273407430
private theorem box27074_2_gram3_checked : box27074_2_gram3.checkToFrom row27074Orientation.signs (fun _ => false) box27074_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box27074_2_gram3_run (by decide +kernel)

private def box27074_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_2_gram2_right.bind (run row27074Orientation.signs 2 0x70a4a072))).map Grid.toRows)
private def box27074_2_gram4_run0 : Option (Grid 12) := box27074_2_gram4_run0Rows.map Grid.ofRows
private theorem box27074_2_gram4_run0_eq : (box27074_2_gram2_right.bind (run row27074Orientation.signs 2 0x70a4a072)) = box27074_2_gram4_run0 := by decide +kernel

private theorem box27074_2_gram4_run : box27074_2_gram2_right.bind (run row27074Orientation.signs 2 0x70a4a072) = box27074_2_gram4_run0 :=
  box27074_2_gram4_run0_eq

def box27074_2_gram4 : Tree 12 := .close 2 0x70a4a072
private theorem box27074_2_gram4_checked : box27074_2_gram4.checkToFrom row27074Orientation.signs (fun _ => false) box27074_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box27074_2_gram4_run (by decide +kernel)

def box27074_2_gram2 : Tree 12 := .split 0 0x0 0 7 (63039195157742) box27074_2_gram3 box27074_2_gram4
private theorem box27074_2_gram2_checked : box27074_2_gram2.checkToFrom row27074Orientation.signs (fun _ => false) box27074_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box27074_2_gram2_run box27074_2_gram2_left_eq box27074_2_gram2_right_eq box27074_2_gram3_checked box27074_2_gram4_checked

private theorem box27074_2_gram5_run : box27074_2_gram1_right.bind (run row27074Orientation.signs 0 0x0) = box27074_2_gram1_right :=
  run_from_zero row27074Orientation.signs 0 box27074_2_gram1_right

private def box27074_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_2_gram1_right 0 0 0 7 (63039195157742) false).map Grid.toRows)
private def box27074_2_gram5_left : Option (Grid 12) := box27074_2_gram5_leftRows.map Grid.ofRows
private theorem box27074_2_gram5_left_eq : splitChild? row27074Orientation.signs box27074_2_gram1_right 0 0 0 7 (63039195157742) false = box27074_2_gram5_left := by decide +kernel

private def box27074_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_2_gram1_right 0 0 0 7 (63039195157742) true).map Grid.toRows)
private def box27074_2_gram5_right : Option (Grid 12) := box27074_2_gram5_rightRows.map Grid.ofRows
private theorem box27074_2_gram5_right_eq : splitChild? row27074Orientation.signs box27074_2_gram1_right 0 0 0 7 (63039195157742) true = box27074_2_gram5_right := by decide +kernel

private def box27074_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_2_gram5_left.bind (run row27074Orientation.signs 27 0x3240321042a552a3a573a372a532423153214230213073205410321032a750a7a273a253a53250212130732032102130a07232707340))).map Grid.toRows)
private def box27074_2_gram6_run0 : Option (Grid 12) := box27074_2_gram6_run0Rows.map Grid.ofRows
private theorem box27074_2_gram6_run0_eq : (box27074_2_gram5_left.bind (run row27074Orientation.signs 27 0x3240321042a552a3a573a372a532423153214230213073205410321032a750a7a273a253a53250212130732032102130a07232707340)) = box27074_2_gram6_run0 := by decide +kernel

private theorem box27074_2_gram6_run : box27074_2_gram5_left.bind (run row27074Orientation.signs 27 0x3240321042a552a3a573a372a532423153214230213073205410321032a750a7a273a253a53250212130732032102130a07232707340) = box27074_2_gram6_run0 :=
  box27074_2_gram6_run0_eq

def box27074_2_gram6 : Tree 12 := .close 27 0x3240321042a552a3a573a372a532423153214230213073205410321032a750a7a273a253a53250212130732032102130a07232707340
private theorem box27074_2_gram6_checked : box27074_2_gram6.checkToFrom row27074Orientation.signs (fun _ => false) box27074_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box27074_2_gram6_run (by decide +kernel)

private def box27074_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_2_gram5_right.bind (run row27074Orientation.signs 20 0x2130321092a6a253a9819821a5302130321092a63270734074a042a021808270a140a13080a3a072))).map Grid.toRows)
private def box27074_2_gram7_run0 : Option (Grid 12) := box27074_2_gram7_run0Rows.map Grid.ofRows
private theorem box27074_2_gram7_run0_eq : (box27074_2_gram5_right.bind (run row27074Orientation.signs 20 0x2130321092a6a253a9819821a5302130321092a63270734074a042a021808270a140a13080a3a072)) = box27074_2_gram7_run0 := by decide +kernel

private theorem box27074_2_gram7_run : box27074_2_gram5_right.bind (run row27074Orientation.signs 20 0x2130321092a6a253a9819821a5302130321092a63270734074a042a021808270a140a13080a3a072) = box27074_2_gram7_run0 :=
  box27074_2_gram7_run0_eq

private def box27074_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_2_gram7_run0 0 0 4 7 (-41611418001269) false).map Grid.toRows)
private def box27074_2_gram7_left : Option (Grid 12) := box27074_2_gram7_leftRows.map Grid.ofRows
private theorem box27074_2_gram7_left_eq : splitChild? row27074Orientation.signs box27074_2_gram7_run0 0 0 4 7 (-41611418001269) false = box27074_2_gram7_left := by decide +kernel

private def box27074_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_2_gram7_run0 0 0 4 7 (-41611418001269) true).map Grid.toRows)
private def box27074_2_gram7_right : Option (Grid 12) := box27074_2_gram7_rightRows.map Grid.ofRows
private theorem box27074_2_gram7_right_eq : splitChild? row27074Orientation.signs box27074_2_gram7_run0 0 0 4 7 (-41611418001269) true = box27074_2_gram7_right := by decide +kernel

private def box27074_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_2_gram7_left.bind (run row27074Orientation.signs 4 0x10a4a174a0747140))).map Grid.toRows)
private def box27074_2_gram8_run0 : Option (Grid 12) := box27074_2_gram8_run0Rows.map Grid.ofRows
private theorem box27074_2_gram8_run0_eq : (box27074_2_gram7_left.bind (run row27074Orientation.signs 4 0x10a4a174a0747140)) = box27074_2_gram8_run0 := by decide +kernel

private theorem box27074_2_gram8_run : box27074_2_gram7_left.bind (run row27074Orientation.signs 4 0x10a4a174a0747140) = box27074_2_gram8_run0 :=
  box27074_2_gram8_run0_eq

def box27074_2_gram8 : Tree 12 := .close 4 0x10a4a174a0747140
private theorem box27074_2_gram8_checked : box27074_2_gram8.checkToFrom row27074Orientation.signs (fun _ => false) box27074_2_gram7_left = true :=
  Tree.checkToFrom_close_eq box27074_2_gram8_run (by decide +kernel)

private def box27074_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_2_gram7_right.bind (run row27074Orientation.signs 32 0x97b5b78597428532829195215321324042302130321085b995b842a792a6a2969274917482a3a2839843a96285328291a9819781423198219521932153213240214082304230321092a692749174a253a9629742a98197819281324198219721532182702140423097b842a797a4b753a253984380434231932184703270734071403210))).map Grid.toRows)
private def box27074_2_gram9_run0 : Option (Grid 12) := box27074_2_gram9_run0Rows.map Grid.ofRows
private theorem box27074_2_gram9_run0_eq : (box27074_2_gram7_right.bind (run row27074Orientation.signs 32 0x97b5b78597428532829195215321324042302130321085b995b842a792a6a2969274917482a3a2839843a96285328291a9819781423198219521932153213240214082304230321092a692749174a253a9629742a98197819281324198219721532182702140423097b842a797a4b753a253984380434231932184703270734071403210)) = box27074_2_gram9_run0 := by decide +kernel

private def box27074_2_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_2_gram9_run0.bind (run row27074Orientation.signs 32 0x97b5b78597428532829195215321324042302130321085b995b842a792a6a2969274917482a3a2839843a96285328291a981978142319821952193215321324021408230))).map Grid.toRows)
private def box27074_2_gram9_run32 : Option (Grid 12) := box27074_2_gram9_run32Rows.map Grid.ofRows
private theorem box27074_2_gram9_run32_eq : (box27074_2_gram9_run0.bind (run row27074Orientation.signs 32 0x97b5b78597428532829195215321324042302130321085b995b842a792a6a2969274917482a3a2839843a96285328291a981978142319821952193215321324021408230)) = box27074_2_gram9_run32 := by decide +kernel

private def box27074_2_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_2_gram9_run32.bind (run row27074Orientation.signs 2 0x97b5b785))).map Grid.toRows)
private def box27074_2_gram9_run64 : Option (Grid 12) := box27074_2_gram9_run64Rows.map Grid.ofRows
private theorem box27074_2_gram9_run64_eq : (box27074_2_gram9_run32.bind (run row27074Orientation.signs 2 0x97b5b785)) = box27074_2_gram9_run64 := by decide +kernel

private theorem box27074_2_gram9_run : box27074_2_gram7_right.bind (run row27074Orientation.signs 66 0x97b5b78597428532829195215321324042302130321085b995b842a792a6a2969274917482a3a2839843a96285328291a9819781423198219521932153213240214082304230321092a692749174a253a9629742a98197819281324198219721532182702140423097b842a797a4b753a253984380434231932184703270734071403210) = box27074_2_gram9_run64 :=
  run_from_eq row27074Orientation.signs 32 34 0x97b5b78597428532829195215321324042302130321085b995b842a792a6a2969274917482a3a2839843a96285328291a9819781423198219521932153213240214082304230321092a692749174a253a9629742a98197819281324198219721532182702140423097b842a797a4b753a253984380434231932184703270734071403210 box27074_2_gram9_run0_eq (run_from_eq row27074Orientation.signs 32 2 0x97b5b78597428532829195215321324042302130321085b995b842a792a6a2969274917482a3a2839843a96285328291a981978142319821952193215321324021408230 box27074_2_gram9_run32_eq (box27074_2_gram9_run64_eq))

def box27074_2_gram9 : Tree 12 := .close 66 0x97b5b78597428532829195215321324042302130321085b995b842a792a6a2969274917482a3a2839843a96285328291a9819781423198219521932153213240214082304230321092a692749174a253a9629742a98197819281324198219721532182702140423097b842a797a4b753a253984380434231932184703270734071403210
private theorem box27074_2_gram9_checked : box27074_2_gram9.checkToFrom row27074Orientation.signs (fun _ => false) box27074_2_gram7_right = true :=
  Tree.checkToFrom_close_eq box27074_2_gram9_run (by decide +kernel)

def box27074_2_gram7 : Tree 12 := .split 20 0x2130321092a6a253a9819821a5302130321092a63270734074a042a021808270a140a13080a3a072 4 7 (-41611418001269) box27074_2_gram8 box27074_2_gram9
private theorem box27074_2_gram7_checked : box27074_2_gram7.checkToFrom row27074Orientation.signs (fun _ => false) box27074_2_gram5_right = true :=
  Tree.checkToFrom_split_eq box27074_2_gram7_run box27074_2_gram7_left_eq box27074_2_gram7_right_eq box27074_2_gram8_checked box27074_2_gram9_checked

def box27074_2_gram5 : Tree 12 := .split 0 0x0 0 7 (63039195157742) box27074_2_gram6 box27074_2_gram7
private theorem box27074_2_gram5_checked : box27074_2_gram5.checkToFrom row27074Orientation.signs (fun _ => false) box27074_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box27074_2_gram5_run box27074_2_gram5_left_eq box27074_2_gram5_right_eq box27074_2_gram6_checked box27074_2_gram7_checked

def box27074_2_gram1 : Tree 12 := .split 0 0x0 4 7 (-110324860391599) box27074_2_gram2 box27074_2_gram5
private theorem box27074_2_gram1_checked : box27074_2_gram1.checkToFrom row27074Orientation.signs (fun _ => false) box27074_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27074_2_gram1_run box27074_2_gram1_left_eq box27074_2_gram1_right_eq box27074_2_gram2_checked box27074_2_gram5_checked

private def box27074_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_2_gram0_right.bind (run row27074Orientation.signs 3 0xa13080a3a072))).map Grid.toRows)
private def box27074_2_gram10_run0 : Option (Grid 12) := box27074_2_gram10_run0Rows.map Grid.ofRows
private theorem box27074_2_gram10_run0_eq : (box27074_2_gram0_right.bind (run row27074Orientation.signs 3 0xa13080a3a072)) = box27074_2_gram10_run0 := by decide +kernel

private theorem box27074_2_gram10_run : box27074_2_gram0_right.bind (run row27074Orientation.signs 3 0xa13080a3a072) = box27074_2_gram10_run0 :=
  box27074_2_gram10_run0_eq

private def box27074_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_2_gram10_run0 0 0 4 7 (-110324860391599) false).map Grid.toRows)
private def box27074_2_gram10_left : Option (Grid 12) := box27074_2_gram10_leftRows.map Grid.ofRows
private theorem box27074_2_gram10_left_eq : splitChild? row27074Orientation.signs box27074_2_gram10_run0 0 0 4 7 (-110324860391599) false = box27074_2_gram10_left := by decide +kernel

private def box27074_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_2_gram10_run0 0 0 4 7 (-110324860391599) true).map Grid.toRows)
private def box27074_2_gram10_right : Option (Grid 12) := box27074_2_gram10_rightRows.map Grid.ofRows
private theorem box27074_2_gram10_right_eq : splitChild? row27074Orientation.signs box27074_2_gram10_run0 0 0 4 7 (-110324860391599) true = box27074_2_gram10_right := by decide +kernel

private def box27074_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_2_gram10_left.bind (run row27074Orientation.signs 4 0x804384a742a771a4))).map Grid.toRows)
private def box27074_2_gram11_run0 : Option (Grid 12) := box27074_2_gram11_run0Rows.map Grid.ofRows
private theorem box27074_2_gram11_run0_eq : (box27074_2_gram10_left.bind (run row27074Orientation.signs 4 0x804384a742a771a4)) = box27074_2_gram11_run0 := by decide +kernel

private theorem box27074_2_gram11_run : box27074_2_gram10_left.bind (run row27074Orientation.signs 4 0x804384a742a771a4) = box27074_2_gram11_run0 :=
  box27074_2_gram11_run0_eq

private def box27074_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_2_gram11_run0 0 0 0 7 (157610525625455) false).map Grid.toRows)
private def box27074_2_gram11_left : Option (Grid 12) := box27074_2_gram11_leftRows.map Grid.ofRows
private theorem box27074_2_gram11_left_eq : splitChild? row27074Orientation.signs box27074_2_gram11_run0 0 0 0 7 (157610525625455) false = box27074_2_gram11_left := by decide +kernel

private def box27074_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_2_gram11_run0 0 0 0 7 (157610525625455) true).map Grid.toRows)
private def box27074_2_gram11_right : Option (Grid 12) := box27074_2_gram11_rightRows.map Grid.ofRows
private theorem box27074_2_gram11_right_eq : splitChild? row27074Orientation.signs box27074_2_gram11_run0 0 0 0 7 (157610525625455) true = box27074_2_gram11_right := by decide +kernel

private def box27074_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_2_gram11_left.bind (run row27074Orientation.signs 10 0x84a08470742080a3a07242312180827032707340))).map Grid.toRows)
private def box27074_2_gram12_run0 : Option (Grid 12) := box27074_2_gram12_run0Rows.map Grid.ofRows
private theorem box27074_2_gram12_run0_eq : (box27074_2_gram11_left.bind (run row27074Orientation.signs 10 0x84a08470742080a3a07242312180827032707340)) = box27074_2_gram12_run0 := by decide +kernel

private theorem box27074_2_gram12_run : box27074_2_gram11_left.bind (run row27074Orientation.signs 10 0x84a08470742080a3a07242312180827032707340) = box27074_2_gram12_run0 :=
  box27074_2_gram12_run0_eq

def box27074_2_gram12 : Tree 12 := .close 10 0x84a08470742080a3a07242312180827032707340
private theorem box27074_2_gram12_checked : box27074_2_gram12.checkToFrom row27074Orientation.signs (fun _ => false) box27074_2_gram11_left = true :=
  Tree.checkToFrom_close_eq box27074_2_gram12_run (by decide +kernel)

private def box27074_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_2_gram11_right.bind (run row27074Orientation.signs 5 0xa083a072708180718170))).map Grid.toRows)
private def box27074_2_gram13_run0 : Option (Grid 12) := box27074_2_gram13_run0Rows.map Grid.ofRows
private theorem box27074_2_gram13_run0_eq : (box27074_2_gram11_right.bind (run row27074Orientation.signs 5 0xa083a072708180718170)) = box27074_2_gram13_run0 := by decide +kernel

private theorem box27074_2_gram13_run : box27074_2_gram11_right.bind (run row27074Orientation.signs 5 0xa083a072708180718170) = box27074_2_gram13_run0 :=
  box27074_2_gram13_run0_eq

def box27074_2_gram13 : Tree 12 := .close 5 0xa083a072708180718170
private theorem box27074_2_gram13_checked : box27074_2_gram13.checkToFrom row27074Orientation.signs (fun _ => false) box27074_2_gram11_right = true :=
  Tree.checkToFrom_close_eq box27074_2_gram13_run (by decide +kernel)

def box27074_2_gram11 : Tree 12 := .split 4 0x804384a742a771a4 0 7 (157610525625455) box27074_2_gram12 box27074_2_gram13
private theorem box27074_2_gram11_checked : box27074_2_gram11.checkToFrom row27074Orientation.signs (fun _ => false) box27074_2_gram10_left = true :=
  Tree.checkToFrom_split_eq box27074_2_gram11_run box27074_2_gram11_left_eq box27074_2_gram11_right_eq box27074_2_gram12_checked box27074_2_gram13_checked

private def box27074_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_2_gram10_right.bind (run row27074Orientation.signs 1 0x7041))).map Grid.toRows)
private def box27074_2_gram14_run0 : Option (Grid 12) := box27074_2_gram14_run0Rows.map Grid.ofRows
private theorem box27074_2_gram14_run0_eq : (box27074_2_gram10_right.bind (run row27074Orientation.signs 1 0x7041)) = box27074_2_gram14_run0 := by decide +kernel

private theorem box27074_2_gram14_run : box27074_2_gram10_right.bind (run row27074Orientation.signs 1 0x7041) = box27074_2_gram14_run0 :=
  box27074_2_gram14_run0_eq

private def box27074_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_2_gram14_run0 0 0 4 7 (-63039195157743) false).map Grid.toRows)
private def box27074_2_gram14_left : Option (Grid 12) := box27074_2_gram14_leftRows.map Grid.ofRows
private theorem box27074_2_gram14_left_eq : splitChild? row27074Orientation.signs box27074_2_gram14_run0 0 0 4 7 (-63039195157743) false = box27074_2_gram14_left := by decide +kernel

private def box27074_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_2_gram14_run0 0 0 4 7 (-63039195157743) true).map Grid.toRows)
private def box27074_2_gram14_right : Option (Grid 12) := box27074_2_gram14_rightRows.map Grid.ofRows
private theorem box27074_2_gram14_right_eq : splitChild? row27074Orientation.signs box27074_2_gram14_run0 0 0 4 7 (-63039195157743) true = box27074_2_gram14_right := by decide +kernel

private def box27074_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_2_gram14_left.bind (run row27074Orientation.signs 14 0x8072829192a670a498a1a981a041a031a130a17480a3a07270417140))).map Grid.toRows)
private def box27074_2_gram15_run0 : Option (Grid 12) := box27074_2_gram15_run0Rows.map Grid.ofRows
private theorem box27074_2_gram15_run0_eq : (box27074_2_gram14_left.bind (run row27074Orientation.signs 14 0x8072829192a670a498a1a981a041a031a130a17480a3a07270417140)) = box27074_2_gram15_run0 := by decide +kernel

private theorem box27074_2_gram15_run : box27074_2_gram14_left.bind (run row27074Orientation.signs 14 0x8072829192a670a498a1a981a041a031a130a17480a3a07270417140) = box27074_2_gram15_run0 :=
  box27074_2_gram15_run0_eq

def box27074_2_gram15 : Tree 12 := .close 14 0x8072829192a670a498a1a981a041a031a130a17480a3a07270417140
private theorem box27074_2_gram15_checked : box27074_2_gram15.checkToFrom row27074Orientation.signs (fun _ => false) box27074_2_gram14_left = true :=
  Tree.checkToFrom_close_eq box27074_2_gram15_run (by decide +kernel)

private def box27074_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_2_gram14_right.bind (run row27074Orientation.signs 32 0x80728291982121808270813092a6a253804380728291a981982184a0218082708430321092a6a253804380728291982184a021808270321092a6a2538043a07280728291a981a571982184a021808270a140321092a6a2538043a072a981a571a041982184a021808270a140321092a6a174a2538043a981a571a04184a021808270a1407140a130a17480a3a07270417140))).map Grid.toRows)
private def box27074_2_gram16_run0 : Option (Grid 12) := box27074_2_gram16_run0Rows.map Grid.ofRows
private theorem box27074_2_gram16_run0_eq : (box27074_2_gram14_right.bind (run row27074Orientation.signs 32 0x80728291982121808270813092a6a253804380728291a981982184a0218082708430321092a6a253804380728291982184a021808270321092a6a2538043a07280728291a981a571982184a021808270a140321092a6a2538043a072a981a571a041982184a021808270a140321092a6a174a2538043a981a571a04184a021808270a1407140a130a17480a3a07270417140)) = box27074_2_gram16_run0 := by decide +kernel

private def box27074_2_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_2_gram16_run0.bind (run row27074Orientation.signs 32 0x80728291982121808270813092a6a253804380728291a981982184a0218082708430321092a6a253804380728291982184a021808270321092a6a2538043a07280728291a981a571982184a021808270a140))).map Grid.toRows)
private def box27074_2_gram16_run32 : Option (Grid 12) := box27074_2_gram16_run32Rows.map Grid.ofRows
private theorem box27074_2_gram16_run32_eq : (box27074_2_gram16_run0.bind (run row27074Orientation.signs 32 0x80728291982121808270813092a6a253804380728291a981982184a0218082708430321092a6a253804380728291982184a021808270321092a6a2538043a07280728291a981a571982184a021808270a140)) = box27074_2_gram16_run32 := by decide +kernel

private def box27074_2_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_2_gram16_run32.bind (run row27074Orientation.signs 9 0x80728291982121808270813092a6a2538043))).map Grid.toRows)
private def box27074_2_gram16_run64 : Option (Grid 12) := box27074_2_gram16_run64Rows.map Grid.ofRows
private theorem box27074_2_gram16_run64_eq : (box27074_2_gram16_run32.bind (run row27074Orientation.signs 9 0x80728291982121808270813092a6a2538043)) = box27074_2_gram16_run64 := by decide +kernel

private theorem box27074_2_gram16_run : box27074_2_gram14_right.bind (run row27074Orientation.signs 73 0x80728291982121808270813092a6a253804380728291a981982184a0218082708430321092a6a253804380728291982184a021808270321092a6a2538043a07280728291a981a571982184a021808270a140321092a6a2538043a072a981a571a041982184a021808270a140321092a6a174a2538043a981a571a04184a021808270a1407140a130a17480a3a07270417140) = box27074_2_gram16_run64 :=
  run_from_eq row27074Orientation.signs 32 41 0x80728291982121808270813092a6a253804380728291a981982184a0218082708430321092a6a253804380728291982184a021808270321092a6a2538043a07280728291a981a571982184a021808270a140321092a6a2538043a072a981a571a041982184a021808270a140321092a6a174a2538043a981a571a04184a021808270a1407140a130a17480a3a07270417140 box27074_2_gram16_run0_eq (run_from_eq row27074Orientation.signs 32 9 0x80728291982121808270813092a6a253804380728291a981982184a0218082708430321092a6a253804380728291982184a021808270321092a6a2538043a07280728291a981a571982184a021808270a140 box27074_2_gram16_run32_eq (box27074_2_gram16_run64_eq))

def box27074_2_gram16 : Tree 12 := .close 73 0x80728291982121808270813092a6a253804380728291a981982184a0218082708430321092a6a253804380728291982184a021808270321092a6a2538043a07280728291a981a571982184a021808270a140321092a6a2538043a072a981a571a041982184a021808270a140321092a6a174a2538043a981a571a04184a021808270a1407140a130a17480a3a07270417140
private theorem box27074_2_gram16_checked : box27074_2_gram16.checkToFrom row27074Orientation.signs (fun _ => false) box27074_2_gram14_right = true :=
  Tree.checkToFrom_close_eq box27074_2_gram16_run (by decide +kernel)

def box27074_2_gram14 : Tree 12 := .split 1 0x7041 4 7 (-63039195157743) box27074_2_gram15 box27074_2_gram16
private theorem box27074_2_gram14_checked : box27074_2_gram14.checkToFrom row27074Orientation.signs (fun _ => false) box27074_2_gram10_right = true :=
  Tree.checkToFrom_split_eq box27074_2_gram14_run box27074_2_gram14_left_eq box27074_2_gram14_right_eq box27074_2_gram15_checked box27074_2_gram16_checked

def box27074_2_gram10 : Tree 12 := .split 3 0xa13080a3a072 4 7 (-110324860391599) box27074_2_gram11 box27074_2_gram14
private theorem box27074_2_gram10_checked : box27074_2_gram10.checkToFrom row27074Orientation.signs (fun _ => false) box27074_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27074_2_gram10_run box27074_2_gram10_left_eq box27074_2_gram10_right_eq box27074_2_gram11_checked box27074_2_gram14_checked

def box27074_2_gram0 : Tree 12 := .split 6 0xa253321050212150a0435021 0 7 (110324860391599) box27074_2_gram1 box27074_2_gram10
private theorem box27074_2_gram0_checked : box27074_2_gram0.checkToFrom row27074Orientation.signs (fun _ => false) box27074_2_start = true :=
  Tree.checkToFrom_split_eq box27074_2_gram0_run box27074_2_gram0_left_eq box27074_2_gram0_right_eq box27074_2_gram1_checked box27074_2_gram10_checked

def box27074_2 : CoherenceTree 12 := .box box27074_2_gram0

theorem box27074_2_checked : box27074_2.withAngles row27074Pattern row27074Orientation.signs row27074Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27074Pattern) (s := row27074Orientation.signs) (cuts := row27074Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box27074_2_gram0)
    box27074_2_start_eq box27074_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
