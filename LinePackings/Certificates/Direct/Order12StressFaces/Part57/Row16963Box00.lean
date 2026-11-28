module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part57.Row16963Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part57.Row16963Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 16963 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box16963_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row16963Pattern row16963Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box16963_0_start : Option (Grid 12) := box16963_0_startRows.map Grid.ofRows
private theorem box16963_0_start_eq : (some (angleStart row16963Pattern row16963Cuts (203787883138514, 205265626766245))) = box16963_0_start := by decide +kernel

private def box16963_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_0_start.bind (run row16963Orientation.signs 8 0x40212140a2b5b2a55187a2b55142a042))).map Grid.toRows)
private def box16963_0_gram0_run0 : Option (Grid 12) := box16963_0_gram0_run0Rows.map Grid.ofRows
private theorem box16963_0_gram0_run0_eq : (box16963_0_start.bind (run row16963Orientation.signs 8 0x40212140a2b5b2a55187a2b55142a042)) = box16963_0_gram0_run0 := by decide +kernel

private theorem box16963_0_gram0_run : box16963_0_start.bind (run row16963Orientation.signs 8 0x40212140a2b5b2a55187a2b55142a042) = box16963_0_gram0_run0 :=
  box16963_0_gram0_run0_eq

private def box16963_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_0_gram0_run0 0 0 0 4 (67058117730288) false).map Grid.toRows)
private def box16963_0_gram0_left : Option (Grid 12) := box16963_0_gram0_leftRows.map Grid.ofRows
private theorem box16963_0_gram0_left_eq : splitChild? row16963Orientation.signs box16963_0_gram0_run0 0 0 0 4 (67058117730288) false = box16963_0_gram0_left := by decide +kernel

private def box16963_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_0_gram0_run0 0 0 0 4 (67058117730288) true).map Grid.toRows)
private def box16963_0_gram0_right : Option (Grid 12) := box16963_0_gram0_rightRows.map Grid.ofRows
private theorem box16963_0_gram0_right_eq : splitChild? row16963Orientation.signs box16963_0_gram0_run0 0 0 0 4 (67058117730288) true = box16963_0_gram0_right := by decide +kernel

private def box16963_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_0_gram0_left.bind (run row16963Orientation.signs 32 0xb0a940a9b2a5b175b4a2b0a2b052a0425042a2b5b7a5b4a5b2a554a2a276a2b5b2a5a794a742a240a2b5b2a5a042a2b5b2a5a240a042a2b5b2a5a2b5b2a5a2b5b2a5a2949240a2b5b2a5a294a09494609240a0966072704294607064))).map Grid.toRows)
private def box16963_0_gram1_run0 : Option (Grid 12) := box16963_0_gram1_run0Rows.map Grid.ofRows
private theorem box16963_0_gram1_run0_eq : (box16963_0_gram0_left.bind (run row16963Orientation.signs 32 0xb0a940a9b2a5b175b4a2b0a2b052a0425042a2b5b7a5b4a5b2a554a2a276a2b5b2a5a794a742a240a2b5b2a5a042a2b5b2a5a240a042a2b5b2a5a2b5b2a5a2b5b2a5a2949240a2b5b2a5a294a09494609240a0966072704294607064)) = box16963_0_gram1_run0 := by decide +kernel

private def box16963_0_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_0_gram1_run0.bind (run row16963Orientation.signs 14 0xb0a940a9b2a5b175b4a2b0a2b052a0425042a2b5b7a5b4a5b2a554a2))).map Grid.toRows)
private def box16963_0_gram1_run32 : Option (Grid 12) := box16963_0_gram1_run32Rows.map Grid.ofRows
private theorem box16963_0_gram1_run32_eq : (box16963_0_gram1_run0.bind (run row16963Orientation.signs 14 0xb0a940a9b2a5b175b4a2b0a2b052a0425042a2b5b7a5b4a5b2a554a2)) = box16963_0_gram1_run32 := by decide +kernel

private theorem box16963_0_gram1_run : box16963_0_gram0_left.bind (run row16963Orientation.signs 46 0xb0a940a9b2a5b175b4a2b0a2b052a0425042a2b5b7a5b4a5b2a554a2a276a2b5b2a5a794a742a240a2b5b2a5a042a2b5b2a5a240a042a2b5b2a5a2b5b2a5a2b5b2a5a2949240a2b5b2a5a294a09494609240a0966072704294607064) = box16963_0_gram1_run32 :=
  run_from_eq row16963Orientation.signs 32 14 0xb0a940a9b2a5b175b4a2b0a2b052a0425042a2b5b7a5b4a5b2a554a2a276a2b5b2a5a794a742a240a2b5b2a5a042a2b5b2a5a240a042a2b5b2a5a2b5b2a5a2b5b2a5a2949240a2b5b2a5a294a09494609240a0966072704294607064 box16963_0_gram1_run0_eq (box16963_0_gram1_run32_eq)

private def box16963_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_0_gram1_run32 0 0 0 4 (34397800689857) false).map Grid.toRows)
private def box16963_0_gram1_left : Option (Grid 12) := box16963_0_gram1_leftRows.map Grid.ofRows
private theorem box16963_0_gram1_left_eq : splitChild? row16963Orientation.signs box16963_0_gram1_run32 0 0 0 4 (34397800689857) false = box16963_0_gram1_left := by decide +kernel

private def box16963_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_0_gram1_run32 0 0 0 4 (34397800689857) true).map Grid.toRows)
private def box16963_0_gram1_right : Option (Grid 12) := box16963_0_gram1_rightRows.map Grid.ofRows
private theorem box16963_0_gram1_right_eq : splitChild? row16963Orientation.signs box16963_0_gram1_run32 0 0 0 4 (34397800689857) true = box16963_0_gram1_right := by decide +kernel

private def box16963_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_0_gram1_left.bind (run row16963Orientation.signs 3 0xa094a0429460))).map Grid.toRows)
private def box16963_0_gram2_run0 : Option (Grid 12) := box16963_0_gram2_run0Rows.map Grid.ofRows
private theorem box16963_0_gram2_run0_eq : (box16963_0_gram1_left.bind (run row16963Orientation.signs 3 0xa094a0429460)) = box16963_0_gram2_run0 := by decide +kernel

private theorem box16963_0_gram2_run : box16963_0_gram1_left.bind (run row16963Orientation.signs 3 0xa094a0429460) = box16963_0_gram2_run0 :=
  box16963_0_gram2_run0_eq

def box16963_0_gram2 : Tree 12 := .close 3 0xa094a0429460
private theorem box16963_0_gram2_checked : box16963_0_gram2.checkToFrom row16963Orientation.signs (fun _ => false) box16963_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box16963_0_gram2_run (by decide +kernel)

private def box16963_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_0_gram1_right.bind (run row16963Orientation.signs 9 0xb182b142b432b1328271b340324021404310))).map Grid.toRows)
private def box16963_0_gram3_run0 : Option (Grid 12) := box16963_0_gram3_run0Rows.map Grid.ofRows
private theorem box16963_0_gram3_run0_eq : (box16963_0_gram1_right.bind (run row16963Orientation.signs 9 0xb182b142b432b1328271b340324021404310)) = box16963_0_gram3_run0 := by decide +kernel

private theorem box16963_0_gram3_run : box16963_0_gram1_right.bind (run row16963Orientation.signs 9 0xb182b142b432b1328271b340324021404310) = box16963_0_gram3_run0 :=
  box16963_0_gram3_run0_eq

def box16963_0_gram3 : Tree 12 := .close 9 0xb182b142b432b1328271b340324021404310
private theorem box16963_0_gram3_checked : box16963_0_gram3.checkToFrom row16963Orientation.signs (fun _ => false) box16963_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box16963_0_gram3_run (by decide +kernel)

def box16963_0_gram1 : Tree 12 := .split 46 0xb0a940a9b2a5b175b4a2b0a2b052a0425042a2b5b7a5b4a5b2a554a2a276a2b5b2a5a794a742a240a2b5b2a5a042a2b5b2a5a240a042a2b5b2a5a2b5b2a5a2b5b2a5a2949240a2b5b2a5a294a09494609240a0966072704294607064 0 4 (34397800689857) box16963_0_gram2 box16963_0_gram3
private theorem box16963_0_gram1_checked : box16963_0_gram1.checkToFrom row16963Orientation.signs (fun _ => false) box16963_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box16963_0_gram1_run box16963_0_gram1_left_eq box16963_0_gram1_right_eq box16963_0_gram2_checked box16963_0_gram3_checked

private def box16963_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_0_gram0_right.bind (run row16963Orientation.signs 32 0x54bab4a5654254bab4a554ba5487b4a5842140219460214054ba5487a096716460726142704282718421402121407064914360428271402121404310617240212140))).map Grid.toRows)
private def box16963_0_gram4_run0 : Option (Grid 12) := box16963_0_gram4_run0Rows.map Grid.ofRows
private theorem box16963_0_gram4_run0_eq : (box16963_0_gram0_right.bind (run row16963Orientation.signs 32 0x54bab4a5654254bab4a554ba5487b4a5842140219460214054ba5487a096716460726142704282718421402121407064914360428271402121404310617240212140)) = box16963_0_gram4_run0 := by decide +kernel

private def box16963_0_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_0_gram4_run0.bind (run row16963Orientation.signs 1 0x54ba))).map Grid.toRows)
private def box16963_0_gram4_run32 : Option (Grid 12) := box16963_0_gram4_run32Rows.map Grid.ofRows
private theorem box16963_0_gram4_run32_eq : (box16963_0_gram4_run0.bind (run row16963Orientation.signs 1 0x54ba)) = box16963_0_gram4_run32 := by decide +kernel

private theorem box16963_0_gram4_run : box16963_0_gram0_right.bind (run row16963Orientation.signs 33 0x54bab4a5654254bab4a554ba5487b4a5842140219460214054ba5487a096716460726142704282718421402121407064914360428271402121404310617240212140) = box16963_0_gram4_run32 :=
  run_from_eq row16963Orientation.signs 32 1 0x54bab4a5654254bab4a554ba5487b4a5842140219460214054ba5487a096716460726142704282718421402121407064914360428271402121404310617240212140 box16963_0_gram4_run0_eq (box16963_0_gram4_run32_eq)

private def box16963_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_0_gram4_run32 0 0 0 4 (88940908688259) false).map Grid.toRows)
private def box16963_0_gram4_left : Option (Grid 12) := box16963_0_gram4_leftRows.map Grid.ofRows
private theorem box16963_0_gram4_left_eq : splitChild? row16963Orientation.signs box16963_0_gram4_run32 0 0 0 4 (88940908688259) false = box16963_0_gram4_left := by decide +kernel

private def box16963_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_0_gram4_run32 0 0 0 4 (88940908688259) true).map Grid.toRows)
private def box16963_0_gram4_right : Option (Grid 12) := box16963_0_gram4_rightRows.map Grid.ofRows
private theorem box16963_0_gram4_right_eq : splitChild? row16963Orientation.signs box16963_0_gram4_run32 0 0 0 4 (88940908688259) true = box16963_0_gram4_right := by decide +kernel

private def box16963_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_0_gram4_left.bind (run row16963Orientation.signs 32 0xa05454a3504354a25382a04254328271a241a360a150a340534054205320512054ba538750a65086a2b5b4a5b2a5a06550a4a294a09471649243658254825182607273426342614280427042843281328271a3419231532194603240914021404310))).map Grid.toRows)
private def box16963_0_gram5_run0 : Option (Grid 12) := box16963_0_gram5_run0Rows.map Grid.ofRows
private theorem box16963_0_gram5_run0_eq : (box16963_0_gram4_left.bind (run row16963Orientation.signs 32 0xa05454a3504354a25382a04254328271a241a360a150a340534054205320512054ba538750a65086a2b5b4a5b2a5a06550a4a294a09471649243658254825182607273426342614280427042843281328271a3419231532194603240914021404310)) = box16963_0_gram5_run0 := by decide +kernel

private def box16963_0_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_0_gram5_run0.bind (run row16963Orientation.signs 17 0xa05454a3504354a25382a04254328271a241a360a150a340534054205320512054ba))).map Grid.toRows)
private def box16963_0_gram5_run32 : Option (Grid 12) := box16963_0_gram5_run32Rows.map Grid.ofRows
private theorem box16963_0_gram5_run32_eq : (box16963_0_gram5_run0.bind (run row16963Orientation.signs 17 0xa05454a3504354a25382a04254328271a241a360a150a340534054205320512054ba)) = box16963_0_gram5_run32 := by decide +kernel

private theorem box16963_0_gram5_run : box16963_0_gram4_left.bind (run row16963Orientation.signs 49 0xa05454a3504354a25382a04254328271a241a360a150a340534054205320512054ba538750a65086a2b5b4a5b2a5a06550a4a294a09471649243658254825182607273426342614280427042843281328271a3419231532194603240914021404310) = box16963_0_gram5_run32 :=
  run_from_eq row16963Orientation.signs 32 17 0xa05454a3504354a25382a04254328271a241a360a150a340534054205320512054ba538750a65086a2b5b4a5b2a5a06550a4a294a09471649243658254825182607273426342614280427042843281328271a3419231532194603240914021404310 box16963_0_gram5_run0_eq (box16963_0_gram5_run32_eq)

def box16963_0_gram5 : Tree 12 := .close 49 0xa05454a3504354a25382a04254328271a241a360a150a340534054205320512054ba538750a65086a2b5b4a5b2a5a06550a4a294a09471649243658254825182607273426342614280427042843281328271a3419231532194603240914021404310
private theorem box16963_0_gram5_checked : box16963_0_gram5.checkToFrom row16963Orientation.signs (fun _ => false) box16963_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box16963_0_gram5_run (by decide +kernel)

private def box16963_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_0_gram4_right.bind (run row16963Orientation.signs 32 0x7083805350435382805285325432827153403240214082308130532054104310321054ba53875086b4a5806573647164806365825482518261427042604282714031842153216340324021404310))).map Grid.toRows)
private def box16963_0_gram6_run0 : Option (Grid 12) := box16963_0_gram6_run0Rows.map Grid.ofRows
private theorem box16963_0_gram6_run0_eq : (box16963_0_gram4_right.bind (run row16963Orientation.signs 32 0x7083805350435382805285325432827153403240214082308130532054104310321054ba53875086b4a5806573647164806365825482518261427042604282714031842153216340324021404310)) = box16963_0_gram6_run0 := by decide +kernel

private def box16963_0_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_0_gram6_run0.bind (run row16963Orientation.signs 7 0x7083805350435382805285325432))).map Grid.toRows)
private def box16963_0_gram6_run32 : Option (Grid 12) := box16963_0_gram6_run32Rows.map Grid.ofRows
private theorem box16963_0_gram6_run32_eq : (box16963_0_gram6_run0.bind (run row16963Orientation.signs 7 0x7083805350435382805285325432)) = box16963_0_gram6_run32 := by decide +kernel

private theorem box16963_0_gram6_run : box16963_0_gram4_right.bind (run row16963Orientation.signs 39 0x7083805350435382805285325432827153403240214082308130532054104310321054ba53875086b4a5806573647164806365825482518261427042604282714031842153216340324021404310) = box16963_0_gram6_run32 :=
  run_from_eq row16963Orientation.signs 32 7 0x7083805350435382805285325432827153403240214082308130532054104310321054ba53875086b4a5806573647164806365825482518261427042604282714031842153216340324021404310 box16963_0_gram6_run0_eq (box16963_0_gram6_run32_eq)

def box16963_0_gram6 : Tree 12 := .close 39 0x7083805350435382805285325432827153403240214082308130532054104310321054ba53875086b4a5806573647164806365825482518261427042604282714031842153216340324021404310
private theorem box16963_0_gram6_checked : box16963_0_gram6.checkToFrom row16963Orientation.signs (fun _ => false) box16963_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box16963_0_gram6_run (by decide +kernel)

def box16963_0_gram4 : Tree 12 := .split 33 0x54bab4a5654254bab4a554ba5487b4a5842140219460214054ba5487a096716460726142704282718421402121407064914360428271402121404310617240212140 0 4 (88940908688259) box16963_0_gram5 box16963_0_gram6
private theorem box16963_0_gram4_checked : box16963_0_gram4.checkToFrom row16963Orientation.signs (fun _ => false) box16963_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box16963_0_gram4_run box16963_0_gram4_left_eq box16963_0_gram4_right_eq box16963_0_gram5_checked box16963_0_gram6_checked

def box16963_0_gram0 : Tree 12 := .split 8 0x40212140a2b5b2a55187a2b55142a042 0 4 (67058117730288) box16963_0_gram1 box16963_0_gram4
private theorem box16963_0_gram0_checked : box16963_0_gram0.checkToFrom row16963Orientation.signs (fun _ => false) box16963_0_start = true :=
  Tree.checkToFrom_split_eq box16963_0_gram0_run box16963_0_gram0_left_eq box16963_0_gram0_right_eq box16963_0_gram1_checked box16963_0_gram4_checked

def box16963_0 : CoherenceTree 12 := .box box16963_0_gram0

theorem box16963_0_checked : box16963_0.withAngles row16963Pattern row16963Orientation.signs row16963Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row16963Pattern) (s := row16963Orientation.signs) (cuts := row16963Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box16963_0_gram0)
    box16963_0_start_eq box16963_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
