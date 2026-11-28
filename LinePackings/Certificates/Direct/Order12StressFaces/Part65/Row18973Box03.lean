module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18973Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18973Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18973 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18973_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18973Pattern row18973Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box18973_3_start : Option (Grid 12) := box18973_3_startRows.map Grid.ofRows
private theorem box18973_3_start_eq : (some (angleStart row18973Pattern row18973Cuts (207851678114774, 208221114021707))) = box18973_3_start := by decide +kernel

private def box18973_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18973_3_start.bind (run row18973Orientation.signs 32 0x75a995a3936121303210619464716194215361526532647191b4619476912130321064b9215361526532b691b9712130321091b461942153615265322130321064b92153a132b691b9712130321091b46194215361526532b9712130321091b42153b9712130321091b42153b9712130321091b795a7648775b491b476a375639853215365a2326021303210))).map Grid.toRows)
private def box18973_3_gram0_run0 : Option (Grid 12) := box18973_3_gram0_run0Rows.map Grid.ofRows
private theorem box18973_3_gram0_run0_eq : (box18973_3_start.bind (run row18973Orientation.signs 32 0x75a995a3936121303210619464716194215361526532647191b4619476912130321064b9215361526532b691b9712130321091b461942153615265322130321064b92153a132b691b9712130321091b46194215361526532b9712130321091b42153b9712130321091b42153b9712130321091b795a7648775b491b476a375639853215365a2326021303210)) = box18973_3_gram0_run0 := by decide +kernel

private def box18973_3_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18973_3_gram0_run0.bind (run row18973Orientation.signs 32 0x75a995a3936121303210619464716194215361526532647191b4619476912130321064b9215361526532b691b9712130321091b461942153615265322130321064b92153a132b691b9712130))).map Grid.toRows)
private def box18973_3_gram0_run32 : Option (Grid 12) := box18973_3_gram0_run32Rows.map Grid.ofRows
private theorem box18973_3_gram0_run32_eq : (box18973_3_gram0_run0.bind (run row18973Orientation.signs 32 0x75a995a3936121303210619464716194215361526532647191b4619476912130321064b9215361526532b691b9712130321091b461942153615265322130321064b92153a132b691b9712130)) = box18973_3_gram0_run32 := by decide +kernel

private def box18973_3_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18973_3_gram0_run32.bind (run row18973Orientation.signs 6 0x75a995a39361213032106194))).map Grid.toRows)
private def box18973_3_gram0_run64 : Option (Grid 12) := box18973_3_gram0_run64Rows.map Grid.ofRows
private theorem box18973_3_gram0_run64_eq : (box18973_3_gram0_run32.bind (run row18973Orientation.signs 6 0x75a995a39361213032106194)) = box18973_3_gram0_run64 := by decide +kernel

private theorem box18973_3_gram0_run : box18973_3_start.bind (run row18973Orientation.signs 70 0x75a995a3936121303210619464716194215361526532647191b4619476912130321064b9215361526532b691b9712130321091b461942153615265322130321064b92153a132b691b9712130321091b46194215361526532b9712130321091b42153b9712130321091b42153b9712130321091b795a7648775b491b476a375639853215365a2326021303210) = box18973_3_gram0_run64 :=
  run_from_eq row18973Orientation.signs 32 38 0x75a995a3936121303210619464716194215361526532647191b4619476912130321064b9215361526532b691b9712130321091b461942153615265322130321064b92153a132b691b9712130321091b46194215361526532b9712130321091b42153b9712130321091b42153b9712130321091b795a7648775b491b476a375639853215365a2326021303210 box18973_3_gram0_run0_eq (run_from_eq row18973Orientation.signs 32 6 0x75a995a3936121303210619464716194215361526532647191b4619476912130321064b9215361526532b691b9712130321091b461942153615265322130321064b92153a132b691b9712130 box18973_3_gram0_run32_eq (box18973_3_gram0_run64_eq))

private def box18973_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18973Orientation.signs box18973_3_gram0_run64 0 0 7 8 (124950425223673) false).map Grid.toRows)
private def box18973_3_gram0_left : Option (Grid 12) := box18973_3_gram0_leftRows.map Grid.ofRows
private theorem box18973_3_gram0_left_eq : splitChild? row18973Orientation.signs box18973_3_gram0_run64 0 0 7 8 (124950425223673) false = box18973_3_gram0_left := by decide +kernel

private def box18973_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18973Orientation.signs box18973_3_gram0_run64 0 0 7 8 (124950425223673) true).map Grid.toRows)
private def box18973_3_gram0_right : Option (Grid 12) := box18973_3_gram0_rightRows.map Grid.ofRows
private theorem box18973_3_gram0_right_eq : splitChild? row18973Orientation.signs box18973_3_gram0_run64 0 0 7 8 (124950425223673) true = box18973_3_gram0_right := by decide +kernel

private def box18973_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18973_3_gram0_left.bind (run row18973Orientation.signs 17 0x6532321095a38573215360322130321075b9a1b993b781b7ba97b387ba7575832153))).map Grid.toRows)
private def box18973_3_gram1_run0 : Option (Grid 12) := box18973_3_gram1_run0Rows.map Grid.ofRows
private theorem box18973_3_gram1_run0_eq : (box18973_3_gram0_left.bind (run row18973Orientation.signs 17 0x6532321095a38573215360322130321075b9a1b993b781b7ba97b387ba7575832153)) = box18973_3_gram1_run0 := by decide +kernel

private theorem box18973_3_gram1_run : box18973_3_gram0_left.bind (run row18973Orientation.signs 17 0x6532321095a38573215360322130321075b9a1b993b781b7ba97b387ba7575832153) = box18973_3_gram1_run0 :=
  box18973_3_gram1_run0_eq

private def box18973_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18973Orientation.signs box18973_3_gram1_run0 0 0 8 9 (96423523435492) false).map Grid.toRows)
private def box18973_3_gram1_left : Option (Grid 12) := box18973_3_gram1_leftRows.map Grid.ofRows
private theorem box18973_3_gram1_left_eq : splitChild? row18973Orientation.signs box18973_3_gram1_run0 0 0 8 9 (96423523435492) false = box18973_3_gram1_left := by decide +kernel

private def box18973_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18973Orientation.signs box18973_3_gram1_run0 0 0 8 9 (96423523435492) true).map Grid.toRows)
private def box18973_3_gram1_right : Option (Grid 12) := box18973_3_gram1_rightRows.map Grid.ofRows
private theorem box18973_3_gram1_right_eq : splitChild? row18973Orientation.signs box18973_3_gram1_run0 0 0 8 9 (96423523435492) true = box18973_3_gram1_right := by decide +kernel

private def box18973_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18973_3_gram1_left.bind (run row18973Orientation.signs 32 0x54212130321054b995b775a654962196427692b572b576a5b2a56495b265916575b46594a2637253a63265322130321095b754b775a6549676a576957263216363a2a6326532321075b995b775a6216363a2a632653276b1b69121303210b1a5a165a16321636532613221303210216361a2423121303210a163216343b1612042966184608464988194))).map Grid.toRows)
private def box18973_3_gram2_run0 : Option (Grid 12) := box18973_3_gram2_run0Rows.map Grid.ofRows
private theorem box18973_3_gram2_run0_eq : (box18973_3_gram1_left.bind (run row18973Orientation.signs 32 0x54212130321054b995b775a654962196427692b572b576a5b2a56495b265916575b46594a2637253a63265322130321095b754b775a6549676a576957263216363a2a6326532321075b995b775a6216363a2a632653276b1b69121303210b1a5a165a16321636532613221303210216361a2423121303210a163216343b1612042966184608464988194)) = box18973_3_gram2_run0 := by decide +kernel

private def box18973_3_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18973_3_gram2_run0.bind (run row18973Orientation.signs 32 0x54212130321054b995b775a654962196427692b572b576a5b2a56495b265916575b46594a2637253a63265322130321095b754b775a6549676a576957263216363a2a6326532321075b9))).map Grid.toRows)
private def box18973_3_gram2_run32 : Option (Grid 12) := box18973_3_gram2_run32Rows.map Grid.ofRows
private theorem box18973_3_gram2_run32_eq : (box18973_3_gram2_run0.bind (run row18973Orientation.signs 32 0x54212130321054b995b775a654962196427692b572b576a5b2a56495b265916575b46594a2637253a63265322130321095b754b775a6549676a576957263216363a2a6326532321075b9)) = box18973_3_gram2_run32 := by decide +kernel

private def box18973_3_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18973_3_gram2_run32.bind (run row18973Orientation.signs 5 0x54212130321054b995b7))).map Grid.toRows)
private def box18973_3_gram2_run64 : Option (Grid 12) := box18973_3_gram2_run64Rows.map Grid.ofRows
private theorem box18973_3_gram2_run64_eq : (box18973_3_gram2_run32.bind (run row18973Orientation.signs 5 0x54212130321054b995b7)) = box18973_3_gram2_run64 := by decide +kernel

private theorem box18973_3_gram2_run : box18973_3_gram1_left.bind (run row18973Orientation.signs 69 0x54212130321054b995b775a654962196427692b572b576a5b2a56495b265916575b46594a2637253a63265322130321095b754b775a6549676a576957263216363a2a6326532321075b995b775a6216363a2a632653276b1b69121303210b1a5a165a16321636532613221303210216361a2423121303210a163216343b1612042966184608464988194) = box18973_3_gram2_run64 :=
  run_from_eq row18973Orientation.signs 32 37 0x54212130321054b995b775a654962196427692b572b576a5b2a56495b265916575b46594a2637253a63265322130321095b754b775a6549676a576957263216363a2a6326532321075b995b775a6216363a2a632653276b1b69121303210b1a5a165a16321636532613221303210216361a2423121303210a163216343b1612042966184608464988194 box18973_3_gram2_run0_eq (run_from_eq row18973Orientation.signs 32 5 0x54212130321054b995b775a654962196427692b572b576a5b2a56495b265916575b46594a2637253a63265322130321095b754b775a6549676a576957263216363a2a6326532321075b9 box18973_3_gram2_run32_eq (box18973_3_gram2_run64_eq))

def box18973_3_gram2 : Tree 12 := .close 69 0x54212130321054b995b775a654962196427692b572b576a5b2a56495b265916575b46594a2637253a63265322130321095b754b775a6549676a576957263216363a2a6326532321075b995b775a6216363a2a632653276b1b69121303210b1a5a165a16321636532613221303210216361a2423121303210a163216343b1612042966184608464988194
private theorem box18973_3_gram2_checked : box18973_3_gram2.checkToFrom row18973Orientation.signs (fun _ => false) box18973_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box18973_3_gram2_run (by decide +kernel)

private def box18973_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18973_3_gram1_right.bind (run row18973Orientation.signs 4 0x97a575b975a99586))).map Grid.toRows)
private def box18973_3_gram3_run0 : Option (Grid 12) := box18973_3_gram3_run0Rows.map Grid.ofRows
private theorem box18973_3_gram3_run0_eq : (box18973_3_gram1_right.bind (run row18973Orientation.signs 4 0x97a575b975a99586)) = box18973_3_gram3_run0 := by decide +kernel

private theorem box18973_3_gram3_run : box18973_3_gram1_right.bind (run row18973Orientation.signs 4 0x97a575b975a99586) = box18973_3_gram3_run0 :=
  box18973_3_gram3_run0_eq

def box18973_3_gram3 : Tree 12 := .close 4 0x97a575b975a99586
private theorem box18973_3_gram3_checked : box18973_3_gram3.checkToFrom row18973Orientation.signs (fun _ => false) box18973_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box18973_3_gram3_run (by decide +kernel)

def box18973_3_gram1 : Tree 12 := .split 17 0x6532321095a38573215360322130321075b9a1b993b781b7ba97b387ba7575832153 8 9 (96423523435492) box18973_3_gram2 box18973_3_gram3
private theorem box18973_3_gram1_checked : box18973_3_gram1.checkToFrom row18973Orientation.signs (fun _ => false) box18973_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box18973_3_gram1_run box18973_3_gram1_left_eq box18973_3_gram1_right_eq box18973_3_gram2_checked box18973_3_gram3_checked

private def box18973_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18973_3_gram0_right.bind (run row18973Orientation.signs 14 0x6120ba97ba756194608460328591648775a676849874817465323210))).map Grid.toRows)
private def box18973_3_gram4_run0 : Option (Grid 12) := box18973_3_gram4_run0Rows.map Grid.ofRows
private theorem box18973_3_gram4_run0_eq : (box18973_3_gram0_right.bind (run row18973Orientation.signs 14 0x6120ba97ba756194608460328591648775a676849874817465323210)) = box18973_3_gram4_run0 := by decide +kernel

private theorem box18973_3_gram4_run : box18973_3_gram0_right.bind (run row18973Orientation.signs 14 0x6120ba97ba756194608460328591648775a676849874817465323210) = box18973_3_gram4_run0 :=
  box18973_3_gram4_run0_eq

private def box18973_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18973Orientation.signs box18973_3_gram4_run0 0 0 8 9 (66315622618420) false).map Grid.toRows)
private def box18973_3_gram4_left : Option (Grid 12) := box18973_3_gram4_leftRows.map Grid.ofRows
private theorem box18973_3_gram4_left_eq : splitChild? row18973Orientation.signs box18973_3_gram4_run0 0 0 8 9 (66315622618420) false = box18973_3_gram4_left := by decide +kernel

private def box18973_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18973Orientation.signs box18973_3_gram4_run0 0 0 8 9 (66315622618420) true).map Grid.toRows)
private def box18973_3_gram4_right : Option (Grid 12) := box18973_3_gram4_rightRows.map Grid.ofRows
private theorem box18973_3_gram4_right_eq : splitChild? row18973Orientation.signs box18973_3_gram4_run0 0 0 8 9 (66315622618420) true = box18973_3_gram4_right := by decide +kernel

private def box18973_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18973_3_gram4_left.bind (run row18973Orientation.signs 2 0x98646498))).map Grid.toRows)
private def box18973_3_gram5_run0 : Option (Grid 12) := box18973_3_gram5_run0Rows.map Grid.ofRows
private theorem box18973_3_gram5_run0_eq : (box18973_3_gram4_left.bind (run row18973Orientation.signs 2 0x98646498)) = box18973_3_gram5_run0 := by decide +kernel

private theorem box18973_3_gram5_run : box18973_3_gram4_left.bind (run row18973Orientation.signs 2 0x98646498) = box18973_3_gram5_run0 :=
  box18973_3_gram5_run0_eq

def box18973_3_gram5 : Tree 12 := .close 2 0x98646498
private theorem box18973_3_gram5_checked : box18973_3_gram5.checkToFrom row18973Orientation.signs (fun _ => false) box18973_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box18973_3_gram5_run (by decide +kernel)

private def box18973_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18973_3_gram4_right.bind (run row18973Orientation.signs 32 0x75b975a995a775a685962196958692b565326132b2912130321075b995a775a685969586928682a3216365322130321085b975b9a8b795a775a69586216365322130321087b985b975b976b895a775a6958621636532b691b9712130321085b975b976b898b795a775a6b1a5a1656194216365326132b6912130321075b976b8a1b795a775a6b1a5a165216365326132b6912130321075b976b8a1b795a775a6b1a5a16591b46194216365326132b691b9712130321075b976b8a1b795a7ba9775a6b1a5a16591b46194216365326132b6917691b9712130321075b9a1b7ba97b1a5a16591b46194216361a2b971a16591b4a183b471a8b7a1b7718387b98194))).map Grid.toRows)
private def box18973_3_gram6_run0 : Option (Grid 12) := box18973_3_gram6_run0Rows.map Grid.ofRows
private theorem box18973_3_gram6_run0_eq : (box18973_3_gram4_right.bind (run row18973Orientation.signs 32 0x75b975a995a775a685962196958692b565326132b2912130321075b995a775a685969586928682a3216365322130321085b975b9a8b795a775a69586216365322130321087b985b975b976b895a775a6958621636532b691b9712130321085b975b976b898b795a775a6b1a5a1656194216365326132b6912130321075b976b8a1b795a775a6b1a5a165216365326132b6912130321075b976b8a1b795a775a6b1a5a16591b46194216365326132b691b9712130321075b976b8a1b795a7ba9775a6b1a5a16591b46194216365326132b6917691b9712130321075b9a1b7ba97b1a5a16591b46194216361a2b971a16591b4a183b471a8b7a1b7718387b98194)) = box18973_3_gram6_run0 := by decide +kernel

private def box18973_3_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18973_3_gram6_run0.bind (run row18973Orientation.signs 32 0x75b975a995a775a685962196958692b565326132b2912130321075b995a775a685969586928682a3216365322130321085b975b9a8b795a775a69586216365322130321087b985b975b976b895a775a6958621636532b691b9712130321085b975b976b898b795a775a6b1a5a1656194216365326132b6912130321075b976b8a1b795a775a6b1a5a165216365326132b6912130321075b976b8a1b795a775a6b1a5a16591b46194216365326132b691b9712130321075b976b8a1b795a7ba97))).map Grid.toRows)
private def box18973_3_gram6_run32 : Option (Grid 12) := box18973_3_gram6_run32Rows.map Grid.ofRows
private theorem box18973_3_gram6_run32_eq : (box18973_3_gram6_run0.bind (run row18973Orientation.signs 32 0x75b975a995a775a685962196958692b565326132b2912130321075b995a775a685969586928682a3216365322130321085b975b9a8b795a775a69586216365322130321087b985b975b976b895a775a6958621636532b691b9712130321085b975b976b898b795a775a6b1a5a1656194216365326132b6912130321075b976b8a1b795a775a6b1a5a165216365326132b6912130321075b976b8a1b795a775a6b1a5a16591b46194216365326132b691b9712130321075b976b8a1b795a7ba97)) = box18973_3_gram6_run32 := by decide +kernel

private def box18973_3_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18973_3_gram6_run32.bind (run row18973Orientation.signs 32 0x75b975a995a775a685962196958692b565326132b2912130321075b995a775a685969586928682a3216365322130321085b975b9a8b795a775a69586216365322130321087b985b975b976b895a775a6958621636532b691b9712130321085b975b976b898b795a775a6b1a5a1656194216365326132b6912130321075b976b8))).map Grid.toRows)
private def box18973_3_gram6_run64 : Option (Grid 12) := box18973_3_gram6_run64Rows.map Grid.ofRows
private theorem box18973_3_gram6_run64_eq : (box18973_3_gram6_run32.bind (run row18973Orientation.signs 32 0x75b975a995a775a685962196958692b565326132b2912130321075b995a775a685969586928682a3216365322130321085b975b9a8b795a775a69586216365322130321087b985b975b976b895a775a6958621636532b691b9712130321085b975b976b898b795a775a6b1a5a1656194216365326132b6912130321075b976b8)) = box18973_3_gram6_run64 := by decide +kernel

private def box18973_3_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18973_3_gram6_run64.bind (run row18973Orientation.signs 32 0x75b975a995a775a685962196958692b565326132b2912130321075b995a775a685969586928682a3216365322130321085b975b9a8b795a775a6958621636532))).map Grid.toRows)
private def box18973_3_gram6_run96 : Option (Grid 12) := box18973_3_gram6_run96Rows.map Grid.ofRows
private theorem box18973_3_gram6_run96_eq : (box18973_3_gram6_run64.bind (run row18973Orientation.signs 32 0x75b975a995a775a685962196958692b565326132b2912130321075b995a775a685969586928682a3216365322130321085b975b9a8b795a775a6958621636532)) = box18973_3_gram6_run96 := by decide +kernel

private theorem box18973_3_gram6_run : box18973_3_gram4_right.bind (run row18973Orientation.signs 128 0x75b975a995a775a685962196958692b565326132b2912130321075b995a775a685969586928682a3216365322130321085b975b9a8b795a775a69586216365322130321087b985b975b976b895a775a6958621636532b691b9712130321085b975b976b898b795a775a6b1a5a1656194216365326132b6912130321075b976b8a1b795a775a6b1a5a165216365326132b6912130321075b976b8a1b795a775a6b1a5a16591b46194216365326132b691b9712130321075b976b8a1b795a7ba9775a6b1a5a16591b46194216365326132b6917691b9712130321075b9a1b7ba97b1a5a16591b46194216361a2b971a16591b4a183b471a8b7a1b7718387b98194) = box18973_3_gram6_run96 :=
  run_from_eq row18973Orientation.signs 32 96 0x75b975a995a775a685962196958692b565326132b2912130321075b995a775a685969586928682a3216365322130321085b975b9a8b795a775a69586216365322130321087b985b975b976b895a775a6958621636532b691b9712130321085b975b976b898b795a775a6b1a5a1656194216365326132b6912130321075b976b8a1b795a775a6b1a5a165216365326132b6912130321075b976b8a1b795a775a6b1a5a16591b46194216365326132b691b9712130321075b976b8a1b795a7ba9775a6b1a5a16591b46194216365326132b6917691b9712130321075b9a1b7ba97b1a5a16591b46194216361a2b971a16591b4a183b471a8b7a1b7718387b98194 box18973_3_gram6_run0_eq (run_from_eq row18973Orientation.signs 32 64 0x75b975a995a775a685962196958692b565326132b2912130321075b995a775a685969586928682a3216365322130321085b975b9a8b795a775a69586216365322130321087b985b975b976b895a775a6958621636532b691b9712130321085b975b976b898b795a775a6b1a5a1656194216365326132b6912130321075b976b8a1b795a775a6b1a5a165216365326132b6912130321075b976b8a1b795a775a6b1a5a16591b46194216365326132b691b9712130321075b976b8a1b795a7ba97 box18973_3_gram6_run32_eq (run_from_eq row18973Orientation.signs 32 32 0x75b975a995a775a685962196958692b565326132b2912130321075b995a775a685969586928682a3216365322130321085b975b9a8b795a775a69586216365322130321087b985b975b976b895a775a6958621636532b691b9712130321085b975b976b898b795a775a6b1a5a1656194216365326132b6912130321075b976b8 box18973_3_gram6_run64_eq (box18973_3_gram6_run96_eq)))

private def box18973_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18973Orientation.signs box18973_3_gram6_run96 0 0 7 8 (148755079219156) false).map Grid.toRows)
private def box18973_3_gram6_left : Option (Grid 12) := box18973_3_gram6_leftRows.map Grid.ofRows
private theorem box18973_3_gram6_left_eq : splitChild? row18973Orientation.signs box18973_3_gram6_run96 0 0 7 8 (148755079219156) false = box18973_3_gram6_left := by decide +kernel

private def box18973_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18973Orientation.signs box18973_3_gram6_run96 0 0 7 8 (148755079219156) true).map Grid.toRows)
private def box18973_3_gram6_right : Option (Grid 12) := box18973_3_gram6_rightRows.map Grid.ofRows
private theorem box18973_3_gram6_right_eq : splitChild? row18973Orientation.signs box18973_3_gram6_run96 0 0 7 8 (148755079219156) true = box18973_3_gram6_right := by decide +kernel

private def box18973_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18973_3_gram6_left.bind (run row18973Orientation.signs 5 0x95a79586857365323210))).map Grid.toRows)
private def box18973_3_gram7_run0 : Option (Grid 12) := box18973_3_gram7_run0Rows.map Grid.ofRows
private theorem box18973_3_gram7_run0_eq : (box18973_3_gram6_left.bind (run row18973Orientation.signs 5 0x95a79586857365323210)) = box18973_3_gram7_run0 := by decide +kernel

private theorem box18973_3_gram7_run : box18973_3_gram6_left.bind (run row18973Orientation.signs 5 0x95a79586857365323210) = box18973_3_gram7_run0 :=
  box18973_3_gram7_run0_eq

def box18973_3_gram7 : Tree 12 := .close 5 0x95a79586857365323210
private theorem box18973_3_gram7_checked : box18973_3_gram7.checkToFrom row18973Orientation.signs (fun _ => false) box18973_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box18973_3_gram7_run (by decide +kernel)

private def box18973_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18973_3_gram6_right.bind (run row18973Orientation.signs 3 0x987575838573))).map Grid.toRows)
private def box18973_3_gram8_run0 : Option (Grid 12) := box18973_3_gram8_run0Rows.map Grid.ofRows
private theorem box18973_3_gram8_run0_eq : (box18973_3_gram6_right.bind (run row18973Orientation.signs 3 0x987575838573)) = box18973_3_gram8_run0 := by decide +kernel

private theorem box18973_3_gram8_run : box18973_3_gram6_right.bind (run row18973Orientation.signs 3 0x987575838573) = box18973_3_gram8_run0 :=
  box18973_3_gram8_run0_eq

def box18973_3_gram8 : Tree 12 := .close 3 0x987575838573
private theorem box18973_3_gram8_checked : box18973_3_gram8.checkToFrom row18973Orientation.signs (fun _ => false) box18973_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box18973_3_gram8_run (by decide +kernel)

def box18973_3_gram6 : Tree 12 := .split 128 0x75b975a995a775a685962196958692b565326132b2912130321075b995a775a685969586928682a3216365322130321085b975b9a8b795a775a69586216365322130321087b985b975b976b895a775a6958621636532b691b9712130321085b975b976b898b795a775a6b1a5a1656194216365326132b6912130321075b976b8a1b795a775a6b1a5a165216365326132b6912130321075b976b8a1b795a775a6b1a5a16591b46194216365326132b691b9712130321075b976b8a1b795a7ba9775a6b1a5a16591b46194216365326132b6917691b9712130321075b9a1b7ba97b1a5a16591b46194216361a2b971a16591b4a183b471a8b7a1b7718387b98194 7 8 (148755079219156) box18973_3_gram7 box18973_3_gram8
private theorem box18973_3_gram6_checked : box18973_3_gram6.checkToFrom row18973Orientation.signs (fun _ => false) box18973_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box18973_3_gram6_run box18973_3_gram6_left_eq box18973_3_gram6_right_eq box18973_3_gram7_checked box18973_3_gram8_checked

def box18973_3_gram4 : Tree 12 := .split 14 0x6120ba97ba756194608460328591648775a676849874817465323210 8 9 (66315622618420) box18973_3_gram5 box18973_3_gram6
private theorem box18973_3_gram4_checked : box18973_3_gram4.checkToFrom row18973Orientation.signs (fun _ => false) box18973_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box18973_3_gram4_run box18973_3_gram4_left_eq box18973_3_gram4_right_eq box18973_3_gram5_checked box18973_3_gram6_checked

def box18973_3_gram0 : Tree 12 := .split 70 0x75a995a3936121303210619464716194215361526532647191b4619476912130321064b9215361526532b691b9712130321091b461942153615265322130321064b92153a132b691b9712130321091b46194215361526532b9712130321091b42153b9712130321091b42153b9712130321091b795a7648775b491b476a375639853215365a2326021303210 7 8 (124950425223673) box18973_3_gram1 box18973_3_gram4
private theorem box18973_3_gram0_checked : box18973_3_gram0.checkToFrom row18973Orientation.signs (fun _ => false) box18973_3_start = true :=
  Tree.checkToFrom_split_eq box18973_3_gram0_run box18973_3_gram0_left_eq box18973_3_gram0_right_eq box18973_3_gram1_checked box18973_3_gram4_checked

def box18973_3 : CoherenceTree 12 := .box box18973_3_gram0

theorem box18973_3_checked : box18973_3.withAngles row18973Pattern row18973Orientation.signs row18973Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18973Pattern) (s := row18973Orientation.signs) (cuts := row18973Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box18973_3_gram0)
    box18973_3_start_eq box18973_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
