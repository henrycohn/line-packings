module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box07.Bounds

/-! # Gram checks for row 30300 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30300_7_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram88_right.bind (run row30300Orientation.signs 9 0x5486658485645486a376b46565848564a654))).map Grid.toRows)
private def box30300_7_gram116_run0 : Option (Grid 12) := box30300_7_gram116_run0Rows.map Grid.ofRows
private theorem box30300_7_gram116_run0_eq : (box30300_7_gram88_right.bind (run row30300Orientation.signs 9 0x5486658485645486a376b46565848564a654)) = box30300_7_gram116_run0 := by decide +kernel

private theorem box30300_7_gram116_run : box30300_7_gram88_right.bind (run row30300Orientation.signs 9 0x5486658485645486a376b46565848564a654) = box30300_7_gram116_run0 :=
  box30300_7_gram116_run0_eq

private def box30300_7_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram116_run0 0 0 5 6 (98424795310650) false).map Grid.toRows)
private def box30300_7_gram116_left : Option (Grid 12) := box30300_7_gram116_leftRows.map Grid.ofRows
private theorem box30300_7_gram116_left_eq : splitChild? row30300Orientation.signs box30300_7_gram116_run0 0 0 5 6 (98424795310650) false = box30300_7_gram116_left := by decide +kernel

private def box30300_7_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram116_run0 0 0 5 6 (98424795310650) true).map Grid.toRows)
private def box30300_7_gram116_right : Option (Grid 12) := box30300_7_gram116_rightRows.map Grid.ofRows
private theorem box30300_7_gram116_right_eq : splitChild? row30300Orientation.signs box30300_7_gram116_run0 0 0 5 6 (98424795310650) true = box30300_7_gram116_right := by decide +kernel

private def box30300_7_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram116_left.bind (run row30300Orientation.signs 32 0x7195746575a471a476a197617195746575a471a476a197617195746575a471a476a1976153987195746575a471a4746575a4a6b176a19361314075baba614051312093b863a897b5a1b57465216575a461845342a6b1ba61b361312042b68196a1b5b2a5819571957465b265216575a4b594b19461842184856496549154ba61819654868195b28574658265b165b594b194856496549154))).map Grid.toRows)
private def box30300_7_gram117_run0 : Option (Grid 12) := box30300_7_gram117_run0Rows.map Grid.ofRows
private theorem box30300_7_gram117_run0_eq : (box30300_7_gram116_left.bind (run row30300Orientation.signs 32 0x7195746575a471a476a197617195746575a471a476a197617195746575a471a476a1976153987195746575a471a4746575a4a6b176a19361314075baba614051312093b863a897b5a1b57465216575a461845342a6b1ba61b361312042b68196a1b5b2a5819571957465b265216575a4b594b19461842184856496549154ba61819654868195b28574658265b165b594b194856496549154)) = box30300_7_gram117_run0 := by decide +kernel

private def box30300_7_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram117_run0.bind (run row30300Orientation.signs 32 0x7195746575a471a476a197617195746575a471a476a197617195746575a471a476a1976153987195746575a471a4746575a4a6b176a19361314075baba614051312093b863a897b5a1b57465216575a461845342a6b1ba61))).map Grid.toRows)
private def box30300_7_gram117_run32 : Option (Grid 12) := box30300_7_gram117_run32Rows.map Grid.ofRows
private theorem box30300_7_gram117_run32_eq : (box30300_7_gram117_run0.bind (run row30300Orientation.signs 32 0x7195746575a471a476a197617195746575a471a476a197617195746575a471a476a1976153987195746575a471a4746575a4a6b176a19361314075baba614051312093b863a897b5a1b57465216575a461845342a6b1ba61)) = box30300_7_gram117_run32 := by decide +kernel

private def box30300_7_gram117_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram117_run32.bind (run row30300Orientation.signs 12 0x7195746575a471a476a197617195746575a471a476a19761))).map Grid.toRows)
private def box30300_7_gram117_run64 : Option (Grid 12) := box30300_7_gram117_run64Rows.map Grid.ofRows
private theorem box30300_7_gram117_run64_eq : (box30300_7_gram117_run32.bind (run row30300Orientation.signs 12 0x7195746575a471a476a197617195746575a471a476a19761)) = box30300_7_gram117_run64 := by decide +kernel

private theorem box30300_7_gram117_run : box30300_7_gram116_left.bind (run row30300Orientation.signs 76 0x7195746575a471a476a197617195746575a471a476a197617195746575a471a476a1976153987195746575a471a4746575a4a6b176a19361314075baba614051312093b863a897b5a1b57465216575a461845342a6b1ba61b361312042b68196a1b5b2a5819571957465b265216575a4b594b19461842184856496549154ba61819654868195b28574658265b165b594b194856496549154) = box30300_7_gram117_run64 :=
  run_from_eq row30300Orientation.signs 32 44 0x7195746575a471a476a197617195746575a471a476a197617195746575a471a476a1976153987195746575a471a4746575a4a6b176a19361314075baba614051312093b863a897b5a1b57465216575a461845342a6b1ba61b361312042b68196a1b5b2a5819571957465b265216575a4b594b19461842184856496549154ba61819654868195b28574658265b165b594b194856496549154 box30300_7_gram117_run0_eq (run_from_eq row30300Orientation.signs 32 12 0x7195746575a471a476a197617195746575a471a476a197617195746575a471a476a1976153987195746575a471a4746575a4a6b176a19361314075baba614051312093b863a897b5a1b57465216575a461845342a6b1ba61 box30300_7_gram117_run32_eq (box30300_7_gram117_run64_eq))

private def box30300_7_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram117_run64 0 0 5 6 (88232743522525) false).map Grid.toRows)
private def box30300_7_gram117_left : Option (Grid 12) := box30300_7_gram117_leftRows.map Grid.ofRows
private theorem box30300_7_gram117_left_eq : splitChild? row30300Orientation.signs box30300_7_gram117_run64 0 0 5 6 (88232743522525) false = box30300_7_gram117_left := by decide +kernel

private def box30300_7_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram117_run64 0 0 5 6 (88232743522525) true).map Grid.toRows)
private def box30300_7_gram117_right : Option (Grid 12) := box30300_7_gram117_rightRows.map Grid.ofRows
private theorem box30300_7_gram117_right_eq : splitChild? row30300Orientation.signs box30300_7_gram117_run64 0 0 5 6 (88232743522525) true = box30300_7_gram117_right := by decide +kernel

private def box30300_7_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram117_left.bind (run row30300Orientation.signs 32 0x9361312063a83298319893b7b37676a5b3859285a36582658165216575a421946184986485648154536253429732a6b1936142513120321075ba63a8b59893b731965486b376a1b576a581959685b3859285b86574658265216575a472a4b594b194219461849864856496549154815453429732a6b1ba61a361936153613120321075ba74b9b59893b772b642b65486b376a1b576a572a581959685b3859285b8657465b2658265b165216575a4856497615361))).map Grid.toRows)
private def box30300_7_gram118_run0 : Option (Grid 12) := box30300_7_gram118_run0Rows.map Grid.ofRows
private theorem box30300_7_gram118_run0_eq : (box30300_7_gram117_left.bind (run row30300Orientation.signs 32 0x9361312063a83298319893b7b37676a5b3859285a36582658165216575a421946184986485648154536253429732a6b1936142513120321075ba63a8b59893b731965486b376a1b576a581959685b3859285b86574658265216575a472a4b594b194219461849864856496549154815453429732a6b1ba61a361936153613120321075ba74b9b59893b772b642b65486b376a1b576a572a581959685b3859285b8657465b2658265b165216575a4856497615361)) = box30300_7_gram118_run0 := by decide +kernel

private def box30300_7_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram118_run0.bind (run row30300Orientation.signs 32 0x9361312063a83298319893b7b37676a5b3859285a36582658165216575a421946184986485648154536253429732a6b1936142513120321075ba63a8b59893b731965486b376a1b576a581959685b3859285b86574658265216575a472a4b594b194219461849864856496549154815453429732))).map Grid.toRows)
private def box30300_7_gram118_run32 : Option (Grid 12) := box30300_7_gram118_run32Rows.map Grid.ofRows
private theorem box30300_7_gram118_run32_eq : (box30300_7_gram118_run0.bind (run row30300Orientation.signs 32 0x9361312063a83298319893b7b37676a5b3859285a36582658165216575a421946184986485648154536253429732a6b1936142513120321075ba63a8b59893b731965486b376a1b576a581959685b3859285b86574658265216575a472a4b594b194219461849864856496549154815453429732)) = box30300_7_gram118_run32 := by decide +kernel

private def box30300_7_gram118_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram118_run32.bind (run row30300Orientation.signs 26 0x9361312063a83298319893b7b37676a5b3859285a36582658165216575a421946184986485648154536253429732a6b193614251))).map Grid.toRows)
private def box30300_7_gram118_run64 : Option (Grid 12) := box30300_7_gram118_run64Rows.map Grid.ofRows
private theorem box30300_7_gram118_run64_eq : (box30300_7_gram118_run32.bind (run row30300Orientation.signs 26 0x9361312063a83298319893b7b37676a5b3859285a36582658165216575a421946184986485648154536253429732a6b193614251)) = box30300_7_gram118_run64 := by decide +kernel

private theorem box30300_7_gram118_run : box30300_7_gram117_left.bind (run row30300Orientation.signs 90 0x9361312063a83298319893b7b37676a5b3859285a36582658165216575a421946184986485648154536253429732a6b1936142513120321075ba63a8b59893b731965486b376a1b576a581959685b3859285b86574658265216575a472a4b594b194219461849864856496549154815453429732a6b1ba61a361936153613120321075ba74b9b59893b772b642b65486b376a1b576a572a581959685b3859285b8657465b2658265b165216575a4856497615361) = box30300_7_gram118_run64 :=
  run_from_eq row30300Orientation.signs 32 58 0x9361312063a83298319893b7b37676a5b3859285a36582658165216575a421946184986485648154536253429732a6b1936142513120321075ba63a8b59893b731965486b376a1b576a581959685b3859285b86574658265216575a472a4b594b194219461849864856496549154815453429732a6b1ba61a361936153613120321075ba74b9b59893b772b642b65486b376a1b576a572a581959685b3859285b8657465b2658265b165216575a4856497615361 box30300_7_gram118_run0_eq (run_from_eq row30300Orientation.signs 32 26 0x9361312063a83298319893b7b37676a5b3859285a36582658165216575a421946184986485648154536253429732a6b1936142513120321075ba63a8b59893b731965486b376a1b576a581959685b3859285b86574658265216575a472a4b594b194219461849864856496549154815453429732 box30300_7_gram118_run32_eq (box30300_7_gram118_run64_eq))

def box30300_7_gram118 : Tree 12 := .close 90 0x9361312063a83298319893b7b37676a5b3859285a36582658165216575a421946184986485648154536253429732a6b1936142513120321075ba63a8b59893b731965486b376a1b576a581959685b3859285b86574658265216575a472a4b594b194219461849864856496549154815453429732a6b1ba61a361936153613120321075ba74b9b59893b772b642b65486b376a1b576a572a581959685b3859285b8657465b2658265b165216575a4856497615361
private theorem box30300_7_gram118_checked : box30300_7_gram118.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram117_left = true :=
  Tree.checkToFrom_close_eq box30300_7_gram118_run (by decide +kernel)

private def box30300_7_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram117_right.bind (run row30300Orientation.signs 1 0x8654))).map Grid.toRows)
private def box30300_7_gram119_run0 : Option (Grid 12) := box30300_7_gram119_run0Rows.map Grid.ofRows
private theorem box30300_7_gram119_run0_eq : (box30300_7_gram117_right.bind (run row30300Orientation.signs 1 0x8654)) = box30300_7_gram119_run0 := by decide +kernel

private theorem box30300_7_gram119_run : box30300_7_gram117_right.bind (run row30300Orientation.signs 1 0x8654) = box30300_7_gram119_run0 :=
  box30300_7_gram119_run0_eq

def box30300_7_gram119 : Tree 12 := .close 1 0x8654
private theorem box30300_7_gram119_checked : box30300_7_gram119.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram117_right = true :=
  Tree.checkToFrom_close_eq box30300_7_gram119_run (by decide +kernel)

def box30300_7_gram117 : Tree 12 := .split 76 0x7195746575a471a476a197617195746575a471a476a197617195746575a471a476a1976153987195746575a471a4746575a4a6b176a19361314075baba614051312093b863a897b5a1b57465216575a461845342a6b1ba61b361312042b68196a1b5b2a5819571957465b265216575a4b594b19461842184856496549154ba61819654868195b28574658265b165b594b194856496549154 5 6 (88232743522525) box30300_7_gram118 box30300_7_gram119
private theorem box30300_7_gram117_checked : box30300_7_gram117.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram116_left = true :=
  Tree.checkToFrom_split_eq box30300_7_gram117_run box30300_7_gram117_left_eq box30300_7_gram117_right_eq box30300_7_gram118_checked box30300_7_gram119_checked

private def box30300_7_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram116_right.bind (run row30300Orientation.signs 1 0x6054))).map Grid.toRows)
private def box30300_7_gram120_run0 : Option (Grid 12) := box30300_7_gram120_run0Rows.map Grid.ofRows
private theorem box30300_7_gram120_run0_eq : (box30300_7_gram116_right.bind (run row30300Orientation.signs 1 0x6054)) = box30300_7_gram120_run0 := by decide +kernel

private theorem box30300_7_gram120_run : box30300_7_gram116_right.bind (run row30300Orientation.signs 1 0x6054) = box30300_7_gram120_run0 :=
  box30300_7_gram120_run0_eq

def box30300_7_gram120 : Tree 12 := .close 1 0x6054
private theorem box30300_7_gram120_checked : box30300_7_gram120.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram116_right = true :=
  Tree.checkToFrom_close_eq box30300_7_gram120_run (by decide +kernel)

def box30300_7_gram116 : Tree 12 := .split 9 0x5486658485645486a376b46565848564a654 5 6 (98424795310650) box30300_7_gram117 box30300_7_gram120
theorem box30300_7_gram116_checked : box30300_7_gram116.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram88_right = true :=
  Tree.checkToFrom_split_eq box30300_7_gram116_run box30300_7_gram116_left_eq box30300_7_gram116_right_eq box30300_7_gram117_checked box30300_7_gram120_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
