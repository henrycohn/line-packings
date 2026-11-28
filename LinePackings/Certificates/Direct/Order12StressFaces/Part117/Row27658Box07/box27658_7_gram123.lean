module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box07.Bounds

/-! # Gram checks for row 27658 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_7_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram45_right.bind (run row27658Orientation.signs 8 0x70545471715454717154547171545471))).map Grid.toRows)
private def box27658_7_gram123_run0 : Option (Grid 12) := box27658_7_gram123_run0Rows.map Grid.ofRows
private theorem box27658_7_gram123_run0_eq : (box27658_7_gram45_right.bind (run row27658Orientation.signs 8 0x70545471715454717154547171545471)) = box27658_7_gram123_run0 := by decide +kernel

private theorem box27658_7_gram123_run : box27658_7_gram45_right.bind (run row27658Orientation.signs 8 0x70545471715454717154547171545471) = box27658_7_gram123_run0 :=
  box27658_7_gram123_run0_eq

private def box27658_7_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram123_run0 0 0 0 7 (70351419798910) false).map Grid.toRows)
private def box27658_7_gram123_left : Option (Grid 12) := box27658_7_gram123_leftRows.map Grid.ofRows
private theorem box27658_7_gram123_left_eq : splitChild? row27658Orientation.signs box27658_7_gram123_run0 0 0 0 7 (70351419798910) false = box27658_7_gram123_left := by decide +kernel

private def box27658_7_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram123_run0 0 0 0 7 (70351419798910) true).map Grid.toRows)
private def box27658_7_gram123_right : Option (Grid 12) := box27658_7_gram123_rightRows.map Grid.ofRows
private theorem box27658_7_gram123_right_eq : splitChild? row27658Orientation.signs box27658_7_gram123_run0 0 0 0 7 (70351419798910) true = box27658_7_gram123_right := by decide +kernel

private def box27658_7_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram123_left.bind (run row27658Orientation.signs 3 0x312032707310))).map Grid.toRows)
private def box27658_7_gram124_run0 : Option (Grid 12) := box27658_7_gram124_run0Rows.map Grid.ofRows
private theorem box27658_7_gram124_run0_eq : (box27658_7_gram123_left.bind (run row27658Orientation.signs 3 0x312032707310)) = box27658_7_gram124_run0 := by decide +kernel

private theorem box27658_7_gram124_run : box27658_7_gram123_left.bind (run row27658Orientation.signs 3 0x312032707310) = box27658_7_gram124_run0 :=
  box27658_7_gram124_run0_eq

def box27658_7_gram124 : Tree 12 := .close 3 0x312032707310
private theorem box27658_7_gram124_checked : box27658_7_gram124.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram123_left = true :=
  Tree.checkToFrom_close_eq box27658_7_gram124_run (by decide +kernel)

private def box27658_7_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram123_right.bind (run row27658Orientation.signs 21 0x715454712130321071548471547121307154547171545471715454717154547150747154407132707310))).map Grid.toRows)
private def box27658_7_gram125_run0 : Option (Grid 12) := box27658_7_gram125_run0Rows.map Grid.ofRows
private theorem box27658_7_gram125_run0_eq : (box27658_7_gram123_right.bind (run row27658Orientation.signs 21 0x715454712130321071548471547121307154547171545471715454717154547150747154407132707310)) = box27658_7_gram125_run0 := by decide +kernel

private theorem box27658_7_gram125_run : box27658_7_gram123_right.bind (run row27658Orientation.signs 21 0x715454712130321071548471547121307154547171545471715454717154547150747154407132707310) = box27658_7_gram125_run0 :=
  box27658_7_gram125_run0_eq

private def box27658_7_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram125_run0 0 0 0 7 (91769852190669) false).map Grid.toRows)
private def box27658_7_gram125_left : Option (Grid 12) := box27658_7_gram125_leftRows.map Grid.ofRows
private theorem box27658_7_gram125_left_eq : splitChild? row27658Orientation.signs box27658_7_gram125_run0 0 0 0 7 (91769852190669) false = box27658_7_gram125_left := by decide +kernel

private def box27658_7_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram125_run0 0 0 0 7 (91769852190669) true).map Grid.toRows)
private def box27658_7_gram125_right : Option (Grid 12) := box27658_7_gram125_rightRows.map Grid.ofRows
private theorem box27658_7_gram125_right_eq : splitChild? row27658Orientation.signs box27658_7_gram125_run0 0 0 0 7 (91769852190669) true = box27658_7_gram125_right := by decide +kernel

private def box27658_7_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram125_left.bind (run row27658Orientation.signs 26 0x21b8b2969253b6436452813282715271427142519540b1402130531052103210b384b084b0838073437150714071327021707310))).map Grid.toRows)
private def box27658_7_gram126_run0 : Option (Grid 12) := box27658_7_gram126_run0Rows.map Grid.ofRows
private theorem box27658_7_gram126_run0_eq : (box27658_7_gram125_left.bind (run row27658Orientation.signs 26 0x21b8b2969253b6436452813282715271427142519540b1402130531052103210b384b084b0838073437150714071327021707310)) = box27658_7_gram126_run0 := by decide +kernel

private theorem box27658_7_gram126_run : box27658_7_gram125_left.bind (run row27658Orientation.signs 26 0x21b8b2969253b6436452813282715271427142519540b1402130531052103210b384b084b0838073437150714071327021707310) = box27658_7_gram126_run0 :=
  box27658_7_gram126_run0_eq

def box27658_7_gram126 : Tree 12 := .close 26 0x21b8b2969253b6436452813282715271427142519540b1402130531052103210b384b084b0838073437150714071327021707310
private theorem box27658_7_gram126_checked : box27658_7_gram126.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram125_left = true :=
  Tree.checkToFrom_close_eq box27658_7_gram126_run (by decide +kernel)

private def box27658_7_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram125_right.bind (run row27658Orientation.signs 32 0x82b4645365bab296b642b296645365bab642b296b642b5409540b296b28464939253b643b2814051b17043509540b24053103210b084b083807343718271527142718071507140714251327021707310))).map Grid.toRows)
private def box27658_7_gram127_run0 : Option (Grid 12) := box27658_7_gram127_run0Rows.map Grid.ofRows
private theorem box27658_7_gram127_run0_eq : (box27658_7_gram125_right.bind (run row27658Orientation.signs 32 0x82b4645365bab296b642b296645365bab642b296b642b5409540b296b28464939253b643b2814051b17043509540b24053103210b084b083807343718271527142718071507140714251327021707310)) = box27658_7_gram127_run0 := by decide +kernel

private def box27658_7_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram127_run0.bind (run row27658Orientation.signs 8 0x82b4645365bab296b642b296645365ba))).map Grid.toRows)
private def box27658_7_gram127_run32 : Option (Grid 12) := box27658_7_gram127_run32Rows.map Grid.ofRows
private theorem box27658_7_gram127_run32_eq : (box27658_7_gram127_run0.bind (run row27658Orientation.signs 8 0x82b4645365bab296b642b296645365ba)) = box27658_7_gram127_run32 := by decide +kernel

private theorem box27658_7_gram127_run : box27658_7_gram125_right.bind (run row27658Orientation.signs 40 0x82b4645365bab296b642b296645365bab642b296b642b5409540b296b28464939253b643b2814051b17043509540b24053103210b084b083807343718271527142718071507140714251327021707310) = box27658_7_gram127_run32 :=
  run_from_eq row27658Orientation.signs 32 8 0x82b4645365bab296b642b296645365bab642b296b642b5409540b296b28464939253b643b2814051b17043509540b24053103210b084b083807343718271527142718071507140714251327021707310 box27658_7_gram127_run0_eq (box27658_7_gram127_run32_eq)

private def box27658_7_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram127_run32 0 0 0 7 (102479068386549) false).map Grid.toRows)
private def box27658_7_gram127_left : Option (Grid 12) := box27658_7_gram127_leftRows.map Grid.ofRows
private theorem box27658_7_gram127_left_eq : splitChild? row27658Orientation.signs box27658_7_gram127_run32 0 0 0 7 (102479068386549) false = box27658_7_gram127_left := by decide +kernel

private def box27658_7_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram127_run32 0 0 0 7 (102479068386549) true).map Grid.toRows)
private def box27658_7_gram127_right : Option (Grid 12) := box27658_7_gram127_rightRows.map Grid.ofRows
private theorem box27658_7_gram127_right_eq : splitChild? row27658Orientation.signs box27658_7_gram127_run32 0 0 0 7 (102479068386549) true = box27658_7_gram127_right := by decide +kernel

private def box27658_7_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram127_left.bind (run row27658Orientation.signs 10 0x32b8b397b296b384925343718271327021707310))).map Grid.toRows)
private def box27658_7_gram128_run0 : Option (Grid 12) := box27658_7_gram128_run0Rows.map Grid.ofRows
private theorem box27658_7_gram128_run0_eq : (box27658_7_gram127_left.bind (run row27658Orientation.signs 10 0x32b8b397b296b384925343718271327021707310)) = box27658_7_gram128_run0 := by decide +kernel

private theorem box27658_7_gram128_run : box27658_7_gram127_left.bind (run row27658Orientation.signs 10 0x32b8b397b296b384925343718271327021707310) = box27658_7_gram128_run0 :=
  box27658_7_gram128_run0_eq

def box27658_7_gram128 : Tree 12 := .close 10 0x32b8b397b296b384925343718271327021707310
private theorem box27658_7_gram128_checked : box27658_7_gram128.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram127_left = true :=
  Tree.checkToFrom_close_eq box27658_7_gram128_run (by decide +kernel)

private def box27658_7_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram127_right.bind (run row27658Orientation.signs 28 0xb082b072b052b2818271b071b721b740b520b29682b4b284b184b08480739253b64281328271527142718071507140713270b17021707310))).map Grid.toRows)
private def box27658_7_gram129_run0 : Option (Grid 12) := box27658_7_gram129_run0Rows.map Grid.ofRows
private theorem box27658_7_gram129_run0_eq : (box27658_7_gram127_right.bind (run row27658Orientation.signs 28 0xb082b072b052b2818271b071b721b740b520b29682b4b284b184b08480739253b64281328271527142718071507140713270b17021707310)) = box27658_7_gram129_run0 := by decide +kernel

private theorem box27658_7_gram129_run : box27658_7_gram127_right.bind (run row27658Orientation.signs 28 0xb082b072b052b2818271b071b721b740b520b29682b4b284b184b08480739253b64281328271527142718071507140713270b17021707310) = box27658_7_gram129_run0 :=
  box27658_7_gram129_run0_eq

def box27658_7_gram129 : Tree 12 := .close 28 0xb082b072b052b2818271b071b721b740b520b29682b4b284b184b08480739253b64281328271527142718071507140713270b17021707310
private theorem box27658_7_gram129_checked : box27658_7_gram129.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram127_right = true :=
  Tree.checkToFrom_close_eq box27658_7_gram129_run (by decide +kernel)

def box27658_7_gram127 : Tree 12 := .split 40 0x82b4645365bab296b642b296645365bab642b296b642b5409540b296b28464939253b643b2814051b17043509540b24053103210b084b083807343718271527142718071507140714251327021707310 0 7 (102479068386549) box27658_7_gram128 box27658_7_gram129
private theorem box27658_7_gram127_checked : box27658_7_gram127.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram125_right = true :=
  Tree.checkToFrom_split_eq box27658_7_gram127_run box27658_7_gram127_left_eq box27658_7_gram127_right_eq box27658_7_gram128_checked box27658_7_gram129_checked

def box27658_7_gram125 : Tree 12 := .split 21 0x715454712130321071548471547121307154547171545471715454717154547150747154407132707310 0 7 (91769852190669) box27658_7_gram126 box27658_7_gram127
private theorem box27658_7_gram125_checked : box27658_7_gram125.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram123_right = true :=
  Tree.checkToFrom_split_eq box27658_7_gram125_run box27658_7_gram125_left_eq box27658_7_gram125_right_eq box27658_7_gram126_checked box27658_7_gram127_checked

def box27658_7_gram123 : Tree 12 := .split 8 0x70545471715454717154547171545471 0 7 (70351419798910) box27658_7_gram124 box27658_7_gram125
theorem box27658_7_gram123_checked : box27658_7_gram123.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram45_right = true :=
  Tree.checkToFrom_split_eq box27658_7_gram123_run box27658_7_gram123_left_eq box27658_7_gram123_right_eq box27658_7_gram124_checked box27658_7_gram125_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
