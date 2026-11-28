module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box15.Bounds

/-! # Gram checks for row 8141 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box8141_15_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram132_right.bind (run row8141Orientation.signs 8 0xb470b098b0718071b197819790719031))).map Grid.toRows)
private def box8141_15_gram182_run0 : Option (Grid 12) := box8141_15_gram182_run0Rows.map Grid.ofRows
private theorem box8141_15_gram182_run0_eq : (box8141_15_gram132_right.bind (run row8141Orientation.signs 8 0xb470b098b0718071b197819790719031)) = box8141_15_gram182_run0 := by decide +kernel

private theorem box8141_15_gram182_run : box8141_15_gram132_right.bind (run row8141Orientation.signs 8 0xb470b098b0718071b197819790719031) = box8141_15_gram182_run0 :=
  box8141_15_gram182_run0_eq

private def box8141_15_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram182_run0 0 0 1 7 (63949368937238) false).map Grid.toRows)
private def box8141_15_gram182_left : Option (Grid 12) := box8141_15_gram182_leftRows.map Grid.ofRows
private theorem box8141_15_gram182_left_eq : splitChild? row8141Orientation.signs box8141_15_gram182_run0 0 0 1 7 (63949368937238) false = box8141_15_gram182_left := by decide +kernel

private def box8141_15_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram182_run0 0 0 1 7 (63949368937238) true).map Grid.toRows)
private def box8141_15_gram182_right : Option (Grid 12) := box8141_15_gram182_rightRows.map Grid.ofRows
private theorem box8141_15_gram182_right_eq : splitChild? row8141Orientation.signs box8141_15_gram182_run0 0 0 1 7 (63949368937238) true = box8141_15_gram182_right := by decide +kernel

private def box8141_15_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram182_left.bind (run row8141Orientation.signs 6 0xb194b47151b8b197b1947031))).map Grid.toRows)
private def box8141_15_gram183_run0 : Option (Grid 12) := box8141_15_gram183_run0Rows.map Grid.ofRows
private theorem box8141_15_gram183_run0_eq : (box8141_15_gram182_left.bind (run row8141Orientation.signs 6 0xb194b47151b8b197b1947031)) = box8141_15_gram183_run0 := by decide +kernel

private theorem box8141_15_gram183_run : box8141_15_gram182_left.bind (run row8141Orientation.signs 6 0xb194b47151b8b197b1947031) = box8141_15_gram183_run0 :=
  box8141_15_gram183_run0_eq

private def box8141_15_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram183_run0 0 0 1 9 (153489276532321) false).map Grid.toRows)
private def box8141_15_gram183_left : Option (Grid 12) := box8141_15_gram183_leftRows.map Grid.ofRows
private theorem box8141_15_gram183_left_eq : splitChild? row8141Orientation.signs box8141_15_gram183_run0 0 0 1 9 (153489276532321) false = box8141_15_gram183_left := by decide +kernel

private def box8141_15_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram183_run0 0 0 1 9 (153489276532321) true).map Grid.toRows)
private def box8141_15_gram183_right : Option (Grid 12) := box8141_15_gram183_rightRows.map Grid.ofRows
private theorem box8141_15_gram183_right_eq : splitChild? row8141Orientation.signs box8141_15_gram183_run0 0 0 1 9 (153489276532321) true = box8141_15_gram183_right := by decide +kernel

private def box8141_15_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram183_left.bind (run row8141Orientation.signs 32 0x905250919271902151902170721051baa1b872b621b6b2a592a56194967490748164a2435062ba71a971a3714371607132402140a1b874a88197a487a1b56194a1849674876476b14371407174a881976174876474a8876474a8876474a8876476b1509174a86194876474a896b7876476b1b1946194a37496b174919071))).map Grid.toRows)
private def box8141_15_gram184_run0 : Option (Grid 12) := box8141_15_gram184_run0Rows.map Grid.ofRows
private theorem box8141_15_gram184_run0_eq : (box8141_15_gram183_left.bind (run row8141Orientation.signs 32 0x905250919271902151902170721051baa1b872b621b6b2a592a56194967490748164a2435062ba71a971a3714371607132402140a1b874a88197a487a1b56194a1849674876476b14371407174a881976174876474a8876474a8876474a8876476b1509174a86194876474a896b7876476b1b1946194a37496b174919071)) = box8141_15_gram184_run0 := by decide +kernel

private def box8141_15_gram184_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram184_run0.bind (run row8141Orientation.signs 31 0x905250919271902151902170721051baa1b872b621b6b2a592a56194967490748164a2435062ba71a971a3714371607132402140a1b874a88197a487a1b5))).map Grid.toRows)
private def box8141_15_gram184_run32 : Option (Grid 12) := box8141_15_gram184_run32Rows.map Grid.ofRows
private theorem box8141_15_gram184_run32_eq : (box8141_15_gram184_run0.bind (run row8141Orientation.signs 31 0x905250919271902151902170721051baa1b872b621b6b2a592a56194967490748164a2435062ba71a971a3714371607132402140a1b874a88197a487a1b5)) = box8141_15_gram184_run32 := by decide +kernel

private theorem box8141_15_gram184_run : box8141_15_gram183_left.bind (run row8141Orientation.signs 63 0x905250919271902151902170721051baa1b872b621b6b2a592a56194967490748164a2435062ba71a971a3714371607132402140a1b874a88197a487a1b56194a1849674876476b14371407174a881976174876474a8876474a8876474a8876476b1509174a86194876474a896b7876476b1b1946194a37496b174919071) = box8141_15_gram184_run32 :=
  run_from_eq row8141Orientation.signs 32 31 0x905250919271902151902170721051baa1b872b621b6b2a592a56194967490748164a2435062ba71a971a3714371607132402140a1b874a88197a487a1b56194a1849674876476b14371407174a881976174876474a8876474a8876474a8876476b1509174a86194876474a896b7876476b1b1946194a37496b174919071 box8141_15_gram184_run0_eq (box8141_15_gram184_run32_eq)

def box8141_15_gram184 : Tree 12 := .close 63 0x905250919271902151902170721051baa1b872b621b6b2a592a56194967490748164a2435062ba71a971a3714371607132402140a1b874a88197a487a1b56194a1849674876476b14371407174a881976174876474a8876474a8876474a8876476b1509174a86194876474a896b7876476b1b1946194a37496b174919071
private theorem box8141_15_gram184_checked : box8141_15_gram184.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram183_left = true :=
  Tree.checkToFrom_close_eq box8141_15_gram184_run (by decide +kernel)

private def box8141_15_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram183_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_15_gram185_run0 : Option (Grid 12) := box8141_15_gram185_run0Rows.map Grid.ofRows
private theorem box8141_15_gram185_run0_eq : (box8141_15_gram183_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_15_gram185_run0 := by decide +kernel

private theorem box8141_15_gram185_run : box8141_15_gram183_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_15_gram185_run0 :=
  box8141_15_gram185_run0_eq

def box8141_15_gram185 : Tree 12 := .close 1 0x9071
private theorem box8141_15_gram185_checked : box8141_15_gram185.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram183_right = true :=
  Tree.checkToFrom_close_eq box8141_15_gram185_run (by decide +kernel)

def box8141_15_gram183 : Tree 12 := .split 6 0xb194b47151b8b197b1947031 1 9 (153489276532321) box8141_15_gram184 box8141_15_gram185
private theorem box8141_15_gram183_checked : box8141_15_gram183.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram182_left = true :=
  Tree.checkToFrom_split_eq box8141_15_gram183_run box8141_15_gram183_left_eq box8141_15_gram183_right_eq box8141_15_gram184_checked box8141_15_gram185_checked

private def box8141_15_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram182_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_15_gram186_run0 : Option (Grid 12) := box8141_15_gram186_run0Rows.map Grid.ofRows
private theorem box8141_15_gram186_run0_eq : (box8141_15_gram182_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_15_gram186_run0 := by decide +kernel

private theorem box8141_15_gram186_run : box8141_15_gram182_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_15_gram186_run0 :=
  box8141_15_gram186_run0_eq

def box8141_15_gram186 : Tree 12 := .close 1 0x9071
private theorem box8141_15_gram186_checked : box8141_15_gram186.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram182_right = true :=
  Tree.checkToFrom_close_eq box8141_15_gram186_run (by decide +kernel)

def box8141_15_gram182 : Tree 12 := .split 8 0xb470b098b0718071b197819790719031 1 7 (63949368937238) box8141_15_gram183 box8141_15_gram186
theorem box8141_15_gram182_checked : box8141_15_gram182.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram132_right = true :=
  Tree.checkToFrom_split_eq box8141_15_gram182_run box8141_15_gram182_left_eq box8141_15_gram182_right_eq box8141_15_gram183_checked box8141_15_gram186_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
