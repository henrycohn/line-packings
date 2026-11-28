module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box14.Bounds

/-! # Gram checks for row 23068 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23068_14_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram112_right.bind (run row23068Orientation.signs 8 0x85b1b251b185718385b1438181b5b185))).map Grid.toRows)
private def box23068_14_gram178_run0 : Option (Grid 12) := box23068_14_gram178_run0Rows.map Grid.ofRows
private theorem box23068_14_gram178_run0_eq : (box23068_14_gram112_right.bind (run row23068Orientation.signs 8 0x85b1b251b185718385b1438181b5b185)) = box23068_14_gram178_run0 := by decide +kernel

private theorem box23068_14_gram178_run : box23068_14_gram112_right.bind (run row23068Orientation.signs 8 0x85b1b251b185718385b1438181b5b185) = box23068_14_gram178_run0 :=
  box23068_14_gram178_run0_eq

private def box23068_14_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram178_run0 0 0 0 5 (187845852970152) false).map Grid.toRows)
private def box23068_14_gram178_left : Option (Grid 12) := box23068_14_gram178_leftRows.map Grid.ofRows
private theorem box23068_14_gram178_left_eq : splitChild? row23068Orientation.signs box23068_14_gram178_run0 0 0 0 5 (187845852970152) false = box23068_14_gram178_left := by decide +kernel

private def box23068_14_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram178_run0 0 0 0 5 (187845852970152) true).map Grid.toRows)
private def box23068_14_gram178_right : Option (Grid 12) := box23068_14_gram178_rightRows.map Grid.ofRows
private theorem box23068_14_gram178_right_eq : splitChild? row23068Orientation.signs box23068_14_gram178_run0 0 0 0 5 (187845852970152) true = box23068_14_gram178_right := by decide +kernel

private def box23068_14_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram178_left.bind (run row23068Orientation.signs 3 0xb18585315310))).map Grid.toRows)
private def box23068_14_gram179_run0 : Option (Grid 12) := box23068_14_gram179_run0Rows.map Grid.ofRows
private theorem box23068_14_gram179_run0_eq : (box23068_14_gram178_left.bind (run row23068Orientation.signs 3 0xb18585315310)) = box23068_14_gram179_run0 := by decide +kernel

private theorem box23068_14_gram179_run : box23068_14_gram178_left.bind (run row23068Orientation.signs 3 0xb18585315310) = box23068_14_gram179_run0 :=
  box23068_14_gram179_run0_eq

def box23068_14_gram179 : Tree 12 := .close 3 0xb18585315310
private theorem box23068_14_gram179_checked : box23068_14_gram179.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram178_left = true :=
  Tree.checkToFrom_close_eq box23068_14_gram179_run (by decide +kernel)

private theorem box23068_14_gram180_run : box23068_14_gram178_right.bind (run row23068Orientation.signs 0 0x0) = box23068_14_gram178_right :=
  run_from_zero row23068Orientation.signs 0 box23068_14_gram178_right

private def box23068_14_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram178_right 0 0 0 5 (198587637356329) false).map Grid.toRows)
private def box23068_14_gram180_left : Option (Grid 12) := box23068_14_gram180_leftRows.map Grid.ofRows
private theorem box23068_14_gram180_left_eq : splitChild? row23068Orientation.signs box23068_14_gram178_right 0 0 0 5 (198587637356329) false = box23068_14_gram180_left := by decide +kernel

private def box23068_14_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram178_right 0 0 0 5 (198587637356329) true).map Grid.toRows)
private def box23068_14_gram180_right : Option (Grid 12) := box23068_14_gram180_rightRows.map Grid.ofRows
private theorem box23068_14_gram180_right_eq : splitChild? row23068Orientation.signs box23068_14_gram178_right 0 0 0 5 (198587637356329) true = box23068_14_gram180_right := by decide +kernel

private def box23068_14_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram180_left.bind (run row23068Orientation.signs 3 0x81b585315310))).map Grid.toRows)
private def box23068_14_gram181_run0 : Option (Grid 12) := box23068_14_gram181_run0Rows.map Grid.ofRows
private theorem box23068_14_gram181_run0_eq : (box23068_14_gram180_left.bind (run row23068Orientation.signs 3 0x81b585315310)) = box23068_14_gram181_run0 := by decide +kernel

private theorem box23068_14_gram181_run : box23068_14_gram180_left.bind (run row23068Orientation.signs 3 0x81b585315310) = box23068_14_gram181_run0 :=
  box23068_14_gram181_run0_eq

def box23068_14_gram181 : Tree 12 := .close 3 0x81b585315310
private theorem box23068_14_gram181_checked : box23068_14_gram181.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram180_left = true :=
  Tree.checkToFrom_close_eq box23068_14_gram181_run (by decide +kernel)

private def box23068_14_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram180_right.bind (run row23068Orientation.signs 17 0x7453215365b2753232102153713254b1b46032102153b253b351b051325021505310))).map Grid.toRows)
private def box23068_14_gram182_run0 : Option (Grid 12) := box23068_14_gram182_run0Rows.map Grid.ofRows
private theorem box23068_14_gram182_run0_eq : (box23068_14_gram180_right.bind (run row23068Orientation.signs 17 0x7453215365b2753232102153713254b1b46032102153b253b351b051325021505310)) = box23068_14_gram182_run0 := by decide +kernel

private theorem box23068_14_gram182_run : box23068_14_gram180_right.bind (run row23068Orientation.signs 17 0x7453215365b2753232102153713254b1b46032102153b253b351b051325021505310) = box23068_14_gram182_run0 :=
  box23068_14_gram182_run0_eq

private def box23068_14_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram182_run0 0 0 1 11 (118724300455029) false).map Grid.toRows)
private def box23068_14_gram182_left : Option (Grid 12) := box23068_14_gram182_leftRows.map Grid.ofRows
private theorem box23068_14_gram182_left_eq : splitChild? row23068Orientation.signs box23068_14_gram182_run0 0 0 1 11 (118724300455029) false = box23068_14_gram182_left := by decide +kernel

private def box23068_14_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram182_run0 0 0 1 11 (118724300455029) true).map Grid.toRows)
private def box23068_14_gram182_right : Option (Grid 12) := box23068_14_gram182_rightRows.map Grid.ofRows
private theorem box23068_14_gram182_right_eq : splitChild? row23068Orientation.signs box23068_14_gram182_run0 0 0 1 11 (118724300455029) true = box23068_14_gram182_right := by decide +kernel

private def box23068_14_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram182_left.bind (run row23068Orientation.signs 32 0x4297719474b1b781b751719474b1b781b751719474b1b781b751719474b1b781b751719474b1b781b751719474b1b781b751719474b1b781b751719474b1b781b75154b1435192b0b460719454b1b781b2614061923191b061b0b960b46061b5b7538753b253b381b351b051))).map Grid.toRows)
private def box23068_14_gram183_run0 : Option (Grid 12) := box23068_14_gram183_run0Rows.map Grid.ofRows
private theorem box23068_14_gram183_run0_eq : (box23068_14_gram182_left.bind (run row23068Orientation.signs 32 0x4297719474b1b781b751719474b1b781b751719474b1b781b751719474b1b781b751719474b1b781b751719474b1b781b751719474b1b781b751719474b1b781b75154b1435192b0b460719454b1b781b2614061923191b061b0b960b46061b5b7538753b253b381b351b051)) = box23068_14_gram183_run0 := by decide +kernel

private def box23068_14_gram183_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram183_run0.bind (run row23068Orientation.signs 22 0x4297719474b1b781b751719474b1b781b751719474b1b781b751719474b1b781b751719474b1b781b7517194))).map Grid.toRows)
private def box23068_14_gram183_run32 : Option (Grid 12) := box23068_14_gram183_run32Rows.map Grid.ofRows
private theorem box23068_14_gram183_run32_eq : (box23068_14_gram183_run0.bind (run row23068Orientation.signs 22 0x4297719474b1b781b751719474b1b781b751719474b1b781b751719474b1b781b751719474b1b781b7517194)) = box23068_14_gram183_run32 := by decide +kernel

private theorem box23068_14_gram183_run : box23068_14_gram182_left.bind (run row23068Orientation.signs 54 0x4297719474b1b781b751719474b1b781b751719474b1b781b751719474b1b781b751719474b1b781b751719474b1b781b751719474b1b781b751719474b1b781b75154b1435192b0b460719454b1b781b2614061923191b061b0b960b46061b5b7538753b253b381b351b051) = box23068_14_gram183_run32 :=
  run_from_eq row23068Orientation.signs 32 22 0x4297719474b1b781b751719474b1b781b751719474b1b781b751719474b1b781b751719474b1b781b751719474b1b781b751719474b1b781b751719474b1b781b75154b1435192b0b460719454b1b781b2614061923191b061b0b960b46061b5b7538753b253b381b351b051 box23068_14_gram183_run0_eq (box23068_14_gram183_run32_eq)

private def box23068_14_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram183_run32 0 0 0 5 (203958529549417) false).map Grid.toRows)
private def box23068_14_gram183_left : Option (Grid 12) := box23068_14_gram183_leftRows.map Grid.ofRows
private theorem box23068_14_gram183_left_eq : splitChild? row23068Orientation.signs box23068_14_gram183_run32 0 0 0 5 (203958529549417) false = box23068_14_gram183_left := by decide +kernel

private def box23068_14_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram183_run32 0 0 0 5 (203958529549417) true).map Grid.toRows)
private def box23068_14_gram183_right : Option (Grid 12) := box23068_14_gram183_rightRows.map Grid.ofRows
private theorem box23068_14_gram183_right_eq : splitChild? row23068Orientation.signs box23068_14_gram183_run32 0 0 0 5 (203958529549417) true = box23068_14_gram183_right := by decide +kernel

private def box23068_14_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram183_left.bind (run row23068Orientation.signs 3 0x81b585315310))).map Grid.toRows)
private def box23068_14_gram184_run0 : Option (Grid 12) := box23068_14_gram184_run0Rows.map Grid.ofRows
private theorem box23068_14_gram184_run0_eq : (box23068_14_gram183_left.bind (run row23068Orientation.signs 3 0x81b585315310)) = box23068_14_gram184_run0 := by decide +kernel

private theorem box23068_14_gram184_run : box23068_14_gram183_left.bind (run row23068Orientation.signs 3 0x81b585315310) = box23068_14_gram184_run0 :=
  box23068_14_gram184_run0_eq

def box23068_14_gram184 : Tree 12 := .close 3 0x81b585315310
private theorem box23068_14_gram184_checked : box23068_14_gram184.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram183_left = true :=
  Tree.checkToFrom_close_eq box23068_14_gram184_run (by decide +kernel)

private def box23068_14_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram183_right.bind (run row23068Orientation.signs 21 0x437274324371423173213210429743757194547392737453753271329231732143214250325021505310))).map Grid.toRows)
private def box23068_14_gram185_run0 : Option (Grid 12) := box23068_14_gram185_run0Rows.map Grid.ofRows
private theorem box23068_14_gram185_run0_eq : (box23068_14_gram183_right.bind (run row23068Orientation.signs 21 0x437274324371423173213210429743757194547392737453753271329231732143214250325021505310)) = box23068_14_gram185_run0 := by decide +kernel

private theorem box23068_14_gram185_run : box23068_14_gram183_right.bind (run row23068Orientation.signs 21 0x437274324371423173213210429743757194547392737453753271329231732143214250325021505310) = box23068_14_gram185_run0 :=
  box23068_14_gram185_run0_eq

def box23068_14_gram185 : Tree 12 := .close 21 0x437274324371423173213210429743757194547392737453753271329231732143214250325021505310
private theorem box23068_14_gram185_checked : box23068_14_gram185.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram183_right = true :=
  Tree.checkToFrom_close_eq box23068_14_gram185_run (by decide +kernel)

def box23068_14_gram183 : Tree 12 := .split 54 0x4297719474b1b781b751719474b1b781b751719474b1b781b751719474b1b781b751719474b1b781b751719474b1b781b751719474b1b781b751719474b1b781b75154b1435192b0b460719454b1b781b2614061923191b061b0b960b46061b5b7538753b253b381b351b051 0 5 (203958529549417) box23068_14_gram184 box23068_14_gram185
private theorem box23068_14_gram183_checked : box23068_14_gram183.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram182_left = true :=
  Tree.checkToFrom_split_eq box23068_14_gram183_run box23068_14_gram183_left_eq box23068_14_gram183_right_eq box23068_14_gram184_checked box23068_14_gram185_checked

private def box23068_14_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram182_right.bind (run row23068Orientation.signs 3 0x853181b585b1))).map Grid.toRows)
private def box23068_14_gram186_run0 : Option (Grid 12) := box23068_14_gram186_run0Rows.map Grid.ofRows
private theorem box23068_14_gram186_run0_eq : (box23068_14_gram182_right.bind (run row23068Orientation.signs 3 0x853181b585b1)) = box23068_14_gram186_run0 := by decide +kernel

private theorem box23068_14_gram186_run : box23068_14_gram182_right.bind (run row23068Orientation.signs 3 0x853181b585b1) = box23068_14_gram186_run0 :=
  box23068_14_gram186_run0_eq

def box23068_14_gram186 : Tree 12 := .close 3 0x853181b585b1
private theorem box23068_14_gram186_checked : box23068_14_gram186.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram182_right = true :=
  Tree.checkToFrom_close_eq box23068_14_gram186_run (by decide +kernel)

def box23068_14_gram182 : Tree 12 := .split 17 0x7453215365b2753232102153713254b1b46032102153b253b351b051325021505310 1 11 (118724300455029) box23068_14_gram183 box23068_14_gram186
private theorem box23068_14_gram182_checked : box23068_14_gram182.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram180_right = true :=
  Tree.checkToFrom_split_eq box23068_14_gram182_run box23068_14_gram182_left_eq box23068_14_gram182_right_eq box23068_14_gram183_checked box23068_14_gram186_checked

def box23068_14_gram180 : Tree 12 := .split 0 0x0 0 5 (198587637356329) box23068_14_gram181 box23068_14_gram182
private theorem box23068_14_gram180_checked : box23068_14_gram180.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram178_right = true :=
  Tree.checkToFrom_split_eq box23068_14_gram180_run box23068_14_gram180_left_eq box23068_14_gram180_right_eq box23068_14_gram181_checked box23068_14_gram182_checked

def box23068_14_gram178 : Tree 12 := .split 8 0x85b1b251b185718385b1438181b5b185 0 5 (187845852970152) box23068_14_gram179 box23068_14_gram180
theorem box23068_14_gram178_checked : box23068_14_gram178.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram112_right = true :=
  Tree.checkToFrom_split_eq box23068_14_gram178_run box23068_14_gram178_left_eq box23068_14_gram178_right_eq box23068_14_gram179_checked box23068_14_gram180_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
