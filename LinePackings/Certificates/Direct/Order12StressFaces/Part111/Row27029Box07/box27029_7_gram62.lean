module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box07.Bounds

/-! # Gram checks for row 27029 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27029_7_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram36_right.bind (run row27029Orientation.signs 4 0x76b5b275b781b051))).map Grid.toRows)
private def box27029_7_gram62_run0 : Option (Grid 12) := box27029_7_gram62_run0Rows.map Grid.ofRows
private theorem box27029_7_gram62_run0_eq : (box27029_7_gram36_right.bind (run row27029Orientation.signs 4 0x76b5b275b781b051)) = box27029_7_gram62_run0 := by decide +kernel

private theorem box27029_7_gram62_run : box27029_7_gram36_right.bind (run row27029Orientation.signs 4 0x76b5b275b781b051) = box27029_7_gram62_run0 :=
  box27029_7_gram62_run0_eq

private def box27029_7_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram62_run0 0 0 3 11 (-45324678199669) false).map Grid.toRows)
private def box27029_7_gram62_left : Option (Grid 12) := box27029_7_gram62_leftRows.map Grid.ofRows
private theorem box27029_7_gram62_left_eq : splitChild? row27029Orientation.signs box27029_7_gram62_run0 0 0 3 11 (-45324678199669) false = box27029_7_gram62_left := by decide +kernel

private def box27029_7_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram62_run0 0 0 3 11 (-45324678199669) true).map Grid.toRows)
private def box27029_7_gram62_right : Option (Grid 12) := box27029_7_gram62_rightRows.map Grid.ofRows
private theorem box27029_7_gram62_right_eq : splitChild? row27029Orientation.signs box27029_7_gram62_run0 0 0 3 11 (-45324678199669) true = box27029_7_gram62_right := by decide +kernel

private def box27029_7_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram62_left.bind (run row27029Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27029_7_gram63_run0 : Option (Grid 12) := box27029_7_gram63_run0Rows.map Grid.ofRows
private theorem box27029_7_gram63_run0_eq : (box27029_7_gram62_left.bind (run row27029Orientation.signs 1 0xb031)) = box27029_7_gram63_run0 := by decide +kernel

private theorem box27029_7_gram63_run : box27029_7_gram62_left.bind (run row27029Orientation.signs 1 0xb031) = box27029_7_gram63_run0 :=
  box27029_7_gram63_run0_eq

def box27029_7_gram63 : Tree 12 := .close 1 0xb031
private theorem box27029_7_gram63_checked : box27029_7_gram63.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram62_left = true :=
  Tree.checkToFrom_close_eq box27029_7_gram63_run (by decide +kernel)

private def box27029_7_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram62_right.bind (run row27029Orientation.signs 10 0xa051504161b554b354b0b430a3b873b5b043b431))).map Grid.toRows)
private def box27029_7_gram64_run0 : Option (Grid 12) := box27029_7_gram64_run0Rows.map Grid.ofRows
private theorem box27029_7_gram64_run0_eq : (box27029_7_gram62_right.bind (run row27029Orientation.signs 10 0xa051504161b554b354b0b430a3b873b5b043b431)) = box27029_7_gram64_run0 := by decide +kernel

private theorem box27029_7_gram64_run : box27029_7_gram62_right.bind (run row27029Orientation.signs 10 0xa051504161b554b354b0b430a3b873b5b043b431) = box27029_7_gram64_run0 :=
  box27029_7_gram64_run0_eq

private def box27029_7_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram64_run0 0 0 1 11 (184743634508695) false).map Grid.toRows)
private def box27029_7_gram64_left : Option (Grid 12) := box27029_7_gram64_leftRows.map Grid.ofRows
private theorem box27029_7_gram64_left_eq : splitChild? row27029Orientation.signs box27029_7_gram64_run0 0 0 1 11 (184743634508695) false = box27029_7_gram64_left := by decide +kernel

private def box27029_7_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram64_run0 0 0 1 11 (184743634508695) true).map Grid.toRows)
private def box27029_7_gram64_right : Option (Grid 12) := box27029_7_gram64_rightRows.map Grid.ofRows
private theorem box27029_7_gram64_right_eq : splitChild? row27029Orientation.signs box27029_7_gram64_run0 0 0 1 11 (184743634508695) true = box27029_7_gram64_right := by decide +kernel

private def box27029_7_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram64_left.bind (run row27029Orientation.signs 32 0x40a6a49660b4b0a4a694a6b3a4b364b3ba53a382a0726352605270328271b4a0321064a952a773b521b5ba75b275a6b365b3a2b3a3b2a372a072b7527352635263b852a765b3a2b3635270328671a4b0a3b02180a34063b873b571b561b5a3b465b3a072b75263528671a4b0a28063b861b565b382b3b253a0726352703286718271a280325063b861b521b5a0b465b382b3b253804365b26372a072703250b18671b451325063b8a28771b570b584b354b382b380b3b253b04350b18671b451b051b431b0313250))).map Grid.toRows)
private def box27029_7_gram65_run0 : Option (Grid 12) := box27029_7_gram65_run0Rows.map Grid.ofRows
private theorem box27029_7_gram65_run0_eq : (box27029_7_gram64_left.bind (run row27029Orientation.signs 32 0x40a6a49660b4b0a4a694a6b3a4b364b3ba53a382a0726352605270328271b4a0321064a952a773b521b5ba75b275a6b365b3a2b3a3b2a372a072b7527352635263b852a765b3a2b3635270328671a4b0a3b02180a34063b873b571b561b5a3b465b3a072b75263528671a4b0a28063b861b565b382b3b253a0726352703286718271a280325063b861b521b5a0b465b382b3b253804365b26372a072703250b18671b451325063b8a28771b570b584b354b382b380b3b253b04350b18671b451b051b431b0313250)) = box27029_7_gram65_run0 := by decide +kernel

private def box27029_7_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram65_run0.bind (run row27029Orientation.signs 32 0x40a6a49660b4b0a4a694a6b3a4b364b3ba53a382a0726352605270328271b4a0321064a952a773b521b5ba75b275a6b365b3a2b3a3b2a372a072b7527352635263b852a765b3a2b3635270328671a4b0a3b02180a34063b873b571b561b5a3b465b3a072b75263528671a4b0a28063b861b565b382b3b253a0726352703286718271a280325063b8))).map Grid.toRows)
private def box27029_7_gram65_run32 : Option (Grid 12) := box27029_7_gram65_run32Rows.map Grid.ofRows
private theorem box27029_7_gram65_run32_eq : (box27029_7_gram65_run0.bind (run row27029Orientation.signs 32 0x40a6a49660b4b0a4a694a6b3a4b364b3ba53a382a0726352605270328271b4a0321064a952a773b521b5ba75b275a6b365b3a2b3a3b2a372a072b7527352635263b852a765b3a2b3635270328671a4b0a3b02180a34063b873b571b561b5a3b465b3a072b75263528671a4b0a28063b861b565b382b3b253a0726352703286718271a280325063b8)) = box27029_7_gram65_run32 := by decide +kernel

private def box27029_7_gram65_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram65_run32.bind (run row27029Orientation.signs 32 0x40a6a49660b4b0a4a694a6b3a4b364b3ba53a382a0726352605270328271b4a0321064a952a773b521b5ba75b275a6b365b3a2b3a3b2a372a072b7527352635263b852a765b3a2b3))).map Grid.toRows)
private def box27029_7_gram65_run64 : Option (Grid 12) := box27029_7_gram65_run64Rows.map Grid.ofRows
private theorem box27029_7_gram65_run64_eq : (box27029_7_gram65_run32.bind (run row27029Orientation.signs 32 0x40a6a49660b4b0a4a694a6b3a4b364b3ba53a382a0726352605270328271b4a0321064a952a773b521b5ba75b275a6b365b3a2b3a3b2a372a072b7527352635263b852a765b3a2b3)) = box27029_7_gram65_run64 := by decide +kernel

private def box27029_7_gram65_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram65_run64.bind (run row27029Orientation.signs 4 0x40a6a49660b4b0a4))).map Grid.toRows)
private def box27029_7_gram65_run96 : Option (Grid 12) := box27029_7_gram65_run96Rows.map Grid.ofRows
private theorem box27029_7_gram65_run96_eq : (box27029_7_gram65_run64.bind (run row27029Orientation.signs 4 0x40a6a49660b4b0a4)) = box27029_7_gram65_run96 := by decide +kernel

private theorem box27029_7_gram65_run : box27029_7_gram64_left.bind (run row27029Orientation.signs 100 0x40a6a49660b4b0a4a694a6b3a4b364b3ba53a382a0726352605270328271b4a0321064a952a773b521b5ba75b275a6b365b3a2b3a3b2a372a072b7527352635263b852a765b3a2b3635270328671a4b0a3b02180a34063b873b571b561b5a3b465b3a072b75263528671a4b0a28063b861b565b382b3b253a0726352703286718271a280325063b861b521b5a0b465b382b3b253804365b26372a072703250b18671b451325063b8a28771b570b584b354b382b380b3b253b04350b18671b451b051b431b0313250) = box27029_7_gram65_run96 :=
  run_from_eq row27029Orientation.signs 32 68 0x40a6a49660b4b0a4a694a6b3a4b364b3ba53a382a0726352605270328271b4a0321064a952a773b521b5ba75b275a6b365b3a2b3a3b2a372a072b7527352635263b852a765b3a2b3635270328671a4b0a3b02180a34063b873b571b561b5a3b465b3a072b75263528671a4b0a28063b861b565b382b3b253a0726352703286718271a280325063b861b521b5a0b465b382b3b253804365b26372a072703250b18671b451325063b8a28771b570b584b354b382b380b3b253b04350b18671b451b051b431b0313250 box27029_7_gram65_run0_eq (run_from_eq row27029Orientation.signs 32 36 0x40a6a49660b4b0a4a694a6b3a4b364b3ba53a382a0726352605270328271b4a0321064a952a773b521b5ba75b275a6b365b3a2b3a3b2a372a072b7527352635263b852a765b3a2b3635270328671a4b0a3b02180a34063b873b571b561b5a3b465b3a072b75263528671a4b0a28063b861b565b382b3b253a0726352703286718271a280325063b8 box27029_7_gram65_run32_eq (run_from_eq row27029Orientation.signs 32 4 0x40a6a49660b4b0a4a694a6b3a4b364b3ba53a382a0726352605270328271b4a0321064a952a773b521b5ba75b275a6b365b3a2b3a3b2a372a072b7527352635263b852a765b3a2b3 box27029_7_gram65_run64_eq (box27029_7_gram65_run96_eq)))

def box27029_7_gram65 : Tree 12 := .close 100 0x40a6a49660b4b0a4a694a6b3a4b364b3ba53a382a0726352605270328271b4a0321064a952a773b521b5ba75b275a6b365b3a2b3a3b2a372a072b7527352635263b852a765b3a2b3635270328671a4b0a3b02180a34063b873b571b561b5a3b465b3a072b75263528671a4b0a28063b861b565b382b3b253a0726352703286718271a280325063b861b521b5a0b465b382b3b253804365b26372a072703250b18671b451325063b8a28771b570b584b354b382b380b3b253b04350b18671b451b051b431b0313250
private theorem box27029_7_gram65_checked : box27029_7_gram65.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram64_left = true :=
  Tree.checkToFrom_close_eq box27029_7_gram65_run (by decide +kernel)

private def box27029_7_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram64_right.bind (run row27029Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27029_7_gram66_run0 : Option (Grid 12) := box27029_7_gram66_run0Rows.map Grid.ofRows
private theorem box27029_7_gram66_run0_eq : (box27029_7_gram64_right.bind (run row27029Orientation.signs 1 0xb031)) = box27029_7_gram66_run0 := by decide +kernel

private theorem box27029_7_gram66_run : box27029_7_gram64_right.bind (run row27029Orientation.signs 1 0xb031) = box27029_7_gram66_run0 :=
  box27029_7_gram66_run0_eq

def box27029_7_gram66 : Tree 12 := .close 1 0xb031
private theorem box27029_7_gram66_checked : box27029_7_gram66.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram64_right = true :=
  Tree.checkToFrom_close_eq box27029_7_gram66_run (by decide +kernel)

def box27029_7_gram64 : Tree 12 := .split 10 0xa051504161b554b354b0b430a3b873b5b043b431 1 11 (184743634508695) box27029_7_gram65 box27029_7_gram66
private theorem box27029_7_gram64_checked : box27029_7_gram64.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram62_right = true :=
  Tree.checkToFrom_split_eq box27029_7_gram64_run box27029_7_gram64_left_eq box27029_7_gram64_right_eq box27029_7_gram65_checked box27029_7_gram66_checked

def box27029_7_gram62 : Tree 12 := .split 4 0x76b5b275b781b051 3 11 (-45324678199669) box27029_7_gram63 box27029_7_gram64
theorem box27029_7_gram62_checked : box27029_7_gram62.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram36_right = true :=
  Tree.checkToFrom_split_eq box27029_7_gram62_run box27029_7_gram62_left_eq box27029_7_gram62_right_eq box27029_7_gram63_checked box27029_7_gram64_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
