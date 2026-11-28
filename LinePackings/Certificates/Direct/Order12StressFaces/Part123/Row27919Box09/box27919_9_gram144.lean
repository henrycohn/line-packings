module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box09.Bounds

/-! # Gram checks for row 27919 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_9_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram0_right.bind (run row27919Orientation.signs 7 0x3210213032102130321032759753))).map Grid.toRows)
private def box27919_9_gram144_run0 : Option (Grid 12) := box27919_9_gram144_run0Rows.map Grid.ofRows
private theorem box27919_9_gram144_run0_eq : (box27919_9_gram0_right.bind (run row27919Orientation.signs 7 0x3210213032102130321032759753)) = box27919_9_gram144_run0 := by decide +kernel

private theorem box27919_9_gram144_run : box27919_9_gram0_right.bind (run row27919Orientation.signs 7 0x3210213032102130321032759753) = box27919_9_gram144_run0 :=
  box27919_9_gram144_run0_eq

private def box27919_9_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram144_run0 0 0 1 7 (-75368897809333) false).map Grid.toRows)
private def box27919_9_gram144_left : Option (Grid 12) := box27919_9_gram144_leftRows.map Grid.ofRows
private theorem box27919_9_gram144_left_eq : splitChild? row27919Orientation.signs box27919_9_gram144_run0 0 0 1 7 (-75368897809333) false = box27919_9_gram144_left := by decide +kernel

private def box27919_9_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram144_run0 0 0 1 7 (-75368897809333) true).map Grid.toRows)
private def box27919_9_gram144_right : Option (Grid 12) := box27919_9_gram144_rightRows.map Grid.ofRows
private theorem box27919_9_gram144_right_eq : splitChild? row27919Orientation.signs box27919_9_gram144_run0 0 0 1 7 (-75368897809333) true = box27919_9_gram144_right := by decide +kernel

private def box27919_9_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram144_left.bind (run row27919Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27919_9_gram145_run0 : Option (Grid 12) := box27919_9_gram145_run0Rows.map Grid.ofRows
private theorem box27919_9_gram145_run0_eq : (box27919_9_gram144_left.bind (run row27919Orientation.signs 2 0x31203271)) = box27919_9_gram145_run0 := by decide +kernel

private theorem box27919_9_gram145_run : box27919_9_gram144_left.bind (run row27919Orientation.signs 2 0x31203271) = box27919_9_gram145_run0 :=
  box27919_9_gram145_run0_eq

def box27919_9_gram145 : Tree 12 := .close 2 0x31203271
private theorem box27919_9_gram145_checked : box27919_9_gram145.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram144_left = true :=
  Tree.checkToFrom_close_eq box27919_9_gram145_run (by decide +kernel)

private def box27919_9_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram144_right.bind (run row27919Orientation.signs 32 0xb397b387b7957395b78397839573975373b8b3975397b3877395b78397839573b753b3977395b78397839573b7539753b398b39753977395978398739573b7539753b3975397739597839573b753539773959783975353977395978397535397739597837395978373523271987571549783985373525471854171545471))).map Grid.toRows)
private def box27919_9_gram146_run0 : Option (Grid 12) := box27919_9_gram146_run0Rows.map Grid.ofRows
private theorem box27919_9_gram146_run0_eq : (box27919_9_gram144_right.bind (run row27919Orientation.signs 32 0xb397b387b7957395b78397839573975373b8b3975397b3877395b78397839573b753b3977395b78397839573b7539753b398b39753977395978398739573b7539753b3975397739597839573b753539773959783975353977395978397535397739597837395978373523271987571549783985373525471854171545471)) = box27919_9_gram146_run0 := by decide +kernel

private def box27919_9_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram146_run0.bind (run row27919Orientation.signs 31 0xb397b387b7957395b78397839573975373b8b3975397b3877395b78397839573b753b3977395b78397839573b7539753b398b39753977395978398739573))).map Grid.toRows)
private def box27919_9_gram146_run32 : Option (Grid 12) := box27919_9_gram146_run32Rows.map Grid.ofRows
private theorem box27919_9_gram146_run32_eq : (box27919_9_gram146_run0.bind (run row27919Orientation.signs 31 0xb397b387b7957395b78397839573975373b8b3975397b3877395b78397839573b753b3977395b78397839573b7539753b398b39753977395978398739573)) = box27919_9_gram146_run32 := by decide +kernel

private theorem box27919_9_gram146_run : box27919_9_gram144_right.bind (run row27919Orientation.signs 63 0xb397b387b7957395b78397839573975373b8b3975397b3877395b78397839573b753b3977395b78397839573b7539753b398b39753977395978398739573b7539753b3975397739597839573b753539773959783975353977395978397535397739597837395978373523271987571549783985373525471854171545471) = box27919_9_gram146_run32 :=
  run_from_eq row27919Orientation.signs 32 31 0xb397b387b7957395b78397839573975373b8b3975397b3877395b78397839573b753b3977395b78397839573b7539753b398b39753977395978398739573b7539753b3975397739597839573b753539773959783975353977395978397535397739597837395978373523271987571549783985373525471854171545471 box27919_9_gram146_run0_eq (box27919_9_gram146_run32_eq)

def box27919_9_gram146 : Tree 12 := .close 63 0xb397b387b7957395b78397839573975373b8b3975397b3877395b78397839573b753b3977395b78397839573b7539753b398b39753977395978398739573b7539753b3975397739597839573b753539773959783975353977395978397535397739597837395978373523271987571549783985373525471854171545471
private theorem box27919_9_gram146_checked : box27919_9_gram146.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram144_right = true :=
  Tree.checkToFrom_close_eq box27919_9_gram146_run (by decide +kernel)

def box27919_9_gram144 : Tree 12 := .split 7 0x3210213032102130321032759753 1 7 (-75368897809333) box27919_9_gram145 box27919_9_gram146
theorem box27919_9_gram144_checked : box27919_9_gram144.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box27919_9_gram144_run box27919_9_gram144_left_eq box27919_9_gram144_right_eq box27919_9_gram145_checked box27919_9_gram146_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
