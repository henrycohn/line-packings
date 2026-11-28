module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box09.Bounds

/-! # Gram checks for row 27029 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27029_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram44_left.bind (run row27029Orientation.signs 4 0xa175a1b571b5b051))).map Grid.toRows)
private def box27029_9_gram45_run0 : Option (Grid 12) := box27029_9_gram45_run0Rows.map Grid.ofRows
private theorem box27029_9_gram45_run0_eq : (box27029_9_gram44_left.bind (run row27029Orientation.signs 4 0xa175a1b571b5b051)) = box27029_9_gram45_run0 := by decide +kernel

private theorem box27029_9_gram45_run : box27029_9_gram44_left.bind (run row27029Orientation.signs 4 0xa175a1b571b5b051) = box27029_9_gram45_run0 :=
  box27029_9_gram45_run0_eq

private def box27029_9_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram45_run0 0 0 3 11 (-50084943820646) false).map Grid.toRows)
private def box27029_9_gram45_left : Option (Grid 12) := box27029_9_gram45_leftRows.map Grid.ofRows
private theorem box27029_9_gram45_left_eq : splitChild? row27029Orientation.signs box27029_9_gram45_run0 0 0 3 11 (-50084943820646) false = box27029_9_gram45_left := by decide +kernel

private def box27029_9_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram45_run0 0 0 3 11 (-50084943820646) true).map Grid.toRows)
private def box27029_9_gram45_right : Option (Grid 12) := box27029_9_gram45_rightRows.map Grid.ofRows
private theorem box27029_9_gram45_right_eq : splitChild? row27029Orientation.signs box27029_9_gram45_run0 0 0 3 11 (-50084943820646) true = box27029_9_gram45_right := by decide +kernel

private def box27029_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram45_left.bind (run row27029Orientation.signs 4 0xa053a3b873b8a3b5))).map Grid.toRows)
private def box27029_9_gram46_run0 : Option (Grid 12) := box27029_9_gram46_run0Rows.map Grid.ofRows
private theorem box27029_9_gram46_run0_eq : (box27029_9_gram45_left.bind (run row27029Orientation.signs 4 0xa053a3b873b8a3b5)) = box27029_9_gram46_run0 := by decide +kernel

private theorem box27029_9_gram46_run : box27029_9_gram45_left.bind (run row27029Orientation.signs 4 0xa053a3b873b8a3b5) = box27029_9_gram46_run0 :=
  box27029_9_gram46_run0_eq

private def box27029_9_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram46_run0 0 0 1 11 (142815624531952) false).map Grid.toRows)
private def box27029_9_gram46_left : Option (Grid 12) := box27029_9_gram46_leftRows.map Grid.ofRows
private theorem box27029_9_gram46_left_eq : splitChild? row27029Orientation.signs box27029_9_gram46_run0 0 0 1 11 (142815624531952) false = box27029_9_gram46_left := by decide +kernel

private def box27029_9_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram46_run0 0 0 1 11 (142815624531952) true).map Grid.toRows)
private def box27029_9_gram46_right : Option (Grid 12) := box27029_9_gram46_rightRows.map Grid.ofRows
private theorem box27029_9_gram46_right_eq : splitChild? row27029Orientation.signs box27029_9_gram46_run0 0 0 1 11 (142815624531952) true = box27029_9_gram46_right := by decide +kernel

private def box27029_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram46_left.bind (run row27029Orientation.signs 1 0xa051))).map Grid.toRows)
private def box27029_9_gram47_run0 : Option (Grid 12) := box27029_9_gram47_run0Rows.map Grid.ofRows
private theorem box27029_9_gram47_run0_eq : (box27029_9_gram46_left.bind (run row27029Orientation.signs 1 0xa051)) = box27029_9_gram47_run0 := by decide +kernel

private theorem box27029_9_gram47_run : box27029_9_gram46_left.bind (run row27029Orientation.signs 1 0xa051) = box27029_9_gram47_run0 :=
  box27029_9_gram47_run0_eq

private def box27029_9_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram47_run0 0 0 3 11 (-63468712300012) false).map Grid.toRows)
private def box27029_9_gram47_left : Option (Grid 12) := box27029_9_gram47_leftRows.map Grid.ofRows
private theorem box27029_9_gram47_left_eq : splitChild? row27029Orientation.signs box27029_9_gram47_run0 0 0 3 11 (-63468712300012) false = box27029_9_gram47_left := by decide +kernel

private def box27029_9_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram47_run0 0 0 3 11 (-63468712300012) true).map Grid.toRows)
private def box27029_9_gram47_right : Option (Grid 12) := box27029_9_gram47_rightRows.map Grid.ofRows
private theorem box27029_9_gram47_right_eq : splitChild? row27029Orientation.signs box27029_9_gram47_run0 0 0 3 11 (-63468712300012) true = box27029_9_gram47_right := by decide +kernel

private def box27029_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram47_left.bind (run row27029Orientation.signs 12 0xa4b3a153a341a153a4b3b451541050b1a4b0a3b8b043b431))).map Grid.toRows)
private def box27029_9_gram48_run0 : Option (Grid 12) := box27029_9_gram48_run0Rows.map Grid.ofRows
private theorem box27029_9_gram48_run0_eq : (box27029_9_gram47_left.bind (run row27029Orientation.signs 12 0xa4b3a153a341a153a4b3b451541050b1a4b0a3b8b043b431)) = box27029_9_gram48_run0 := by decide +kernel

private theorem box27029_9_gram48_run : box27029_9_gram47_left.bind (run row27029Orientation.signs 12 0xa4b3a153a341a153a4b3b451541050b1a4b0a3b8b043b431) = box27029_9_gram48_run0 :=
  box27029_9_gram48_run0_eq

private def box27029_9_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram48_run0 0 0 1 11 (132037854919304) false).map Grid.toRows)
private def box27029_9_gram48_left : Option (Grid 12) := box27029_9_gram48_leftRows.map Grid.ofRows
private theorem box27029_9_gram48_left_eq : splitChild? row27029Orientation.signs box27029_9_gram48_run0 0 0 1 11 (132037854919304) false = box27029_9_gram48_left := by decide +kernel

private def box27029_9_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram48_run0 0 0 1 11 (132037854919304) true).map Grid.toRows)
private def box27029_9_gram48_right : Option (Grid 12) := box27029_9_gram48_rightRows.map Grid.ofRows
private theorem box27029_9_gram48_right_eq : splitChild? row27029Orientation.signs box27029_9_gram48_run0 0 0 1 11 (132037854919304) true = box27029_9_gram48_right := by decide +kernel

private def box27029_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram48_left.bind (run row27029Orientation.signs 9 0xba83ba43b451a3b4a4b354b3b451a341b431))).map Grid.toRows)
private def box27029_9_gram49_run0 : Option (Grid 12) := box27029_9_gram49_run0Rows.map Grid.ofRows
private theorem box27029_9_gram49_run0_eq : (box27029_9_gram48_left.bind (run row27029Orientation.signs 9 0xba83ba43b451a3b4a4b354b3b451a341b431)) = box27029_9_gram49_run0 := by decide +kernel

private theorem box27029_9_gram49_run : box27029_9_gram48_left.bind (run row27029Orientation.signs 9 0xba83ba43b451a3b4a4b354b3b451a341b431) = box27029_9_gram49_run0 :=
  box27029_9_gram49_run0_eq

def box27029_9_gram49 : Tree 12 := .close 9 0xba83ba43b451a3b4a4b354b3b451a341b431
private theorem box27029_9_gram49_checked : box27029_9_gram49.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram48_left = true :=
  Tree.checkToFrom_close_eq box27029_9_gram49_run (by decide +kernel)

private def box27029_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram48_right.bind (run row27029Orientation.signs 6 0xba43b45154b0a3b4a4b3b431))).map Grid.toRows)
private def box27029_9_gram50_run0 : Option (Grid 12) := box27029_9_gram50_run0Rows.map Grid.ofRows
private theorem box27029_9_gram50_run0_eq : (box27029_9_gram48_right.bind (run row27029Orientation.signs 6 0xba43b45154b0a3b4a4b3b431)) = box27029_9_gram50_run0 := by decide +kernel

private theorem box27029_9_gram50_run : box27029_9_gram48_right.bind (run row27029Orientation.signs 6 0xba43b45154b0a3b4a4b3b431) = box27029_9_gram50_run0 :=
  box27029_9_gram50_run0_eq

def box27029_9_gram50 : Tree 12 := .close 6 0xba43b45154b0a3b4a4b3b431
private theorem box27029_9_gram50_checked : box27029_9_gram50.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram48_right = true :=
  Tree.checkToFrom_close_eq box27029_9_gram50_run (by decide +kernel)

def box27029_9_gram48 : Tree 12 := .split 12 0xa4b3a153a341a153a4b3b451541050b1a4b0a3b8b043b431 1 11 (132037854919304) box27029_9_gram49 box27029_9_gram50
private theorem box27029_9_gram48_checked : box27029_9_gram48.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram47_left = true :=
  Tree.checkToFrom_split_eq box27029_9_gram48_run box27029_9_gram48_left_eq box27029_9_gram48_right_eq box27029_9_gram49_checked box27029_9_gram50_checked

private def box27029_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram47_right.bind (run row27029Orientation.signs 11 0xb451541050b1b05350b1b05350b1b05350b1b043b431))).map Grid.toRows)
private def box27029_9_gram51_run0 : Option (Grid 12) := box27029_9_gram51_run0Rows.map Grid.ofRows
private theorem box27029_9_gram51_run0_eq : (box27029_9_gram47_right.bind (run row27029Orientation.signs 11 0xb451541050b1b05350b1b05350b1b05350b1b043b431)) = box27029_9_gram51_run0 := by decide +kernel

private theorem box27029_9_gram51_run : box27029_9_gram47_right.bind (run row27029Orientation.signs 11 0xb451541050b1b05350b1b05350b1b05350b1b043b431) = box27029_9_gram51_run0 :=
  box27029_9_gram51_run0_eq

private def box27029_9_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram51_run0 0 0 1 11 (132037854919304) false).map Grid.toRows)
private def box27029_9_gram51_left : Option (Grid 12) := box27029_9_gram51_leftRows.map Grid.ofRows
private theorem box27029_9_gram51_left_eq : splitChild? row27029Orientation.signs box27029_9_gram51_run0 0 0 1 11 (132037854919304) false = box27029_9_gram51_left := by decide +kernel

private def box27029_9_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram51_run0 0 0 1 11 (132037854919304) true).map Grid.toRows)
private def box27029_9_gram51_right : Option (Grid 12) := box27029_9_gram51_rightRows.map Grid.ofRows
private theorem box27029_9_gram51_right_eq : splitChild? row27029Orientation.signs box27029_9_gram51_run0 0 0 1 11 (132037854919304) true = box27029_9_gram51_right := by decide +kernel

private def box27029_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram51_left.bind (run row27029Orientation.signs 32 0x30949354905454b39543906293529542925153415041423195a0b4a054a0218032509340541042a932a882a752a792b690b6a3b4a0b460b491a490a4a8b3a4b3a1b3b9a3b0a380a350a38273b253a2539253a053a143a0438043a072935270b1827193419041704174ba64a9a3b852a7a1b571b5ba75a3b495a491a4a8b3a6b3a4b374b3a1b3b783ba53a253637273a5a3b463b476b1a34161b03250541064a9a4b8a1b584b354b153b150b1b431b031))).map Grid.toRows)
private def box27029_9_gram52_run0 : Option (Grid 12) := box27029_9_gram52_run0Rows.map Grid.ofRows
private theorem box27029_9_gram52_run0_eq : (box27029_9_gram51_left.bind (run row27029Orientation.signs 32 0x30949354905454b39543906293529542925153415041423195a0b4a054a0218032509340541042a932a882a752a792b690b6a3b4a0b460b491a490a4a8b3a4b3a1b3b9a3b0a380a350a38273b253a2539253a053a143a0438043a072935270b1827193419041704174ba64a9a3b852a7a1b571b5ba75a3b495a491a4a8b3a6b3a4b374b3a1b3b783ba53a253637273a5a3b463b476b1a34161b03250541064a9a4b8a1b584b354b153b150b1b431b031)) = box27029_9_gram52_run0 := by decide +kernel

private def box27029_9_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram52_run0.bind (run row27029Orientation.signs 32 0x30949354905454b39543906293529542925153415041423195a0b4a054a0218032509340541042a932a882a752a792b690b6a3b4a0b460b491a490a4a8b3a4b3a1b3b9a3b0a380a350a38273b253a2539253a053a143a0438043a072935270b1827193419041704174ba64a9a3b852a7))).map Grid.toRows)
private def box27029_9_gram52_run32 : Option (Grid 12) := box27029_9_gram52_run32Rows.map Grid.ofRows
private theorem box27029_9_gram52_run32_eq : (box27029_9_gram52_run0.bind (run row27029Orientation.signs 32 0x30949354905454b39543906293529542925153415041423195a0b4a054a0218032509340541042a932a882a752a792b690b6a3b4a0b460b491a490a4a8b3a4b3a1b3b9a3b0a380a350a38273b253a2539253a053a143a0438043a072935270b1827193419041704174ba64a9a3b852a7)) = box27029_9_gram52_run32 := by decide +kernel

private def box27029_9_gram52_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram52_run32.bind (run row27029Orientation.signs 24 0x30949354905454b39543906293529542925153415041423195a0b4a054a0218032509340541042a932a882a752a792b6))).map Grid.toRows)
private def box27029_9_gram52_run64 : Option (Grid 12) := box27029_9_gram52_run64Rows.map Grid.ofRows
private theorem box27029_9_gram52_run64_eq : (box27029_9_gram52_run32.bind (run row27029Orientation.signs 24 0x30949354905454b39543906293529542925153415041423195a0b4a054a0218032509340541042a932a882a752a792b6)) = box27029_9_gram52_run64 := by decide +kernel

private theorem box27029_9_gram52_run : box27029_9_gram51_left.bind (run row27029Orientation.signs 88 0x30949354905454b39543906293529542925153415041423195a0b4a054a0218032509340541042a932a882a752a792b690b6a3b4a0b460b491a490a4a8b3a4b3a1b3b9a3b0a380a350a38273b253a2539253a053a143a0438043a072935270b1827193419041704174ba64a9a3b852a7a1b571b5ba75a3b495a491a4a8b3a6b3a4b374b3a1b3b783ba53a253637273a5a3b463b476b1a34161b03250541064a9a4b8a1b584b354b153b150b1b431b031) = box27029_9_gram52_run64 :=
  run_from_eq row27029Orientation.signs 32 56 0x30949354905454b39543906293529542925153415041423195a0b4a054a0218032509340541042a932a882a752a792b690b6a3b4a0b460b491a490a4a8b3a4b3a1b3b9a3b0a380a350a38273b253a2539253a053a143a0438043a072935270b1827193419041704174ba64a9a3b852a7a1b571b5ba75a3b495a491a4a8b3a6b3a4b374b3a1b3b783ba53a253637273a5a3b463b476b1a34161b03250541064a9a4b8a1b584b354b153b150b1b431b031 box27029_9_gram52_run0_eq (run_from_eq row27029Orientation.signs 32 24 0x30949354905454b39543906293529542925153415041423195a0b4a054a0218032509340541042a932a882a752a792b690b6a3b4a0b460b491a490a4a8b3a4b3a1b3b9a3b0a380a350a38273b253a2539253a053a143a0438043a072935270b1827193419041704174ba64a9a3b852a7 box27029_9_gram52_run32_eq (box27029_9_gram52_run64_eq))

def box27029_9_gram52 : Tree 12 := .close 88 0x30949354905454b39543906293529542925153415041423195a0b4a054a0218032509340541042a932a882a752a792b690b6a3b4a0b460b491a490a4a8b3a4b3a1b3b9a3b0a380a350a38273b253a2539253a053a143a0438043a072935270b1827193419041704174ba64a9a3b852a7a1b571b5ba75a3b495a491a4a8b3a6b3a4b374b3a1b3b783ba53a253637273a5a3b463b476b1a34161b03250541064a9a4b8a1b584b354b153b150b1b431b031
private theorem box27029_9_gram52_checked : box27029_9_gram52.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram51_left = true :=
  Tree.checkToFrom_close_eq box27029_9_gram52_run (by decide +kernel)

private def box27029_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram51_right.bind (run row27029Orientation.signs 32 0xba87b7a5ba43b47174baa3b8b7a8ba75a8b3a4b3ba83b78374a573a5a3b4a4b3b451a3417431541074b8a175a4b384b350b1b451a4b0541073b871b5b05350b1b781b431b031))).map Grid.toRows)
private def box27029_9_gram53_run0 : Option (Grid 12) := box27029_9_gram53_run0Rows.map Grid.ofRows
private theorem box27029_9_gram53_run0_eq : (box27029_9_gram51_right.bind (run row27029Orientation.signs 32 0xba87b7a5ba43b47174baa3b8b7a8ba75a8b3a4b3ba83b78374a573a5a3b4a4b3b451a3417431541074b8a175a4b384b350b1b451a4b0541073b871b5b05350b1b781b431b031)) = box27029_9_gram53_run0 := by decide +kernel

private def box27029_9_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram53_run0.bind (run row27029Orientation.signs 3 0xba87b7a5ba43))).map Grid.toRows)
private def box27029_9_gram53_run32 : Option (Grid 12) := box27029_9_gram53_run32Rows.map Grid.ofRows
private theorem box27029_9_gram53_run32_eq : (box27029_9_gram53_run0.bind (run row27029Orientation.signs 3 0xba87b7a5ba43)) = box27029_9_gram53_run32 := by decide +kernel

private theorem box27029_9_gram53_run : box27029_9_gram51_right.bind (run row27029Orientation.signs 35 0xba87b7a5ba43b47174baa3b8b7a8ba75a8b3a4b3ba83b78374a573a5a3b4a4b3b451a3417431541074b8a175a4b384b350b1b451a4b0541073b871b5b05350b1b781b431b031) = box27029_9_gram53_run32 :=
  run_from_eq row27029Orientation.signs 32 3 0xba87b7a5ba43b47174baa3b8b7a8ba75a8b3a4b3ba83b78374a573a5a3b4a4b3b451a3417431541074b8a175a4b384b350b1b451a4b0541073b871b5b05350b1b781b431b031 box27029_9_gram53_run0_eq (box27029_9_gram53_run32_eq)

def box27029_9_gram53 : Tree 12 := .close 35 0xba87b7a5ba43b47174baa3b8b7a8ba75a8b3a4b3ba83b78374a573a5a3b4a4b3b451a3417431541074b8a175a4b384b350b1b451a4b0541073b871b5b05350b1b781b431b031
private theorem box27029_9_gram53_checked : box27029_9_gram53.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram51_right = true :=
  Tree.checkToFrom_close_eq box27029_9_gram53_run (by decide +kernel)

def box27029_9_gram51 : Tree 12 := .split 11 0xb451541050b1b05350b1b05350b1b05350b1b043b431 1 11 (132037854919304) box27029_9_gram52 box27029_9_gram53
private theorem box27029_9_gram51_checked : box27029_9_gram51.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram47_right = true :=
  Tree.checkToFrom_split_eq box27029_9_gram51_run box27029_9_gram51_left_eq box27029_9_gram51_right_eq box27029_9_gram52_checked box27029_9_gram53_checked

def box27029_9_gram47 : Tree 12 := .split 1 0xa051 3 11 (-63468712300012) box27029_9_gram48 box27029_9_gram51
private theorem box27029_9_gram47_checked : box27029_9_gram47.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram46_left = true :=
  Tree.checkToFrom_split_eq box27029_9_gram47_run box27029_9_gram47_left_eq box27029_9_gram47_right_eq box27029_9_gram48_checked box27029_9_gram51_checked

private def box27029_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram46_right.bind (run row27029Orientation.signs 27 0xba43b4a0a3b8ba75b783a072703173a5a3b4a4b3a253a3503250a0b450b1b451a051a4b054b073b871b5b04350b1b781b051b431b031))).map Grid.toRows)
private def box27029_9_gram54_run0 : Option (Grid 12) := box27029_9_gram54_run0Rows.map Grid.ofRows
private theorem box27029_9_gram54_run0_eq : (box27029_9_gram46_right.bind (run row27029Orientation.signs 27 0xba43b4a0a3b8ba75b783a072703173a5a3b4a4b3a253a3503250a0b450b1b451a051a4b054b073b871b5b04350b1b781b051b431b031)) = box27029_9_gram54_run0 := by decide +kernel

private theorem box27029_9_gram54_run : box27029_9_gram46_right.bind (run row27029Orientation.signs 27 0xba43b4a0a3b8ba75b783a072703173a5a3b4a4b3a253a3503250a0b450b1b451a051a4b054b073b871b5b04350b1b781b051b431b031) = box27029_9_gram54_run0 :=
  box27029_9_gram54_run0_eq

def box27029_9_gram54 : Tree 12 := .close 27 0xba43b4a0a3b8ba75b783a072703173a5a3b4a4b3a253a3503250a0b450b1b451a051a4b054b073b871b5b04350b1b781b051b431b031
private theorem box27029_9_gram54_checked : box27029_9_gram54.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram46_right = true :=
  Tree.checkToFrom_close_eq box27029_9_gram54_run (by decide +kernel)

def box27029_9_gram46 : Tree 12 := .split 4 0xa053a3b873b8a3b5 1 11 (142815624531952) box27029_9_gram47 box27029_9_gram54
private theorem box27029_9_gram46_checked : box27029_9_gram46.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram45_left = true :=
  Tree.checkToFrom_split_eq box27029_9_gram46_run box27029_9_gram46_left_eq box27029_9_gram46_right_eq box27029_9_gram47_checked box27029_9_gram54_checked

private theorem box27029_9_gram55_run : box27029_9_gram45_right.bind (run row27029Orientation.signs 0 0x0) = box27029_9_gram45_right :=
  run_from_zero row27029Orientation.signs 0 box27029_9_gram45_right

private def box27029_9_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram45_right 0 0 1 11 (142815624531952) false).map Grid.toRows)
private def box27029_9_gram55_left : Option (Grid 12) := box27029_9_gram55_leftRows.map Grid.ofRows
private theorem box27029_9_gram55_left_eq : splitChild? row27029Orientation.signs box27029_9_gram45_right 0 0 1 11 (142815624531952) false = box27029_9_gram55_left := by decide +kernel

private def box27029_9_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram45_right 0 0 1 11 (142815624531952) true).map Grid.toRows)
private def box27029_9_gram55_right : Option (Grid 12) := box27029_9_gram55_rightRows.map Grid.ofRows
private theorem box27029_9_gram55_right_eq : splitChild? row27029Orientation.signs box27029_9_gram45_right 0 0 1 11 (142815624531952) true = box27029_9_gram55_right := by decide +kernel

private def box27029_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram55_left.bind (run row27029Orientation.signs 7 0xb4104210b031b05350b1b451b031))).map Grid.toRows)
private def box27029_9_gram56_run0 : Option (Grid 12) := box27029_9_gram56_run0Rows.map Grid.ofRows
private theorem box27029_9_gram56_run0_eq : (box27029_9_gram55_left.bind (run row27029Orientation.signs 7 0xb4104210b031b05350b1b451b031)) = box27029_9_gram56_run0 := by decide +kernel

private theorem box27029_9_gram56_run : box27029_9_gram55_left.bind (run row27029Orientation.signs 7 0xb4104210b031b05350b1b451b031) = box27029_9_gram56_run0 :=
  box27029_9_gram56_run0_eq

private def box27029_9_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram56_run0 0 0 3 11 (-36701175341280) false).map Grid.toRows)
private def box27029_9_gram56_left : Option (Grid 12) := box27029_9_gram56_leftRows.map Grid.ofRows
private theorem box27029_9_gram56_left_eq : splitChild? row27029Orientation.signs box27029_9_gram56_run0 0 0 3 11 (-36701175341280) false = box27029_9_gram56_left := by decide +kernel

private def box27029_9_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram56_run0 0 0 3 11 (-36701175341280) true).map Grid.toRows)
private def box27029_9_gram56_right : Option (Grid 12) := box27029_9_gram56_rightRows.map Grid.ofRows
private theorem box27029_9_gram56_right_eq : splitChild? row27029Orientation.signs box27029_9_gram56_run0 0 0 3 11 (-36701175341280) true = box27029_9_gram56_right := by decide +kernel

private def box27029_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram56_left.bind (run row27029Orientation.signs 1 0xa3b8))).map Grid.toRows)
private def box27029_9_gram57_run0 : Option (Grid 12) := box27029_9_gram57_run0Rows.map Grid.ofRows
private theorem box27029_9_gram57_run0_eq : (box27029_9_gram56_left.bind (run row27029Orientation.signs 1 0xa3b8)) = box27029_9_gram57_run0 := by decide +kernel

private theorem box27029_9_gram57_run : box27029_9_gram56_left.bind (run row27029Orientation.signs 1 0xa3b8) = box27029_9_gram57_run0 :=
  box27029_9_gram57_run0_eq

private def box27029_9_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram57_run0 0 0 1 11 (132037854919304) false).map Grid.toRows)
private def box27029_9_gram57_left : Option (Grid 12) := box27029_9_gram57_leftRows.map Grid.ofRows
private theorem box27029_9_gram57_left_eq : splitChild? row27029Orientation.signs box27029_9_gram57_run0 0 0 1 11 (132037854919304) false = box27029_9_gram57_left := by decide +kernel

private def box27029_9_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram57_run0 0 0 1 11 (132037854919304) true).map Grid.toRows)
private def box27029_9_gram57_right : Option (Grid 12) := box27029_9_gram57_rightRows.map Grid.ofRows
private theorem box27029_9_gram57_right_eq : splitChild? row27029Orientation.signs box27029_9_gram57_run0 0 0 1 11 (132037854919304) true = box27029_9_gram57_right := by decide +kernel

private def box27029_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram57_left.bind (run row27029Orientation.signs 32 0x42b664a9a6b3b253637242317621321073a5a3b463b4218064a9a4b8a3b5ba7576b1b781827161b0218082b381b3b25381438043325084b353b150b1b431b0313210))).map Grid.toRows)
private def box27029_9_gram58_run0 : Option (Grid 12) := box27029_9_gram58_run0Rows.map Grid.ofRows
private theorem box27029_9_gram58_run0_eq : (box27029_9_gram57_left.bind (run row27029Orientation.signs 32 0x42b664a9a6b3b253637242317621321073a5a3b463b4218064a9a4b8a3b5ba7576b1b781827161b0218082b381b3b25381438043325084b353b150b1b431b0313210)) = box27029_9_gram58_run0 := by decide +kernel

private def box27029_9_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram58_run0.bind (run row27029Orientation.signs 1 0x42b6))).map Grid.toRows)
private def box27029_9_gram58_run32 : Option (Grid 12) := box27029_9_gram58_run32Rows.map Grid.ofRows
private theorem box27029_9_gram58_run32_eq : (box27029_9_gram58_run0.bind (run row27029Orientation.signs 1 0x42b6)) = box27029_9_gram58_run32 := by decide +kernel

private theorem box27029_9_gram58_run : box27029_9_gram57_left.bind (run row27029Orientation.signs 33 0x42b664a9a6b3b253637242317621321073a5a3b463b4218064a9a4b8a3b5ba7576b1b781827161b0218082b381b3b25381438043325084b353b150b1b431b0313210) = box27029_9_gram58_run32 :=
  run_from_eq row27029Orientation.signs 32 1 0x42b664a9a6b3b253637242317621321073a5a3b463b4218064a9a4b8a3b5ba7576b1b781827161b0218082b381b3b25381438043325084b353b150b1b431b0313210 box27029_9_gram58_run0_eq (box27029_9_gram58_run32_eq)

def box27029_9_gram58 : Tree 12 := .close 33 0x42b664a9a6b3b253637242317621321073a5a3b463b4218064a9a4b8a3b5ba7576b1b781827161b0218082b381b3b25381438043325084b353b150b1b431b0313210
private theorem box27029_9_gram58_checked : box27029_9_gram58.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram57_left = true :=
  Tree.checkToFrom_close_eq box27029_9_gram58_run (by decide +kernel)

private def box27029_9_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram57_right.bind (run row27029Orientation.signs 32 0x73a5ba75a3b4a172a3b1b7212180a17282712180ba758271b7212180827121808271218063b8a28376b165b18671827161b02180a175a3b482b3b253814380433250a4b871b561b584b353b150b1b781b431b031))).map Grid.toRows)
private def box27029_9_gram59_run0 : Option (Grid 12) := box27029_9_gram59_run0Rows.map Grid.ofRows
private theorem box27029_9_gram59_run0_eq : (box27029_9_gram57_right.bind (run row27029Orientation.signs 32 0x73a5ba75a3b4a172a3b1b7212180a17282712180ba758271b7212180827121808271218063b8a28376b165b18671827161b02180a175a3b482b3b253814380433250a4b871b561b584b353b150b1b781b431b031)) = box27029_9_gram59_run0 := by decide +kernel

private def box27029_9_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram59_run0.bind (run row27029Orientation.signs 10 0x73a5ba75a3b4a172a3b1b7212180a17282712180))).map Grid.toRows)
private def box27029_9_gram59_run32 : Option (Grid 12) := box27029_9_gram59_run32Rows.map Grid.ofRows
private theorem box27029_9_gram59_run32_eq : (box27029_9_gram59_run0.bind (run row27029Orientation.signs 10 0x73a5ba75a3b4a172a3b1b7212180a17282712180)) = box27029_9_gram59_run32 := by decide +kernel

private theorem box27029_9_gram59_run : box27029_9_gram57_right.bind (run row27029Orientation.signs 42 0x73a5ba75a3b4a172a3b1b7212180a17282712180ba758271b7212180827121808271218063b8a28376b165b18671827161b02180a175a3b482b3b253814380433250a4b871b561b584b353b150b1b781b431b031) = box27029_9_gram59_run32 :=
  run_from_eq row27029Orientation.signs 32 10 0x73a5ba75a3b4a172a3b1b7212180a17282712180ba758271b7212180827121808271218063b8a28376b165b18671827161b02180a175a3b482b3b253814380433250a4b871b561b584b353b150b1b781b431b031 box27029_9_gram59_run0_eq (box27029_9_gram59_run32_eq)

private def box27029_9_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram59_run32 0 0 3 11 (-43393059580963) false).map Grid.toRows)
private def box27029_9_gram59_left : Option (Grid 12) := box27029_9_gram59_leftRows.map Grid.ofRows
private theorem box27029_9_gram59_left_eq : splitChild? row27029Orientation.signs box27029_9_gram59_run32 0 0 3 11 (-43393059580963) false = box27029_9_gram59_left := by decide +kernel

private def box27029_9_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram59_run32 0 0 3 11 (-43393059580963) true).map Grid.toRows)
private def box27029_9_gram59_right : Option (Grid 12) := box27029_9_gram59_rightRows.map Grid.ofRows
private theorem box27029_9_gram59_right_eq : splitChild? row27029Orientation.signs box27029_9_gram59_run32 0 0 3 11 (-43393059580963) true = box27029_9_gram59_right := by decide +kernel

private def box27029_9_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram59_left.bind (run row27029Orientation.signs 28 0x642064a942b660b4a694a6b364b3b253a382a3726352605250b1325064a9a4b873b8a6b365b384b3b0436372a3b153b150b1b4314231b031))).map Grid.toRows)
private def box27029_9_gram60_run0 : Option (Grid 12) := box27029_9_gram60_run0Rows.map Grid.ofRows
private theorem box27029_9_gram60_run0_eq : (box27029_9_gram59_left.bind (run row27029Orientation.signs 28 0x642064a942b660b4a694a6b364b3b253a382a3726352605250b1325064a9a4b873b8a6b365b384b3b0436372a3b153b150b1b4314231b031)) = box27029_9_gram60_run0 := by decide +kernel

private theorem box27029_9_gram60_run : box27029_9_gram59_left.bind (run row27029Orientation.signs 28 0x642064a942b660b4a694a6b364b3b253a382a3726352605250b1325064a9a4b873b8a6b365b384b3b0436372a3b153b150b1b4314231b031) = box27029_9_gram60_run0 :=
  box27029_9_gram60_run0_eq

def box27029_9_gram60 : Tree 12 := .close 28 0x642064a942b660b4a694a6b364b3b253a382a3726352605250b1325064a9a4b873b8a6b365b384b3b0436372a3b153b150b1b4314231b031
private theorem box27029_9_gram60_checked : box27029_9_gram60.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram59_left = true :=
  Tree.checkToFrom_close_eq box27029_9_gram60_run (by decide +kernel)

private def box27029_9_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram59_right.bind (run row27029Orientation.signs 23 0xa496a694a6b3a4b364b3ba53a3826352a2718271218064a9a4b863b8a6b365b382b380b3b253b043637253b1b431))).map Grid.toRows)
private def box27029_9_gram61_run0 : Option (Grid 12) := box27029_9_gram61_run0Rows.map Grid.ofRows
private theorem box27029_9_gram61_run0_eq : (box27029_9_gram59_right.bind (run row27029Orientation.signs 23 0xa496a694a6b3a4b364b3ba53a3826352a2718271218064a9a4b863b8a6b365b382b380b3b253b043637253b1b431)) = box27029_9_gram61_run0 := by decide +kernel

private theorem box27029_9_gram61_run : box27029_9_gram59_right.bind (run row27029Orientation.signs 23 0xa496a694a6b3a4b364b3ba53a3826352a2718271218064a9a4b863b8a6b365b382b380b3b253b043637253b1b431) = box27029_9_gram61_run0 :=
  box27029_9_gram61_run0_eq

def box27029_9_gram61 : Tree 12 := .close 23 0xa496a694a6b3a4b364b3ba53a3826352a2718271218064a9a4b863b8a6b365b382b380b3b253b043637253b1b431
private theorem box27029_9_gram61_checked : box27029_9_gram61.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram59_right = true :=
  Tree.checkToFrom_close_eq box27029_9_gram61_run (by decide +kernel)

def box27029_9_gram59 : Tree 12 := .split 42 0x73a5ba75a3b4a172a3b1b7212180a17282712180ba758271b7212180827121808271218063b8a28376b165b18671827161b02180a175a3b482b3b253814380433250a4b871b561b584b353b150b1b781b431b031 3 11 (-43393059580963) box27029_9_gram60 box27029_9_gram61
private theorem box27029_9_gram59_checked : box27029_9_gram59.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram57_right = true :=
  Tree.checkToFrom_split_eq box27029_9_gram59_run box27029_9_gram59_left_eq box27029_9_gram59_right_eq box27029_9_gram60_checked box27029_9_gram61_checked

def box27029_9_gram57 : Tree 12 := .split 1 0xa3b8 1 11 (132037854919304) box27029_9_gram58 box27029_9_gram59
private theorem box27029_9_gram57_checked : box27029_9_gram57.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram56_left = true :=
  Tree.checkToFrom_split_eq box27029_9_gram57_run box27029_9_gram57_left_eq box27029_9_gram57_right_eq box27029_9_gram58_checked box27029_9_gram59_checked

private def box27029_9_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram56_right.bind (run row27029Orientation.signs 26 0x218082b3b2533210218082b3b2533210218082b3b2533210218063b882b38671321081438043a051a3b884b353b150b1b431b031))).map Grid.toRows)
private def box27029_9_gram62_run0 : Option (Grid 12) := box27029_9_gram62_run0Rows.map Grid.ofRows
private theorem box27029_9_gram62_run0_eq : (box27029_9_gram56_right.bind (run row27029Orientation.signs 26 0x218082b3b2533210218082b3b2533210218082b3b2533210218063b882b38671321081438043a051a3b884b353b150b1b431b031)) = box27029_9_gram62_run0 := by decide +kernel

private theorem box27029_9_gram62_run : box27029_9_gram56_right.bind (run row27029Orientation.signs 26 0x218082b3b2533210218082b3b2533210218082b3b2533210218063b882b38671321081438043a051a3b884b353b150b1b431b031) = box27029_9_gram62_run0 :=
  box27029_9_gram62_run0_eq

private def box27029_9_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram62_run0 0 0 1 11 (132037854919304) false).map Grid.toRows)
private def box27029_9_gram62_left : Option (Grid 12) := box27029_9_gram62_leftRows.map Grid.ofRows
private theorem box27029_9_gram62_left_eq : splitChild? row27029Orientation.signs box27029_9_gram62_run0 0 0 1 11 (132037854919304) false = box27029_9_gram62_left := by decide +kernel

private def box27029_9_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram62_run0 0 0 1 11 (132037854919304) true).map Grid.toRows)
private def box27029_9_gram62_right : Option (Grid 12) := box27029_9_gram62_rightRows.map Grid.ofRows
private theorem box27029_9_gram62_right_eq : splitChild? row27029Orientation.signs box27029_9_gram62_run0 0 0 1 11 (132037854919304) true = box27029_9_gram62_right := by decide +kernel

private def box27029_9_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram62_left.bind (run row27029Orientation.signs 32 0xb294b964b26464b3b9a3b4626352a3b142312180321064a94296ba75a675b265a3b493b465b364b392b382b3b963b253a1726352a251b721762161b0a480a18021803210b26593b463b465b364b382b3b953b253a0826352a0b160b1a25132802180321093b463b465b3814380436372a1722180a28773b584b382b380b3b253735276b165b153b1b431b03161b03210))).map Grid.toRows)
private def box27029_9_gram63_run0 : Option (Grid 12) := box27029_9_gram63_run0Rows.map Grid.ofRows
private theorem box27029_9_gram63_run0_eq : (box27029_9_gram62_left.bind (run row27029Orientation.signs 32 0xb294b964b26464b3b9a3b4626352a3b142312180321064a94296ba75a675b265a3b493b465b364b392b382b3b963b253a1726352a251b721762161b0a480a18021803210b26593b463b465b364b382b3b953b253a0826352a0b160b1a25132802180321093b463b465b3814380436372a1722180a28773b584b382b380b3b253735276b165b153b1b431b03161b03210)) = box27029_9_gram63_run0 := by decide +kernel

private def box27029_9_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram63_run0.bind (run row27029Orientation.signs 32 0xb294b964b26464b3b9a3b4626352a3b142312180321064a94296ba75a675b265a3b493b465b364b392b382b3b963b253a1726352a251b721762161b0a480a18021803210b26593b463b465b364b382b3))).map Grid.toRows)
private def box27029_9_gram63_run32 : Option (Grid 12) := box27029_9_gram63_run32Rows.map Grid.ofRows
private theorem box27029_9_gram63_run32_eq : (box27029_9_gram63_run0.bind (run row27029Orientation.signs 32 0xb294b964b26464b3b9a3b4626352a3b142312180321064a94296ba75a675b265a3b493b465b364b392b382b3b963b253a1726352a251b721762161b0a480a18021803210b26593b463b465b364b382b3)) = box27029_9_gram63_run32 := by decide +kernel

private def box27029_9_gram63_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram63_run32.bind (run row27029Orientation.signs 8 0xb294b964b26464b3b9a3b4626352a3b1))).map Grid.toRows)
private def box27029_9_gram63_run64 : Option (Grid 12) := box27029_9_gram63_run64Rows.map Grid.ofRows
private theorem box27029_9_gram63_run64_eq : (box27029_9_gram63_run32.bind (run row27029Orientation.signs 8 0xb294b964b26464b3b9a3b4626352a3b1)) = box27029_9_gram63_run64 := by decide +kernel

private theorem box27029_9_gram63_run : box27029_9_gram62_left.bind (run row27029Orientation.signs 72 0xb294b964b26464b3b9a3b4626352a3b142312180321064a94296ba75a675b265a3b493b465b364b392b382b3b963b253a1726352a251b721762161b0a480a18021803210b26593b463b465b364b382b3b953b253a0826352a0b160b1a25132802180321093b463b465b3814380436372a1722180a28773b584b382b380b3b253735276b165b153b1b431b03161b03210) = box27029_9_gram63_run64 :=
  run_from_eq row27029Orientation.signs 32 40 0xb294b964b26464b3b9a3b4626352a3b142312180321064a94296ba75a675b265a3b493b465b364b392b382b3b963b253a1726352a251b721762161b0a480a18021803210b26593b463b465b364b382b3b953b253a0826352a0b160b1a25132802180321093b463b465b3814380436372a1722180a28773b584b382b380b3b253735276b165b153b1b431b03161b03210 box27029_9_gram63_run0_eq (run_from_eq row27029Orientation.signs 32 8 0xb294b964b26464b3b9a3b4626352a3b142312180321064a94296ba75a675b265a3b493b465b364b392b382b3b963b253a1726352a251b721762161b0a480a18021803210b26593b463b465b364b382b3 box27029_9_gram63_run32_eq (box27029_9_gram63_run64_eq))

def box27029_9_gram63 : Tree 12 := .close 72 0xb294b964b26464b3b9a3b4626352a3b142312180321064a94296ba75a675b265a3b493b465b364b392b382b3b963b253a1726352a251b721762161b0a480a18021803210b26593b463b465b364b382b3b953b253a0826352a0b160b1a25132802180321093b463b465b3814380436372a1722180a28773b584b382b380b3b253735276b165b153b1b431b03161b03210
private theorem box27029_9_gram63_checked : box27029_9_gram63.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram62_left = true :=
  Tree.checkToFrom_close_eq box27029_9_gram63_run (by decide +kernel)

private def box27029_9_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram62_right.bind (run row27029Orientation.signs 32 0x63a563b4a69465b3a4b364b3a3826352a3b1a27182712180321064a963b852a7ba75a3b4a6b365b3a1726352a3b18671a2718271b721a480a2803280a180218063b8ba75a17565b3b25381438043a0826372a0727081867165718271b721762161b021803250a28773b571b561b5a3b4a0b4a4b384b382b3b25376b153b150b1b781b431b0313210))).map Grid.toRows)
private def box27029_9_gram64_run0 : Option (Grid 12) := box27029_9_gram64_run0Rows.map Grid.ofRows
private theorem box27029_9_gram64_run0_eq : (box27029_9_gram62_right.bind (run row27029Orientation.signs 32 0x63a563b4a69465b3a4b364b3a3826352a3b1a27182712180321064a963b852a7ba75a3b4a6b365b3a1726352a3b18671a2718271b721a480a2803280a180218063b8ba75a17565b3b25381438043a0826372a0727081867165718271b721762161b021803250a28773b571b561b5a3b4a0b4a4b384b382b3b25376b153b150b1b781b431b0313210)) = box27029_9_gram64_run0 := by decide +kernel

private def box27029_9_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram64_run0.bind (run row27029Orientation.signs 32 0x63a563b4a69465b3a4b364b3a3826352a3b1a27182712180321064a963b852a7ba75a3b4a6b365b3a1726352a3b18671a2718271b721a480a2803280a180218063b8ba75a17565b3))).map Grid.toRows)
private def box27029_9_gram64_run32 : Option (Grid 12) := box27029_9_gram64_run32Rows.map Grid.ofRows
private theorem box27029_9_gram64_run32_eq : (box27029_9_gram64_run0.bind (run row27029Orientation.signs 32 0x63a563b4a69465b3a4b364b3a3826352a3b1a27182712180321064a963b852a7ba75a3b4a6b365b3a1726352a3b18671a2718271b721a480a2803280a180218063b8ba75a17565b3)) = box27029_9_gram64_run32 := by decide +kernel

private def box27029_9_gram64_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram64_run32.bind (run row27029Orientation.signs 4 0x63a563b4a69465b3))).map Grid.toRows)
private def box27029_9_gram64_run64 : Option (Grid 12) := box27029_9_gram64_run64Rows.map Grid.ofRows
private theorem box27029_9_gram64_run64_eq : (box27029_9_gram64_run32.bind (run row27029Orientation.signs 4 0x63a563b4a69465b3)) = box27029_9_gram64_run64 := by decide +kernel

private theorem box27029_9_gram64_run : box27029_9_gram62_right.bind (run row27029Orientation.signs 68 0x63a563b4a69465b3a4b364b3a3826352a3b1a27182712180321064a963b852a7ba75a3b4a6b365b3a1726352a3b18671a2718271b721a480a2803280a180218063b8ba75a17565b3b25381438043a0826372a0727081867165718271b721762161b021803250a28773b571b561b5a3b4a0b4a4b384b382b3b25376b153b150b1b781b431b0313210) = box27029_9_gram64_run64 :=
  run_from_eq row27029Orientation.signs 32 36 0x63a563b4a69465b3a4b364b3a3826352a3b1a27182712180321064a963b852a7ba75a3b4a6b365b3a1726352a3b18671a2718271b721a480a2803280a180218063b8ba75a17565b3b25381438043a0826372a0727081867165718271b721762161b021803250a28773b571b561b5a3b4a0b4a4b384b382b3b25376b153b150b1b781b431b0313210 box27029_9_gram64_run0_eq (run_from_eq row27029Orientation.signs 32 4 0x63a563b4a69465b3a4b364b3a3826352a3b1a27182712180321064a963b852a7ba75a3b4a6b365b3a1726352a3b18671a2718271b721a480a2803280a180218063b8ba75a17565b3 box27029_9_gram64_run32_eq (box27029_9_gram64_run64_eq))

def box27029_9_gram64 : Tree 12 := .close 68 0x63a563b4a69465b3a4b364b3a3826352a3b1a27182712180321064a963b852a7ba75a3b4a6b365b3a1726352a3b18671a2718271b721a480a2803280a180218063b8ba75a17565b3b25381438043a0826372a0727081867165718271b721762161b021803250a28773b571b561b5a3b4a0b4a4b384b382b3b25376b153b150b1b781b431b0313210
private theorem box27029_9_gram64_checked : box27029_9_gram64.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram62_right = true :=
  Tree.checkToFrom_close_eq box27029_9_gram64_run (by decide +kernel)

def box27029_9_gram62 : Tree 12 := .split 26 0x218082b3b2533210218082b3b2533210218082b3b2533210218063b882b38671321081438043a051a3b884b353b150b1b431b031 1 11 (132037854919304) box27029_9_gram63 box27029_9_gram64
private theorem box27029_9_gram62_checked : box27029_9_gram62.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram56_right = true :=
  Tree.checkToFrom_split_eq box27029_9_gram62_run box27029_9_gram62_left_eq box27029_9_gram62_right_eq box27029_9_gram63_checked box27029_9_gram64_checked

def box27029_9_gram56 : Tree 12 := .split 7 0xb4104210b031b05350b1b451b031 3 11 (-36701175341280) box27029_9_gram57 box27029_9_gram62
private theorem box27029_9_gram56_checked : box27029_9_gram56.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram55_left = true :=
  Tree.checkToFrom_split_eq box27029_9_gram56_run box27029_9_gram56_left_eq box27029_9_gram56_right_eq box27029_9_gram57_checked box27029_9_gram62_checked

private def box27029_9_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram55_right.bind (run row27029Orientation.signs 14 0x8271a0513210a17521758671541073b571b561b550b1b781b051b031))).map Grid.toRows)
private def box27029_9_gram65_run0 : Option (Grid 12) := box27029_9_gram65_run0Rows.map Grid.ofRows
private theorem box27029_9_gram65_run0_eq : (box27029_9_gram55_right.bind (run row27029Orientation.signs 14 0x8271a0513210a17521758671541073b571b561b550b1b781b051b031)) = box27029_9_gram65_run0 := by decide +kernel

private theorem box27029_9_gram65_run : box27029_9_gram55_right.bind (run row27029Orientation.signs 14 0x8271a0513210a17521758671541073b571b561b550b1b781b051b031) = box27029_9_gram65_run0 :=
  box27029_9_gram65_run0_eq

private def box27029_9_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram65_run0 0 0 3 11 (-36701175341280) false).map Grid.toRows)
private def box27029_9_gram65_left : Option (Grid 12) := box27029_9_gram65_leftRows.map Grid.ofRows
private theorem box27029_9_gram65_left_eq : splitChild? row27029Orientation.signs box27029_9_gram65_run0 0 0 3 11 (-36701175341280) false = box27029_9_gram65_left := by decide +kernel

private def box27029_9_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram65_run0 0 0 3 11 (-36701175341280) true).map Grid.toRows)
private def box27029_9_gram65_right : Option (Grid 12) := box27029_9_gram65_rightRows.map Grid.ofRows
private theorem box27029_9_gram65_right_eq : splitChild? row27029Orientation.signs box27029_9_gram65_run0 0 0 3 11 (-36701175341280) true = box27029_9_gram65_right := by decide +kernel

private def box27029_9_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram65_left.bind (run row27029Orientation.signs 22 0xa341a072a481a28782b3b25380433250a4b384b350b1b4517031a3b873b854b3b053b04350b1b451b431b031))).map Grid.toRows)
private def box27029_9_gram66_run0 : Option (Grid 12) := box27029_9_gram66_run0Rows.map Grid.ofRows
private theorem box27029_9_gram66_run0_eq : (box27029_9_gram65_left.bind (run row27029Orientation.signs 22 0xa341a072a481a28782b3b25380433250a4b384b350b1b4517031a3b873b854b3b053b04350b1b451b431b031)) = box27029_9_gram66_run0 := by decide +kernel

private theorem box27029_9_gram66_run : box27029_9_gram65_left.bind (run row27029Orientation.signs 22 0xa341a072a481a28782b3b25380433250a4b384b350b1b4517031a3b873b854b3b053b04350b1b451b431b031) = box27029_9_gram66_run0 :=
  box27029_9_gram66_run0_eq

private def box27029_9_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram66_run0 0 0 1 11 (153593394144600) false).map Grid.toRows)
private def box27029_9_gram66_left : Option (Grid 12) := box27029_9_gram66_leftRows.map Grid.ofRows
private theorem box27029_9_gram66_left_eq : splitChild? row27029Orientation.signs box27029_9_gram66_run0 0 0 1 11 (153593394144600) false = box27029_9_gram66_left := by decide +kernel

private def box27029_9_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram66_run0 0 0 1 11 (153593394144600) true).map Grid.toRows)
private def box27029_9_gram66_right : Option (Grid 12) := box27029_9_gram66_rightRows.map Grid.ofRows
private theorem box27029_9_gram66_right_eq : splitChild? row27029Orientation.signs box27029_9_gram66_run0 0 0 1 11 (153593394144600) true = box27029_9_gram66_right := by decide +kernel

private def box27029_9_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram66_left.bind (run row27029Orientation.signs 32 0x312032b6217563b4b2a364a971b5ba75b275a6b3a4b3b783637273a5a382a37282b3a283b253a372a2803250a3b482b3a07250b1a341a280325063b8a28782b380b3b253b04376b150b1a481b45170313250a1b571b5a0b484b354b3b04350b1b451b431b031))).map Grid.toRows)
private def box27029_9_gram67_run0 : Option (Grid 12) := box27029_9_gram67_run0Rows.map Grid.ofRows
private theorem box27029_9_gram67_run0_eq : (box27029_9_gram66_left.bind (run row27029Orientation.signs 32 0x312032b6217563b4b2a364a971b5ba75b275a6b3a4b3b783637273a5a382a37282b3a283b253a372a2803250a3b482b3a07250b1a341a280325063b8a28782b380b3b253b04376b150b1a481b45170313250a1b571b5a0b484b354b3b04350b1b451b431b031)) = box27029_9_gram67_run0 := by decide +kernel

private def box27029_9_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram67_run0.bind (run row27029Orientation.signs 19 0x312032b6217563b4b2a364a971b5ba75b275a6b3a4b3b783637273a5a382a37282b3a283b253))).map Grid.toRows)
private def box27029_9_gram67_run32 : Option (Grid 12) := box27029_9_gram67_run32Rows.map Grid.ofRows
private theorem box27029_9_gram67_run32_eq : (box27029_9_gram67_run0.bind (run row27029Orientation.signs 19 0x312032b6217563b4b2a364a971b5ba75b275a6b3a4b3b783637273a5a382a37282b3a283b253)) = box27029_9_gram67_run32 := by decide +kernel

private theorem box27029_9_gram67_run : box27029_9_gram66_left.bind (run row27029Orientation.signs 51 0x312032b6217563b4b2a364a971b5ba75b275a6b3a4b3b783637273a5a382a37282b3a283b253a372a2803250a3b482b3a07250b1a341a280325063b8a28782b380b3b253b04376b150b1a481b45170313250a1b571b5a0b484b354b3b04350b1b451b431b031) = box27029_9_gram67_run32 :=
  run_from_eq row27029Orientation.signs 32 19 0x312032b6217563b4b2a364a971b5ba75b275a6b3a4b3b783637273a5a382a37282b3a283b253a372a2803250a3b482b3a07250b1a341a280325063b8a28782b380b3b253b04376b150b1a481b45170313250a1b571b5a0b484b354b3b04350b1b451b431b031 box27029_9_gram67_run0_eq (box27029_9_gram67_run32_eq)

def box27029_9_gram67 : Tree 12 := .close 51 0x312032b6217563b4b2a364a971b5ba75b275a6b3a4b3b783637273a5a382a37282b3a283b253a372a2803250a3b482b3a07250b1a341a280325063b8a28782b380b3b253b04376b150b1a481b45170313250a1b571b5a0b484b354b3b04350b1b451b431b031
private theorem box27029_9_gram67_checked : box27029_9_gram67.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram66_left = true :=
  Tree.checkToFrom_close_eq box27029_9_gram67_run (by decide +kernel)

private def box27029_9_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram66_right.bind (run row27029Orientation.signs 29 0xb1a5a172ba40213032a8a3b482b3b253a372a072b4517031a280a350325073b873b570b5a0b480b3a25354b1a3b153b150b1b781b051b431b031))).map Grid.toRows)
private def box27029_9_gram68_run0 : Option (Grid 12) := box27029_9_gram68_run0Rows.map Grid.ofRows
private theorem box27029_9_gram68_run0_eq : (box27029_9_gram66_right.bind (run row27029Orientation.signs 29 0xb1a5a172ba40213032a8a3b482b3b253a372a072b4517031a280a350325073b873b570b5a0b480b3a25354b1a3b153b150b1b781b051b431b031)) = box27029_9_gram68_run0 := by decide +kernel

private theorem box27029_9_gram68_run : box27029_9_gram66_right.bind (run row27029Orientation.signs 29 0xb1a5a172ba40213032a8a3b482b3b253a372a072b4517031a280a350325073b873b570b5a0b480b3a25354b1a3b153b150b1b781b051b431b031) = box27029_9_gram68_run0 :=
  box27029_9_gram68_run0_eq

def box27029_9_gram68 : Tree 12 := .close 29 0xb1a5a172ba40213032a8a3b482b3b253a372a072b4517031a280a350325073b873b570b5a0b480b3a25354b1a3b153b150b1b781b051b431b031
private theorem box27029_9_gram68_checked : box27029_9_gram68.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram66_right = true :=
  Tree.checkToFrom_close_eq box27029_9_gram68_run (by decide +kernel)

def box27029_9_gram66 : Tree 12 := .split 22 0xa341a072a481a28782b3b25380433250a4b384b350b1b4517031a3b873b854b3b053b04350b1b451b431b031 1 11 (153593394144600) box27029_9_gram67 box27029_9_gram68
private theorem box27029_9_gram66_checked : box27029_9_gram66.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram65_left = true :=
  Tree.checkToFrom_split_eq box27029_9_gram66_run box27029_9_gram66_left_eq box27029_9_gram66_right_eq box27029_9_gram67_checked box27029_9_gram68_checked

private def box27029_9_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram65_right.bind (run row27029Orientation.signs 8 0xb4512180a3b863b882b380b3b253b053))).map Grid.toRows)
private def box27029_9_gram69_run0 : Option (Grid 12) := box27029_9_gram69_run0Rows.map Grid.ofRows
private theorem box27029_9_gram69_run0_eq : (box27029_9_gram65_right.bind (run row27029Orientation.signs 8 0xb4512180a3b863b882b380b3b253b053)) = box27029_9_gram69_run0 := by decide +kernel

private theorem box27029_9_gram69_run : box27029_9_gram65_right.bind (run row27029Orientation.signs 8 0xb4512180a3b863b882b380b3b253b053) = box27029_9_gram69_run0 :=
  box27029_9_gram69_run0_eq

private def box27029_9_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram69_run0 0 0 1 11 (153593394144600) false).map Grid.toRows)
private def box27029_9_gram69_left : Option (Grid 12) := box27029_9_gram69_leftRows.map Grid.ofRows
private theorem box27029_9_gram69_left_eq : splitChild? row27029Orientation.signs box27029_9_gram69_run0 0 0 1 11 (153593394144600) false = box27029_9_gram69_left := by decide +kernel

private def box27029_9_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram69_run0 0 0 1 11 (153593394144600) true).map Grid.toRows)
private def box27029_9_gram69_right : Option (Grid 12) := box27029_9_gram69_rightRows.map Grid.ofRows
private theorem box27029_9_gram69_right_eq : splitChild? row27029Orientation.signs box27029_9_gram69_run0 0 0 1 11 (153593394144600) true = box27029_9_gram69_right := by decide +kernel

private def box27029_9_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram69_left.bind (run row27029Orientation.signs 32 0xa27676a5a694a6b365b3a4b364b3ba53a253a382a37273526352a2718271527176212180321064a963b832b871b5a1752175a6b365b3a4b3a2b382b3b253804363728671b72161b02180325073b571b5a3b4a4b384b382b380b3b25376b153b160b150b1b431b0313210))).map Grid.toRows)
private def box27029_9_gram70_run0 : Option (Grid 12) := box27029_9_gram70_run0Rows.map Grid.ofRows
private theorem box27029_9_gram70_run0_eq : (box27029_9_gram69_left.bind (run row27029Orientation.signs 32 0xa27676a5a694a6b365b3a4b364b3ba53a253a382a37273526352a2718271527176212180321064a963b832b871b5a1752175a6b365b3a4b3a2b382b3b253804363728671b72161b02180325073b571b5a3b4a4b384b382b380b3b25376b153b160b150b1b431b0313210)) = box27029_9_gram70_run0 := by decide +kernel

private def box27029_9_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram70_run0.bind (run row27029Orientation.signs 21 0xa27676a5a694a6b365b3a4b364b3ba53a253a382a37273526352a2718271527176212180321064a963b8))).map Grid.toRows)
private def box27029_9_gram70_run32 : Option (Grid 12) := box27029_9_gram70_run32Rows.map Grid.ofRows
private theorem box27029_9_gram70_run32_eq : (box27029_9_gram70_run0.bind (run row27029Orientation.signs 21 0xa27676a5a694a6b365b3a4b364b3ba53a253a382a37273526352a2718271527176212180321064a963b8)) = box27029_9_gram70_run32 := by decide +kernel

private theorem box27029_9_gram70_run : box27029_9_gram69_left.bind (run row27029Orientation.signs 53 0xa27676a5a694a6b365b3a4b364b3ba53a253a382a37273526352a2718271527176212180321064a963b832b871b5a1752175a6b365b3a4b3a2b382b3b253804363728671b72161b02180325073b571b5a3b4a4b384b382b380b3b25376b153b160b150b1b431b0313210) = box27029_9_gram70_run32 :=
  run_from_eq row27029Orientation.signs 32 21 0xa27676a5a694a6b365b3a4b364b3ba53a253a382a37273526352a2718271527176212180321064a963b832b871b5a1752175a6b365b3a4b3a2b382b3b253804363728671b72161b02180325073b571b5a3b4a4b384b382b380b3b25376b153b160b150b1b431b0313210 box27029_9_gram70_run0_eq (box27029_9_gram70_run32_eq)

def box27029_9_gram70 : Tree 12 := .close 53 0xa27676a5a694a6b365b3a4b364b3ba53a253a382a37273526352a2718271527176212180321064a963b832b871b5a1752175a6b365b3a4b3a2b382b3b253804363728671b72161b02180325073b571b5a3b4a4b384b382b380b3b25376b153b160b150b1b431b0313210
private theorem box27029_9_gram70_checked : box27029_9_gram70.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram69_left = true :=
  Tree.checkToFrom_close_eq box27029_9_gram70_run (by decide +kernel)

private def box27029_9_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram69_right.bind (run row27029Orientation.signs 32 0xa694a6b3a4b364b3b463ba53a3826352b4a0325064a9ba75a6b365b3a4b382b3a283b253a082a372a0727352635250b1a271b7212180325063b85287a3b465b3a4b3a2b382b380b3b283b253b04380436372703276b185b150b18671b451325073b561b584b354b381b3b05350b1b781b051b431b031))).map Grid.toRows)
private def box27029_9_gram71_run0 : Option (Grid 12) := box27029_9_gram71_run0Rows.map Grid.ofRows
private theorem box27029_9_gram71_run0_eq : (box27029_9_gram69_right.bind (run row27029Orientation.signs 32 0xa694a6b3a4b364b3b463ba53a3826352b4a0325064a9ba75a6b365b3a4b382b3a283b253a082a372a0727352635250b1a271b7212180325063b85287a3b465b3a4b3a2b382b380b3b283b253b04380436372703276b185b150b18671b451325073b561b584b354b381b3b05350b1b781b051b431b031)) = box27029_9_gram71_run0 := by decide +kernel

private def box27029_9_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram71_run0.bind (run row27029Orientation.signs 27 0xa694a6b3a4b364b3b463ba53a3826352b4a0325064a9ba75a6b365b3a4b382b3a283b253a082a372a0727352635250b1a271b7212180))).map Grid.toRows)
private def box27029_9_gram71_run32 : Option (Grid 12) := box27029_9_gram71_run32Rows.map Grid.ofRows
private theorem box27029_9_gram71_run32_eq : (box27029_9_gram71_run0.bind (run row27029Orientation.signs 27 0xa694a6b3a4b364b3b463ba53a3826352b4a0325064a9ba75a6b365b3a4b382b3a283b253a082a372a0727352635250b1a271b7212180)) = box27029_9_gram71_run32 := by decide +kernel

private theorem box27029_9_gram71_run : box27029_9_gram69_right.bind (run row27029Orientation.signs 59 0xa694a6b3a4b364b3b463ba53a3826352b4a0325064a9ba75a6b365b3a4b382b3a283b253a082a372a0727352635250b1a271b7212180325063b85287a3b465b3a4b3a2b382b380b3b283b253b04380436372703276b185b150b18671b451325073b561b584b354b381b3b05350b1b781b051b431b031) = box27029_9_gram71_run32 :=
  run_from_eq row27029Orientation.signs 32 27 0xa694a6b3a4b364b3b463ba53a3826352b4a0325064a9ba75a6b365b3a4b382b3a283b253a082a372a0727352635250b1a271b7212180325063b85287a3b465b3a4b3a2b382b380b3b283b253b04380436372703276b185b150b18671b451325073b561b584b354b381b3b05350b1b781b051b431b031 box27029_9_gram71_run0_eq (box27029_9_gram71_run32_eq)

def box27029_9_gram71 : Tree 12 := .close 59 0xa694a6b3a4b364b3b463ba53a3826352b4a0325064a9ba75a6b365b3a4b382b3a283b253a082a372a0727352635250b1a271b7212180325063b85287a3b465b3a4b3a2b382b380b3b283b253b04380436372703276b185b150b18671b451325073b561b584b354b381b3b05350b1b781b051b431b031
private theorem box27029_9_gram71_checked : box27029_9_gram71.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram69_right = true :=
  Tree.checkToFrom_close_eq box27029_9_gram71_run (by decide +kernel)

def box27029_9_gram69 : Tree 12 := .split 8 0xb4512180a3b863b882b380b3b253b053 1 11 (153593394144600) box27029_9_gram70 box27029_9_gram71
private theorem box27029_9_gram69_checked : box27029_9_gram69.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram65_right = true :=
  Tree.checkToFrom_split_eq box27029_9_gram69_run box27029_9_gram69_left_eq box27029_9_gram69_right_eq box27029_9_gram70_checked box27029_9_gram71_checked

def box27029_9_gram65 : Tree 12 := .split 14 0x8271a0513210a17521758671541073b571b561b550b1b781b051b031 3 11 (-36701175341280) box27029_9_gram66 box27029_9_gram69
private theorem box27029_9_gram65_checked : box27029_9_gram65.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram55_right = true :=
  Tree.checkToFrom_split_eq box27029_9_gram65_run box27029_9_gram65_left_eq box27029_9_gram65_right_eq box27029_9_gram66_checked box27029_9_gram69_checked

def box27029_9_gram55 : Tree 12 := .split 0 0x0 1 11 (142815624531952) box27029_9_gram56 box27029_9_gram65
private theorem box27029_9_gram55_checked : box27029_9_gram55.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram45_right = true :=
  Tree.checkToFrom_split_eq box27029_9_gram55_run box27029_9_gram55_left_eq box27029_9_gram55_right_eq box27029_9_gram56_checked box27029_9_gram65_checked

def box27029_9_gram45 : Tree 12 := .split 4 0xa175a1b571b5b051 3 11 (-50084943820646) box27029_9_gram46 box27029_9_gram55
theorem box27029_9_gram45_checked : box27029_9_gram45.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram44_left = true :=
  Tree.checkToFrom_split_eq box27029_9_gram45_run box27029_9_gram45_left_eq box27029_9_gram45_right_eq box27029_9_gram46_checked box27029_9_gram55_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
