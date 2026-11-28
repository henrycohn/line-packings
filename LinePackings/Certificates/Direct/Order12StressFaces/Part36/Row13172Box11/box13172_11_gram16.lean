module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box11.Bounds

/-! # Gram checks for row 13172 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box13172_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_11_gram15_left.bind (run row13172Orientation.signs 1 0x4031))).map Grid.toRows)
private def box13172_11_gram16_run0 : Option (Grid 12) := box13172_11_gram16_run0Rows.map Grid.ofRows
private theorem box13172_11_gram16_run0_eq : (box13172_11_gram15_left.bind (run row13172Orientation.signs 1 0x4031)) = box13172_11_gram16_run0 := by decide +kernel

private theorem box13172_11_gram16_run : box13172_11_gram15_left.bind (run row13172Orientation.signs 1 0x4031) = box13172_11_gram16_run0 :=
  box13172_11_gram16_run0_eq

private def box13172_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_11_gram16_run0 0 0 3 10 (-81733044905105) false).map Grid.toRows)
private def box13172_11_gram16_left : Option (Grid 12) := box13172_11_gram16_leftRows.map Grid.ofRows
private theorem box13172_11_gram16_left_eq : splitChild? row13172Orientation.signs box13172_11_gram16_run0 0 0 3 10 (-81733044905105) false = box13172_11_gram16_left := by decide +kernel

private def box13172_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_11_gram16_run0 0 0 3 10 (-81733044905105) true).map Grid.toRows)
private def box13172_11_gram16_right : Option (Grid 12) := box13172_11_gram16_rightRows.map Grid.ofRows
private theorem box13172_11_gram16_right_eq : splitChild? row13172Orientation.signs box13172_11_gram16_run0 0 0 3 10 (-81733044905105) true = box13172_11_gram16_right := by decide +kernel

private def box13172_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_11_gram16_left.bind (run row13172Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box13172_11_gram17_run0 : Option (Grid 12) := box13172_11_gram17_run0Rows.map Grid.ofRows
private theorem box13172_11_gram17_run0_eq : (box13172_11_gram16_left.bind (run row13172Orientation.signs 1 0xb3a7)) = box13172_11_gram17_run0 := by decide +kernel

private theorem box13172_11_gram17_run : box13172_11_gram16_left.bind (run row13172Orientation.signs 1 0xb3a7) = box13172_11_gram17_run0 :=
  box13172_11_gram17_run0_eq

private def box13172_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_11_gram17_run0 0 0 3 4 (46646040758606) false).map Grid.toRows)
private def box13172_11_gram17_left : Option (Grid 12) := box13172_11_gram17_leftRows.map Grid.ofRows
private theorem box13172_11_gram17_left_eq : splitChild? row13172Orientation.signs box13172_11_gram17_run0 0 0 3 4 (46646040758606) false = box13172_11_gram17_left := by decide +kernel

private def box13172_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_11_gram17_run0 0 0 3 4 (46646040758606) true).map Grid.toRows)
private def box13172_11_gram17_right : Option (Grid 12) := box13172_11_gram17_rightRows.map Grid.ofRows
private theorem box13172_11_gram17_right_eq : splitChild? row13172Orientation.signs box13172_11_gram17_run0 0 0 3 4 (46646040758606) true = box13172_11_gram17_right := by decide +kernel

private def box13172_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_11_gram17_left.bind (run row13172Orientation.signs 13 0xa84343baa3b4b384a8b384b3a87384738730b3a47043b3414031))).map Grid.toRows)
private def box13172_11_gram18_run0 : Option (Grid 12) := box13172_11_gram18_run0Rows.map Grid.ofRows
private theorem box13172_11_gram18_run0_eq : (box13172_11_gram17_left.bind (run row13172Orientation.signs 13 0xa84343baa3b4b384a8b384b3a87384738730b3a47043b3414031)) = box13172_11_gram18_run0 := by decide +kernel

private theorem box13172_11_gram18_run : box13172_11_gram17_left.bind (run row13172Orientation.signs 13 0xa84343baa3b4b384a8b384b3a87384738730b3a47043b3414031) = box13172_11_gram18_run0 :=
  box13172_11_gram18_run0_eq

def box13172_11_gram18 : Tree 12 := .close 13 0xa84343baa3b4b384a8b384b3a87384738730b3a47043b3414031
private theorem box13172_11_gram18_checked : box13172_11_gram18.checkToFrom row13172Orientation.signs (fun _ => false) box13172_11_gram17_left = true :=
  Tree.checkToFrom_close_eq box13172_11_gram18_run (by decide +kernel)

private def box13172_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_11_gram17_right.bind (run row13172Orientation.signs 32 0x43a5a385a875a5b4537454a3a5837483a8738453a54374ba54ba53a853a7b7a5a5b4a3b454a3a543b3a853a8a5b4a3b45374a8b3a5b354b3a873b341b14053a7a5b4a3b4b3a453745483b043b352b052b3413240b14053a7b29642b59243b052b296a5b4938453745074b25454838453924393b853a7a5b49384537454838453324042b5537454835340b29692865074825454838473b34142703270b1408730b0a4a0737043b0414031))).map Grid.toRows)
private def box13172_11_gram19_run0 : Option (Grid 12) := box13172_11_gram19_run0Rows.map Grid.ofRows
private theorem box13172_11_gram19_run0_eq : (box13172_11_gram17_right.bind (run row13172Orientation.signs 32 0x43a5a385a875a5b4537454a3a5837483a8738453a54374ba54ba53a853a7b7a5a5b4a3b454a3a543b3a853a8a5b4a3b45374a8b3a5b354b3a873b341b14053a7a5b4a3b4b3a453745483b043b352b052b3413240b14053a7b29642b59243b052b296a5b4938453745074b25454838453924393b853a7a5b49384537454838453324042b5537454835340b29692865074825454838473b34142703270b1408730b0a4a0737043b0414031)) = box13172_11_gram19_run0 := by decide +kernel

private def box13172_11_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_11_gram19_run0.bind (run row13172Orientation.signs 32 0x43a5a385a875a5b4537454a3a5837483a8738453a54374ba54ba53a853a7b7a5a5b4a3b454a3a543b3a853a8a5b4a3b45374a8b3a5b354b3a873b341b14053a7a5b4a3b4b3a453745483b043b352b052b3413240b14053a7b29642b59243b052b296a5b4938453745074))).map Grid.toRows)
private def box13172_11_gram19_run32 : Option (Grid 12) := box13172_11_gram19_run32Rows.map Grid.ofRows
private theorem box13172_11_gram19_run32_eq : (box13172_11_gram19_run0.bind (run row13172Orientation.signs 32 0x43a5a385a875a5b4537454a3a5837483a8738453a54374ba54ba53a853a7b7a5a5b4a3b454a3a543b3a853a8a5b4a3b45374a8b3a5b354b3a873b341b14053a7a5b4a3b4b3a453745483b043b352b052b3413240b14053a7b29642b59243b052b296a5b4938453745074)) = box13172_11_gram19_run32 := by decide +kernel

private def box13172_11_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_11_gram19_run32.bind (run row13172Orientation.signs 21 0x43a5a385a875a5b4537454a3a5837483a8738453a54374ba54ba53a853a7b7a5a5b4a3b454a3a543b3a8))).map Grid.toRows)
private def box13172_11_gram19_run64 : Option (Grid 12) := box13172_11_gram19_run64Rows.map Grid.ofRows
private theorem box13172_11_gram19_run64_eq : (box13172_11_gram19_run32.bind (run row13172Orientation.signs 21 0x43a5a385a875a5b4537454a3a5837483a8738453a54374ba54ba53a853a7b7a5a5b4a3b454a3a543b3a8)) = box13172_11_gram19_run64 := by decide +kernel

private theorem box13172_11_gram19_run : box13172_11_gram17_right.bind (run row13172Orientation.signs 85 0x43a5a385a875a5b4537454a3a5837483a8738453a54374ba54ba53a853a7b7a5a5b4a3b454a3a543b3a853a8a5b4a3b45374a8b3a5b354b3a873b341b14053a7a5b4a3b4b3a453745483b043b352b052b3413240b14053a7b29642b59243b052b296a5b4938453745074b25454838453924393b853a7a5b49384537454838453324042b5537454835340b29692865074825454838473b34142703270b1408730b0a4a0737043b0414031) = box13172_11_gram19_run64 :=
  run_from_eq row13172Orientation.signs 32 53 0x43a5a385a875a5b4537454a3a5837483a8738453a54374ba54ba53a853a7b7a5a5b4a3b454a3a543b3a853a8a5b4a3b45374a8b3a5b354b3a873b341b14053a7a5b4a3b4b3a453745483b043b352b052b3413240b14053a7b29642b59243b052b296a5b4938453745074b25454838453924393b853a7a5b49384537454838453324042b5537454835340b29692865074825454838473b34142703270b1408730b0a4a0737043b0414031 box13172_11_gram19_run0_eq (run_from_eq row13172Orientation.signs 32 21 0x43a5a385a875a5b4537454a3a5837483a8738453a54374ba54ba53a853a7b7a5a5b4a3b454a3a543b3a853a8a5b4a3b45374a8b3a5b354b3a873b341b14053a7a5b4a3b4b3a453745483b043b352b052b3413240b14053a7b29642b59243b052b296a5b4938453745074 box13172_11_gram19_run32_eq (box13172_11_gram19_run64_eq))

def box13172_11_gram19 : Tree 12 := .close 85 0x43a5a385a875a5b4537454a3a5837483a8738453a54374ba54ba53a853a7b7a5a5b4a3b454a3a543b3a853a8a5b4a3b45374a8b3a5b354b3a873b341b14053a7a5b4a3b4b3a453745483b043b352b052b3413240b14053a7b29642b59243b052b296a5b4938453745074b25454838453924393b853a7a5b49384537454838453324042b5537454835340b29692865074825454838473b34142703270b1408730b0a4a0737043b0414031
private theorem box13172_11_gram19_checked : box13172_11_gram19.checkToFrom row13172Orientation.signs (fun _ => false) box13172_11_gram17_right = true :=
  Tree.checkToFrom_close_eq box13172_11_gram19_run (by decide +kernel)

def box13172_11_gram17 : Tree 12 := .split 1 0xb3a7 3 4 (46646040758606) box13172_11_gram18 box13172_11_gram19
private theorem box13172_11_gram17_checked : box13172_11_gram17.checkToFrom row13172Orientation.signs (fun _ => false) box13172_11_gram16_left = true :=
  Tree.checkToFrom_split_eq box13172_11_gram17_run box13172_11_gram17_left_eq box13172_11_gram17_right_eq box13172_11_gram18_checked box13172_11_gram19_checked

private def box13172_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_11_gram16_right.bind (run row13172Orientation.signs 6 0x40737043703232a770a3a031))).map Grid.toRows)
private def box13172_11_gram20_run0 : Option (Grid 12) := box13172_11_gram20_run0Rows.map Grid.ofRows
private theorem box13172_11_gram20_run0_eq : (box13172_11_gram16_right.bind (run row13172Orientation.signs 6 0x40737043703232a770a3a031)) = box13172_11_gram20_run0 := by decide +kernel

private theorem box13172_11_gram20_run : box13172_11_gram16_right.bind (run row13172Orientation.signs 6 0x40737043703232a770a3a031) = box13172_11_gram20_run0 :=
  box13172_11_gram20_run0_eq

def box13172_11_gram20 : Tree 12 := .close 6 0x40737043703232a770a3a031
private theorem box13172_11_gram20_checked : box13172_11_gram20.checkToFrom row13172Orientation.signs (fun _ => false) box13172_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box13172_11_gram20_run (by decide +kernel)

def box13172_11_gram16 : Tree 12 := .split 1 0x4031 3 10 (-81733044905105) box13172_11_gram17 box13172_11_gram20
theorem box13172_11_gram16_checked : box13172_11_gram16.checkToFrom row13172Orientation.signs (fun _ => false) box13172_11_gram15_left = true :=
  Tree.checkToFrom_split_eq box13172_11_gram16_run box13172_11_gram16_left_eq box13172_11_gram16_right_eq box13172_11_gram17_checked box13172_11_gram20_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
