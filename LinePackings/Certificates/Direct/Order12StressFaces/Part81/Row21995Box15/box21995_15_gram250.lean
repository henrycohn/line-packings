module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.Bounds

/-! # Gram checks for row 21995 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_15_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram220_right.bind (run row21995Orientation.signs 2 0x80b1b051))).map Grid.toRows)
private def box21995_15_gram250_run0 : Option (Grid 12) := box21995_15_gram250_run0Rows.map Grid.ofRows
private theorem box21995_15_gram250_run0_eq : (box21995_15_gram220_right.bind (run row21995Orientation.signs 2 0x80b1b051)) = box21995_15_gram250_run0 := by decide +kernel

private theorem box21995_15_gram250_run : box21995_15_gram220_right.bind (run row21995Orientation.signs 2 0x80b1b051) = box21995_15_gram250_run0 :=
  box21995_15_gram250_run0_eq

private def box21995_15_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram250_run0 0 0 1 11 (83293727974208) false).map Grid.toRows)
private def box21995_15_gram250_left : Option (Grid 12) := box21995_15_gram250_leftRows.map Grid.ofRows
private theorem box21995_15_gram250_left_eq : splitChild? row21995Orientation.signs box21995_15_gram250_run0 0 0 1 11 (83293727974208) false = box21995_15_gram250_left := by decide +kernel

private def box21995_15_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram250_run0 0 0 1 11 (83293727974208) true).map Grid.toRows)
private def box21995_15_gram250_right : Option (Grid 12) := box21995_15_gram250_rightRows.map Grid.ofRows
private theorem box21995_15_gram250_right_eq : splitChild? row21995Orientation.signs box21995_15_gram250_run0 0 0 1 11 (83293727974208) true = box21995_15_gram250_right := by decide +kernel

private theorem box21995_15_gram251_run : box21995_15_gram250_left.bind (run row21995Orientation.signs 0 0x0) = box21995_15_gram250_left :=
  run_from_zero row21995Orientation.signs 0 box21995_15_gram250_left

private def box21995_15_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram250_left 0 0 0 5 (204326947865867) false).map Grid.toRows)
private def box21995_15_gram251_left : Option (Grid 12) := box21995_15_gram251_leftRows.map Grid.ofRows
private theorem box21995_15_gram251_left_eq : splitChild? row21995Orientation.signs box21995_15_gram250_left 0 0 0 5 (204326947865867) false = box21995_15_gram251_left := by decide +kernel

private def box21995_15_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram250_left 0 0 0 5 (204326947865867) true).map Grid.toRows)
private def box21995_15_gram251_right : Option (Grid 12) := box21995_15_gram251_rightRows.map Grid.ofRows
private theorem box21995_15_gram251_right_eq : splitChild? row21995Orientation.signs box21995_15_gram250_left 0 0 0 5 (204326947865867) true = box21995_15_gram251_right := by decide +kernel

private def box21995_15_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram251_left.bind (run row21995Orientation.signs 23 0xb490946090838253b72071203210a3b8a1b898b381538053a8b2a3b2a0b271327032b351b251b051325021505310))).map Grid.toRows)
private def box21995_15_gram252_run0 : Option (Grid 12) := box21995_15_gram252_run0Rows.map Grid.ofRows
private theorem box21995_15_gram252_run0_eq : (box21995_15_gram251_left.bind (run row21995Orientation.signs 23 0xb490946090838253b72071203210a3b8a1b898b381538053a8b2a3b2a0b271327032b351b251b051325021505310)) = box21995_15_gram252_run0 := by decide +kernel

private theorem box21995_15_gram252_run : box21995_15_gram251_left.bind (run row21995Orientation.signs 23 0xb490946090838253b72071203210a3b8a1b898b381538053a8b2a3b2a0b271327032b351b251b051325021505310) = box21995_15_gram252_run0 :=
  box21995_15_gram252_run0_eq

private def box21995_15_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram252_run0 0 0 1 11 (77951992372147) false).map Grid.toRows)
private def box21995_15_gram252_left : Option (Grid 12) := box21995_15_gram252_leftRows.map Grid.ofRows
private theorem box21995_15_gram252_left_eq : splitChild? row21995Orientation.signs box21995_15_gram252_run0 0 0 1 11 (77951992372147) false = box21995_15_gram252_left := by decide +kernel

private def box21995_15_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram252_run0 0 0 1 11 (77951992372147) true).map Grid.toRows)
private def box21995_15_gram252_right : Option (Grid 12) := box21995_15_gram252_rightRows.map Grid.ofRows
private theorem box21995_15_gram252_right_eq : splitChild? row21995Orientation.signs box21995_15_gram252_run0 0 0 1 11 (77951992372147) true = box21995_15_gram252_right := by decide +kernel

private def box21995_15_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram252_left.bind (run row21995Orientation.signs 32 0x804384328031432184ba81ba4296a1b494b043b0b4a0b4909460a0b3928390838153805385b140b1b4a0b4909460a3b8a1b898b3a0b3908340b1b4a0b310a3b898b3a0b380b140b1b351b051))).map Grid.toRows)
private def box21995_15_gram253_run0 : Option (Grid 12) := box21995_15_gram253_run0Rows.map Grid.ofRows
private theorem box21995_15_gram253_run0_eq : (box21995_15_gram252_left.bind (run row21995Orientation.signs 32 0x804384328031432184ba81ba4296a1b494b043b0b4a0b4909460a0b3928390838153805385b140b1b4a0b4909460a3b8a1b898b3a0b3908340b1b4a0b310a3b898b3a0b380b140b1b351b051)) = box21995_15_gram253_run0 := by decide +kernel

private def box21995_15_gram253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram253_run0.bind (run row21995Orientation.signs 6 0x804384328031432184ba81ba))).map Grid.toRows)
private def box21995_15_gram253_run32 : Option (Grid 12) := box21995_15_gram253_run32Rows.map Grid.ofRows
private theorem box21995_15_gram253_run32_eq : (box21995_15_gram253_run0.bind (run row21995Orientation.signs 6 0x804384328031432184ba81ba)) = box21995_15_gram253_run32 := by decide +kernel

private theorem box21995_15_gram253_run : box21995_15_gram252_left.bind (run row21995Orientation.signs 38 0x804384328031432184ba81ba4296a1b494b043b0b4a0b4909460a0b3928390838153805385b140b1b4a0b4909460a3b8a1b898b3a0b3908340b1b4a0b310a3b898b3a0b380b140b1b351b051) = box21995_15_gram253_run32 :=
  run_from_eq row21995Orientation.signs 32 6 0x804384328031432184ba81ba4296a1b494b043b0b4a0b4909460a0b3928390838153805385b140b1b4a0b4909460a3b8a1b898b3a0b3908340b1b4a0b310a3b898b3a0b380b140b1b351b051 box21995_15_gram253_run0_eq (box21995_15_gram253_run32_eq)

def box21995_15_gram253 : Tree 12 := .close 38 0x804384328031432184ba81ba4296a1b494b043b0b4a0b4909460a0b3928390838153805385b140b1b4a0b4909460a3b8a1b898b3a0b3908340b1b4a0b310a3b898b3a0b380b140b1b351b051
private theorem box21995_15_gram253_checked : box21995_15_gram253.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram252_left = true :=
  Tree.checkToFrom_close_eq box21995_15_gram253_run (by decide +kernel)

private def box21995_15_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram252_right.bind (run row21995Orientation.signs 32 0x43626342423163b943b884b1b4814351b4909460b64084ba54b142b140b1b481b490946084ba40b1b4a0b4909460a0b3908340b1849194b0b4a0b49084909460a3b884a798b3a0b3908381538053a8b185b174b140b1b4a0b310a3b8a1b598b3a0b38153a53285b1a2b140b1b351b05191b0))).map Grid.toRows)
private def box21995_15_gram254_run0 : Option (Grid 12) := box21995_15_gram254_run0Rows.map Grid.ofRows
private theorem box21995_15_gram254_run0_eq : (box21995_15_gram252_right.bind (run row21995Orientation.signs 32 0x43626342423163b943b884b1b4814351b4909460b64084ba54b142b140b1b481b490946084ba40b1b4a0b4909460a0b3908340b1849194b0b4a0b49084909460a3b884a798b3a0b3908381538053a8b185b174b140b1b4a0b310a3b8a1b598b3a0b38153a53285b1a2b140b1b351b05191b0)) = box21995_15_gram254_run0 := by decide +kernel

private def box21995_15_gram254_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram254_run0.bind (run row21995Orientation.signs 25 0x43626342423163b943b884b1b4814351b4909460b64084ba54b142b140b1b481b490946084ba40b1b4a0b4909460a0b39083))).map Grid.toRows)
private def box21995_15_gram254_run32 : Option (Grid 12) := box21995_15_gram254_run32Rows.map Grid.ofRows
private theorem box21995_15_gram254_run32_eq : (box21995_15_gram254_run0.bind (run row21995Orientation.signs 25 0x43626342423163b943b884b1b4814351b4909460b64084ba54b142b140b1b481b490946084ba40b1b4a0b4909460a0b39083)) = box21995_15_gram254_run32 := by decide +kernel

private theorem box21995_15_gram254_run : box21995_15_gram252_right.bind (run row21995Orientation.signs 57 0x43626342423163b943b884b1b4814351b4909460b64084ba54b142b140b1b481b490946084ba40b1b4a0b4909460a0b3908340b1849194b0b4a0b49084909460a3b884a798b3a0b3908381538053a8b185b174b140b1b4a0b310a3b8a1b598b3a0b38153a53285b1a2b140b1b351b05191b0) = box21995_15_gram254_run32 :=
  run_from_eq row21995Orientation.signs 32 25 0x43626342423163b943b884b1b4814351b4909460b64084ba54b142b140b1b481b490946084ba40b1b4a0b4909460a0b3908340b1849194b0b4a0b49084909460a3b884a798b3a0b3908381538053a8b185b174b140b1b4a0b310a3b8a1b598b3a0b38153a53285b1a2b140b1b351b05191b0 box21995_15_gram254_run0_eq (box21995_15_gram254_run32_eq)

def box21995_15_gram254 : Tree 12 := .close 57 0x43626342423163b943b884b1b4814351b4909460b64084ba54b142b140b1b481b490946084ba40b1b4a0b4909460a0b3908340b1849194b0b4a0b49084909460a3b884a798b3a0b3908381538053a8b185b174b140b1b4a0b310a3b8a1b598b3a0b38153a53285b1a2b140b1b351b05191b0
private theorem box21995_15_gram254_checked : box21995_15_gram254.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram252_right = true :=
  Tree.checkToFrom_close_eq box21995_15_gram254_run (by decide +kernel)

def box21995_15_gram252 : Tree 12 := .split 23 0xb490946090838253b72071203210a3b8a1b898b381538053a8b2a3b2a0b271327032b351b251b051325021505310 1 11 (77951992372147) box21995_15_gram253 box21995_15_gram254
private theorem box21995_15_gram252_checked : box21995_15_gram252.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram251_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram252_run box21995_15_gram252_left_eq box21995_15_gram252_right_eq box21995_15_gram253_checked box21995_15_gram254_checked

private def box21995_15_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram251_right.bind (run row21995Orientation.signs 32 0x40b1b4a0b490946040b1b4a0b490946040b1b4a0b490946090838153805385b140b1b4a0b49094609083815385b140b1b4a040b1b4a0b490a0b38253815394603210a3b898b38053a8b2a0b2b351b251b05121505310))).map Grid.toRows)
private def box21995_15_gram255_run0 : Option (Grid 12) := box21995_15_gram255_run0Rows.map Grid.ofRows
private theorem box21995_15_gram255_run0_eq : (box21995_15_gram251_right.bind (run row21995Orientation.signs 32 0x40b1b4a0b490946040b1b4a0b490946040b1b4a0b490946090838153805385b140b1b4a0b49094609083815385b140b1b4a040b1b4a0b490a0b38253815394603210a3b898b38053a8b2a0b2b351b251b05121505310)) = box21995_15_gram255_run0 := by decide +kernel

private def box21995_15_gram255_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram255_run0.bind (run row21995Orientation.signs 11 0x40b1b4a0b490946040b1b4a0b490946040b1b4a0b490))).map Grid.toRows)
private def box21995_15_gram255_run32 : Option (Grid 12) := box21995_15_gram255_run32Rows.map Grid.ofRows
private theorem box21995_15_gram255_run32_eq : (box21995_15_gram255_run0.bind (run row21995Orientation.signs 11 0x40b1b4a0b490946040b1b4a0b490946040b1b4a0b490)) = box21995_15_gram255_run32 := by decide +kernel

private theorem box21995_15_gram255_run : box21995_15_gram251_right.bind (run row21995Orientation.signs 43 0x40b1b4a0b490946040b1b4a0b490946040b1b4a0b490946090838153805385b140b1b4a0b49094609083815385b140b1b4a040b1b4a0b490a0b38253815394603210a3b898b38053a8b2a0b2b351b251b05121505310) = box21995_15_gram255_run32 :=
  run_from_eq row21995Orientation.signs 32 11 0x40b1b4a0b490946040b1b4a0b490946040b1b4a0b490946090838153805385b140b1b4a0b49094609083815385b140b1b4a040b1b4a0b490a0b38253815394603210a3b898b38053a8b2a0b2b351b251b05121505310 box21995_15_gram255_run0_eq (box21995_15_gram255_run32_eq)

private def box21995_15_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram255_run32 0 0 1 11 (77951992372147) false).map Grid.toRows)
private def box21995_15_gram255_left : Option (Grid 12) := box21995_15_gram255_leftRows.map Grid.ofRows
private theorem box21995_15_gram255_left_eq : splitChild? row21995Orientation.signs box21995_15_gram255_run32 0 0 1 11 (77951992372147) false = box21995_15_gram255_left := by decide +kernel

private def box21995_15_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram255_run32 0 0 1 11 (77951992372147) true).map Grid.toRows)
private def box21995_15_gram255_right : Option (Grid 12) := box21995_15_gram255_rightRows.map Grid.ofRows
private theorem box21995_15_gram255_right_eq : splitChild? row21995Orientation.signs box21995_15_gram255_run32 0 0 1 11 (77951992372147) true = box21995_15_gram255_right := by decide +kernel

private def box21995_15_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram255_left.bind (run row21995Orientation.signs 32 0xa064a693a04363a260a2a342a04242b140b1432143b0b4a0b4909460a640a24063b94296a2b3a0b3b2a39283908342b140b194b0b4a0b690b4909460a3b898b3a0b390838053a3b2a0b285b140b1b351b251b051b4a0b4909460))).map Grid.toRows)
private def box21995_15_gram256_run0 : Option (Grid 12) := box21995_15_gram256_run0Rows.map Grid.ofRows
private theorem box21995_15_gram256_run0_eq : (box21995_15_gram255_left.bind (run row21995Orientation.signs 32 0xa064a693a04363a260a2a342a04242b140b1432143b0b4a0b4909460a640a24063b94296a2b3a0b3b2a39283908342b140b194b0b4a0b690b4909460a3b898b3a0b390838053a3b2a0b285b140b1b351b251b051b4a0b4909460)) = box21995_15_gram256_run0 := by decide +kernel

private def box21995_15_gram256_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram256_run0.bind (run row21995Orientation.signs 13 0xa064a693a04363a260a2a342a04242b140b1432143b0b4a0b490))).map Grid.toRows)
private def box21995_15_gram256_run32 : Option (Grid 12) := box21995_15_gram256_run32Rows.map Grid.ofRows
private theorem box21995_15_gram256_run32_eq : (box21995_15_gram256_run0.bind (run row21995Orientation.signs 13 0xa064a693a04363a260a2a342a04242b140b1432143b0b4a0b490)) = box21995_15_gram256_run32 := by decide +kernel

private theorem box21995_15_gram256_run : box21995_15_gram255_left.bind (run row21995Orientation.signs 45 0xa064a693a04363a260a2a342a04242b140b1432143b0b4a0b4909460a640a24063b94296a2b3a0b3b2a39283908342b140b194b0b4a0b690b4909460a3b898b3a0b390838053a3b2a0b285b140b1b351b251b051b4a0b4909460) = box21995_15_gram256_run32 :=
  run_from_eq row21995Orientation.signs 32 13 0xa064a693a04363a260a2a342a04242b140b1432143b0b4a0b4909460a640a24063b94296a2b3a0b3b2a39283908342b140b194b0b4a0b690b4909460a3b898b3a0b390838053a3b2a0b285b140b1b351b251b051b4a0b4909460 box21995_15_gram256_run0_eq (box21995_15_gram256_run32_eq)

def box21995_15_gram256 : Tree 12 := .close 45 0xa064a693a04363a260a2a342a04242b140b1432143b0b4a0b4909460a640a24063b94296a2b3a0b3b2a39283908342b140b194b0b4a0b690b4909460a3b898b3a0b390838053a3b2a0b285b140b1b351b251b051b4a0b4909460
private theorem box21995_15_gram256_checked : box21995_15_gram256.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram255_left = true :=
  Tree.checkToFrom_close_eq box21995_15_gram256_run (by decide +kernel)

private def box21995_15_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram255_right.bind (run row21995Orientation.signs 32 0x8231824084ba81ba4296a1b4a8b140b194b0b4a0b4909460a1b4a0b392839083805385b1a0b140b1b4a0b4909460a3b8a1b8a1b598b3a0b3908381538053a53285b1a2b140b1b351b051))).map Grid.toRows)
private def box21995_15_gram257_run0 : Option (Grid 12) := box21995_15_gram257_run0Rows.map Grid.ofRows
private theorem box21995_15_gram257_run0_eq : (box21995_15_gram255_right.bind (run row21995Orientation.signs 32 0x8231824084ba81ba4296a1b4a8b140b194b0b4a0b4909460a1b4a0b392839083805385b1a0b140b1b4a0b4909460a3b8a1b8a1b598b3a0b3908381538053a53285b1a2b140b1b351b051)) = box21995_15_gram257_run0 := by decide +kernel

private def box21995_15_gram257_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram257_run0.bind (run row21995Orientation.signs 5 0x8231824084ba81ba4296))).map Grid.toRows)
private def box21995_15_gram257_run32 : Option (Grid 12) := box21995_15_gram257_run32Rows.map Grid.ofRows
private theorem box21995_15_gram257_run32_eq : (box21995_15_gram257_run0.bind (run row21995Orientation.signs 5 0x8231824084ba81ba4296)) = box21995_15_gram257_run32 := by decide +kernel

private theorem box21995_15_gram257_run : box21995_15_gram255_right.bind (run row21995Orientation.signs 37 0x8231824084ba81ba4296a1b4a8b140b194b0b4a0b4909460a1b4a0b392839083805385b1a0b140b1b4a0b4909460a3b8a1b8a1b598b3a0b3908381538053a53285b1a2b140b1b351b051) = box21995_15_gram257_run32 :=
  run_from_eq row21995Orientation.signs 32 5 0x8231824084ba81ba4296a1b4a8b140b194b0b4a0b4909460a1b4a0b392839083805385b1a0b140b1b4a0b4909460a3b8a1b8a1b598b3a0b3908381538053a53285b1a2b140b1b351b051 box21995_15_gram257_run0_eq (box21995_15_gram257_run32_eq)

def box21995_15_gram257 : Tree 12 := .close 37 0x8231824084ba81ba4296a1b4a8b140b194b0b4a0b4909460a1b4a0b392839083805385b1a0b140b1b4a0b4909460a3b8a1b8a1b598b3a0b3908381538053a53285b1a2b140b1b351b051
private theorem box21995_15_gram257_checked : box21995_15_gram257.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram255_right = true :=
  Tree.checkToFrom_close_eq box21995_15_gram257_run (by decide +kernel)

def box21995_15_gram255 : Tree 12 := .split 43 0x40b1b4a0b490946040b1b4a0b490946040b1b4a0b490946090838153805385b140b1b4a0b49094609083815385b140b1b4a040b1b4a0b490a0b38253815394603210a3b898b38053a8b2a0b2b351b251b05121505310 1 11 (77951992372147) box21995_15_gram256 box21995_15_gram257
private theorem box21995_15_gram255_checked : box21995_15_gram255.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram251_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram255_run box21995_15_gram255_left_eq box21995_15_gram255_right_eq box21995_15_gram256_checked box21995_15_gram257_checked

def box21995_15_gram251 : Tree 12 := .split 0 0x0 0 5 (204326947865867) box21995_15_gram252 box21995_15_gram255
private theorem box21995_15_gram251_checked : box21995_15_gram251.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram250_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram251_run box21995_15_gram251_left_eq box21995_15_gram251_right_eq box21995_15_gram252_checked box21995_15_gram255_checked

private theorem box21995_15_gram258_run : box21995_15_gram250_right.bind (run row21995Orientation.signs 0 0x0) = box21995_15_gram250_right :=
  run_from_zero row21995Orientation.signs 0 box21995_15_gram250_right

private def box21995_15_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram250_right 0 0 0 5 (204326947865867) false).map Grid.toRows)
private def box21995_15_gram258_left : Option (Grid 12) := box21995_15_gram258_leftRows.map Grid.ofRows
private theorem box21995_15_gram258_left_eq : splitChild? row21995Orientation.signs box21995_15_gram250_right 0 0 0 5 (204326947865867) false = box21995_15_gram258_left := by decide +kernel

private def box21995_15_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram250_right 0 0 0 5 (204326947865867) true).map Grid.toRows)
private def box21995_15_gram258_right : Option (Grid 12) := box21995_15_gram258_rightRows.map Grid.ofRows
private theorem box21995_15_gram258_right_eq : splitChild? row21995Orientation.signs box21995_15_gram250_right 0 0 0 5 (204326947865867) true = box21995_15_gram258_right := by decide +kernel

private def box21995_15_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram258_left.bind (run row21995Orientation.signs 6 0xa3b8a8b2b351b25121505310))).map Grid.toRows)
private def box21995_15_gram259_run0 : Option (Grid 12) := box21995_15_gram259_run0Rows.map Grid.ofRows
private theorem box21995_15_gram259_run0_eq : (box21995_15_gram258_left.bind (run row21995Orientation.signs 6 0xa3b8a8b2b351b25121505310)) = box21995_15_gram259_run0 := by decide +kernel

private theorem box21995_15_gram259_run : box21995_15_gram258_left.bind (run row21995Orientation.signs 6 0xa3b8a8b2b351b25121505310) = box21995_15_gram259_run0 :=
  box21995_15_gram259_run0_eq

private def box21995_15_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram259_run0 0 0 1 11 (88635463576268) false).map Grid.toRows)
private def box21995_15_gram259_left : Option (Grid 12) := box21995_15_gram259_leftRows.map Grid.ofRows
private theorem box21995_15_gram259_left_eq : splitChild? row21995Orientation.signs box21995_15_gram259_run0 0 0 1 11 (88635463576268) false = box21995_15_gram259_left := by decide +kernel

private def box21995_15_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram259_run0 0 0 1 11 (88635463576268) true).map Grid.toRows)
private def box21995_15_gram259_right : Option (Grid 12) := box21995_15_gram259_rightRows.map Grid.ofRows
private theorem box21995_15_gram259_right_eq : splitChild? row21995Orientation.signs box21995_15_gram259_run0 0 0 1 11 (88635463576268) true = box21995_15_gram259_right := by decide +kernel

private def box21995_15_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram259_left.bind (run row21995Orientation.signs 32 0x84ba40b1b481b490946084ba40b1b48194b0b490946084ba40b1b481b490946084ba815385b184b140b194b0b490946040b1b4a0b490946040b194b0b4a0b490946040b18491b4a0b4909460a0b3849390838153805385b140b1435143b091b0b4a0b4909460a3b898b3a0b39083815385b154b140b1b4a0b460b310a3b898b3a0b381538053a8b2a0b280b1b351b251b051))).map Grid.toRows)
private def box21995_15_gram260_run0 : Option (Grid 12) := box21995_15_gram260_run0Rows.map Grid.ofRows
private theorem box21995_15_gram260_run0_eq : (box21995_15_gram259_left.bind (run row21995Orientation.signs 32 0x84ba40b1b481b490946084ba40b1b48194b0b490946084ba40b1b481b490946084ba815385b184b140b194b0b490946040b1b4a0b490946040b194b0b4a0b490946040b18491b4a0b4909460a0b3849390838153805385b140b1435143b091b0b4a0b4909460a3b898b3a0b39083815385b154b140b1b4a0b460b310a3b898b3a0b381538053a8b2a0b280b1b351b251b051)) = box21995_15_gram260_run0 := by decide +kernel

private def box21995_15_gram260_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram260_run0.bind (run row21995Orientation.signs 32 0x84ba40b1b481b490946084ba40b1b48194b0b490946084ba40b1b481b490946084ba815385b184b140b194b0b490946040b1b4a0b490946040b194b0b4a0b490946040b18491b4a0b4909460a0b384939083))).map Grid.toRows)
private def box21995_15_gram260_run32 : Option (Grid 12) := box21995_15_gram260_run32Rows.map Grid.ofRows
private theorem box21995_15_gram260_run32_eq : (box21995_15_gram260_run0.bind (run row21995Orientation.signs 32 0x84ba40b1b481b490946084ba40b1b48194b0b490946084ba40b1b481b490946084ba815385b184b140b194b0b490946040b1b4a0b490946040b194b0b4a0b490946040b18491b4a0b4909460a0b384939083)) = box21995_15_gram260_run32 := by decide +kernel

private def box21995_15_gram260_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram260_run32.bind (run row21995Orientation.signs 9 0x84ba40b1b481b490946084ba40b1b48194b0))).map Grid.toRows)
private def box21995_15_gram260_run64 : Option (Grid 12) := box21995_15_gram260_run64Rows.map Grid.ofRows
private theorem box21995_15_gram260_run64_eq : (box21995_15_gram260_run32.bind (run row21995Orientation.signs 9 0x84ba40b1b481b490946084ba40b1b48194b0)) = box21995_15_gram260_run64 := by decide +kernel

private theorem box21995_15_gram260_run : box21995_15_gram259_left.bind (run row21995Orientation.signs 73 0x84ba40b1b481b490946084ba40b1b48194b0b490946084ba40b1b481b490946084ba815385b184b140b194b0b490946040b1b4a0b490946040b194b0b4a0b490946040b18491b4a0b4909460a0b3849390838153805385b140b1435143b091b0b4a0b4909460a3b898b3a0b39083815385b154b140b1b4a0b460b310a3b898b3a0b381538053a8b2a0b280b1b351b251b051) = box21995_15_gram260_run64 :=
  run_from_eq row21995Orientation.signs 32 41 0x84ba40b1b481b490946084ba40b1b48194b0b490946084ba40b1b481b490946084ba815385b184b140b194b0b490946040b1b4a0b490946040b194b0b4a0b490946040b18491b4a0b4909460a0b3849390838153805385b140b1435143b091b0b4a0b4909460a3b898b3a0b39083815385b154b140b1b4a0b460b310a3b898b3a0b381538053a8b2a0b280b1b351b251b051 box21995_15_gram260_run0_eq (run_from_eq row21995Orientation.signs 32 9 0x84ba40b1b481b490946084ba40b1b48194b0b490946084ba40b1b481b490946084ba815385b184b140b194b0b490946040b1b4a0b490946040b194b0b4a0b490946040b18491b4a0b4909460a0b384939083 box21995_15_gram260_run32_eq (box21995_15_gram260_run64_eq))

private def box21995_15_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram260_run64 0 0 0 5 (201640992974081) false).map Grid.toRows)
private def box21995_15_gram260_left : Option (Grid 12) := box21995_15_gram260_leftRows.map Grid.ofRows
private theorem box21995_15_gram260_left_eq : splitChild? row21995Orientation.signs box21995_15_gram260_run64 0 0 0 5 (201640992974081) false = box21995_15_gram260_left := by decide +kernel

private def box21995_15_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram260_run64 0 0 0 5 (201640992974081) true).map Grid.toRows)
private def box21995_15_gram260_right : Option (Grid 12) := box21995_15_gram260_rightRows.map Grid.ofRows
private theorem box21995_15_gram260_right_eq : splitChild? row21995Orientation.signs box21995_15_gram260_run64 0 0 0 5 (201640992974081) true = box21995_15_gram260_right := by decide +kernel

private def box21995_15_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram260_left.bind (run row21995Orientation.signs 23 0x843242b1b4818241432184ba4296928394b0b4a0b490321098b3a0b39083825381538053b351b051325021505310))).map Grid.toRows)
private def box21995_15_gram261_run0 : Option (Grid 12) := box21995_15_gram261_run0Rows.map Grid.ofRows
private theorem box21995_15_gram261_run0_eq : (box21995_15_gram260_left.bind (run row21995Orientation.signs 23 0x843242b1b4818241432184ba4296928394b0b4a0b490321098b3a0b39083825381538053b351b051325021505310)) = box21995_15_gram261_run0 := by decide +kernel

private theorem box21995_15_gram261_run : box21995_15_gram260_left.bind (run row21995Orientation.signs 23 0x843242b1b4818241432184ba4296928394b0b4a0b490321098b3a0b39083825381538053b351b051325021505310) = box21995_15_gram261_run0 :=
  box21995_15_gram261_run0_eq

def box21995_15_gram261 : Tree 12 := .close 23 0x843242b1b4818241432184ba4296928394b0b4a0b490321098b3a0b39083825381538053b351b051325021505310
private theorem box21995_15_gram261_checked : box21995_15_gram261.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram260_left = true :=
  Tree.checkToFrom_close_eq box21995_15_gram261_run (by decide +kernel)

private def box21995_15_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram260_right.bind (run row21995Orientation.signs 26 0x824184ba429692838253815385b194b0b4a0b4909460321098b3a0b390838153805340b1b481b351b05194b0b490946021505310))).map Grid.toRows)
private def box21995_15_gram262_run0 : Option (Grid 12) := box21995_15_gram262_run0Rows.map Grid.ofRows
private theorem box21995_15_gram262_run0_eq : (box21995_15_gram260_right.bind (run row21995Orientation.signs 26 0x824184ba429692838253815385b194b0b4a0b4909460321098b3a0b390838153805340b1b481b351b05194b0b490946021505310)) = box21995_15_gram262_run0 := by decide +kernel

private theorem box21995_15_gram262_run : box21995_15_gram260_right.bind (run row21995Orientation.signs 26 0x824184ba429692838253815385b194b0b4a0b4909460321098b3a0b390838153805340b1b481b351b05194b0b490946021505310) = box21995_15_gram262_run0 :=
  box21995_15_gram262_run0_eq

def box21995_15_gram262 : Tree 12 := .close 26 0x824184ba429692838253815385b194b0b4a0b4909460321098b3a0b390838153805340b1b481b351b05194b0b490946021505310
private theorem box21995_15_gram262_checked : box21995_15_gram262.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram260_right = true :=
  Tree.checkToFrom_close_eq box21995_15_gram262_run (by decide +kernel)

def box21995_15_gram260 : Tree 12 := .split 73 0x84ba40b1b481b490946084ba40b1b48194b0b490946084ba40b1b481b490946084ba815385b184b140b194b0b490946040b1b4a0b490946040b194b0b4a0b490946040b18491b4a0b4909460a0b3849390838153805385b140b1435143b091b0b4a0b4909460a3b898b3a0b39083815385b154b140b1b4a0b460b310a3b898b3a0b381538053a8b2a0b280b1b351b251b051 0 5 (201640992974081) box21995_15_gram261 box21995_15_gram262
private theorem box21995_15_gram260_checked : box21995_15_gram260.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram259_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram260_run box21995_15_gram260_left_eq box21995_15_gram260_right_eq box21995_15_gram261_checked box21995_15_gram262_checked

private def box21995_15_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram259_right.bind (run row21995Orientation.signs 32 0x40b1b4a0b46040b1b4a0b46085b140b1b4a0b46040b1b4a0b46040b1b4a0b460815385b140b1b4a0b4608493815340b1435143b0b4a0b6909460a0b3908385b154b140b1b4a0b460a3b898b3a0b380b381538053b310a3b8a8b2a0b2b351b251b051))).map Grid.toRows)
private def box21995_15_gram263_run0 : Option (Grid 12) := box21995_15_gram263_run0Rows.map Grid.ofRows
private theorem box21995_15_gram263_run0_eq : (box21995_15_gram259_right.bind (run row21995Orientation.signs 32 0x40b1b4a0b46040b1b4a0b46085b140b1b4a0b46040b1b4a0b46040b1b4a0b460815385b140b1b4a0b4608493815340b1435143b0b4a0b6909460a0b3908385b154b140b1b4a0b460a3b898b3a0b380b381538053b310a3b8a8b2a0b2b351b251b051)) = box21995_15_gram263_run0 := by decide +kernel

private def box21995_15_gram263_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram263_run0.bind (run row21995Orientation.signs 17 0x40b1b4a0b46040b1b4a0b46085b140b1b4a0b46040b1b4a0b46040b1b4a0b4608153))).map Grid.toRows)
private def box21995_15_gram263_run32 : Option (Grid 12) := box21995_15_gram263_run32Rows.map Grid.ofRows
private theorem box21995_15_gram263_run32_eq : (box21995_15_gram263_run0.bind (run row21995Orientation.signs 17 0x40b1b4a0b46040b1b4a0b46085b140b1b4a0b46040b1b4a0b46040b1b4a0b4608153)) = box21995_15_gram263_run32 := by decide +kernel

private theorem box21995_15_gram263_run : box21995_15_gram259_right.bind (run row21995Orientation.signs 49 0x40b1b4a0b46040b1b4a0b46085b140b1b4a0b46040b1b4a0b46040b1b4a0b460815385b140b1b4a0b4608493815340b1435143b0b4a0b6909460a0b3908385b154b140b1b4a0b460a3b898b3a0b380b381538053b310a3b8a8b2a0b2b351b251b051) = box21995_15_gram263_run32 :=
  run_from_eq row21995Orientation.signs 32 17 0x40b1b4a0b46040b1b4a0b46085b140b1b4a0b46040b1b4a0b46040b1b4a0b460815385b140b1b4a0b4608493815340b1435143b0b4a0b6909460a0b3908385b154b140b1b4a0b460a3b898b3a0b380b381538053b310a3b8a8b2a0b2b351b251b051 box21995_15_gram263_run0_eq (box21995_15_gram263_run32_eq)

private def box21995_15_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram263_run32 0 0 0 5 (201640992974081) false).map Grid.toRows)
private def box21995_15_gram263_left : Option (Grid 12) := box21995_15_gram263_leftRows.map Grid.ofRows
private theorem box21995_15_gram263_left_eq : splitChild? row21995Orientation.signs box21995_15_gram263_run32 0 0 0 5 (201640992974081) false = box21995_15_gram263_left := by decide +kernel

private def box21995_15_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram263_run32 0 0 0 5 (201640992974081) true).map Grid.toRows)
private def box21995_15_gram263_right : Option (Grid 12) := box21995_15_gram263_rightRows.map Grid.ofRows
private theorem box21995_15_gram263_right_eq : splitChild? row21995Orientation.signs box21995_15_gram263_run32 0 0 0 5 (201640992974081) true = box21995_15_gram263_right := by decide +kernel

private def box21995_15_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram263_left.bind (run row21995Orientation.signs 32 0xb4a0b4909460a04343a2a342604242b1a0b140b14321b4a0b49094604296a1b440b194b0b4a0b4909460a2b3a0b392839083825340b1b4a0b49094603210a3b898b3a0b390838053a8b2b351b251b05121505310))).map Grid.toRows)
private def box21995_15_gram264_run0 : Option (Grid 12) := box21995_15_gram264_run0Rows.map Grid.ofRows
private theorem box21995_15_gram264_run0_eq : (box21995_15_gram263_left.bind (run row21995Orientation.signs 32 0xb4a0b4909460a04343a2a342604242b1a0b140b14321b4a0b49094604296a1b440b194b0b4a0b4909460a2b3a0b392839083825340b1b4a0b49094603210a3b898b3a0b390838053a8b2b351b251b05121505310)) = box21995_15_gram264_run0 := by decide +kernel

private def box21995_15_gram264_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram264_run0.bind (run row21995Orientation.signs 10 0xb4a0b4909460a04343a2a342604242b1a0b140b1))).map Grid.toRows)
private def box21995_15_gram264_run32 : Option (Grid 12) := box21995_15_gram264_run32Rows.map Grid.ofRows
private theorem box21995_15_gram264_run32_eq : (box21995_15_gram264_run0.bind (run row21995Orientation.signs 10 0xb4a0b4909460a04343a2a342604242b1a0b140b1)) = box21995_15_gram264_run32 := by decide +kernel

private theorem box21995_15_gram264_run : box21995_15_gram263_left.bind (run row21995Orientation.signs 42 0xb4a0b4909460a04343a2a342604242b1a0b140b14321b4a0b49094604296a1b440b194b0b4a0b4909460a2b3a0b392839083825340b1b4a0b49094603210a3b898b3a0b390838053a8b2b351b251b05121505310) = box21995_15_gram264_run32 :=
  run_from_eq row21995Orientation.signs 32 10 0xb4a0b4909460a04343a2a342604242b1a0b140b14321b4a0b49094604296a1b440b194b0b4a0b4909460a2b3a0b392839083825340b1b4a0b49094603210a3b898b3a0b390838053a8b2b351b251b05121505310 box21995_15_gram264_run0_eq (box21995_15_gram264_run32_eq)

def box21995_15_gram264 : Tree 12 := .close 42 0xb4a0b4909460a04343a2a342604242b1a0b140b14321b4a0b49094604296a1b440b194b0b4a0b4909460a2b3a0b392839083825340b1b4a0b49094603210a3b898b3a0b390838053a8b2b351b251b05121505310
private theorem box21995_15_gram264_checked : box21995_15_gram264.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram263_left = true :=
  Tree.checkToFrom_close_eq box21995_15_gram264_run (by decide +kernel)

private def box21995_15_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram263_right.bind (run row21995Orientation.signs 32 0xa34242b1b481a241432184baa1b84296a1b4815385b194b0b4a0b4909460a2b3a0b3928390838253815385b142b140b1849194b091b0b4a0b49094603210a3b898b3a0b380b3908381538053a8b240b1b351b251b051b4a0b46021505310))).map Grid.toRows)
private def box21995_15_gram265_run0 : Option (Grid 12) := box21995_15_gram265_run0Rows.map Grid.ofRows
private theorem box21995_15_gram265_run0_eq : (box21995_15_gram263_right.bind (run row21995Orientation.signs 32 0xa34242b1b481a241432184baa1b84296a1b4815385b194b0b4a0b4909460a2b3a0b3928390838253815385b142b140b1849194b091b0b4a0b49094603210a3b898b3a0b380b3908381538053a8b240b1b351b251b051b4a0b46021505310)) = box21995_15_gram265_run0 := by decide +kernel

private def box21995_15_gram265_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram265_run0.bind (run row21995Orientation.signs 15 0xa34242b1b481a241432184baa1b84296a1b4815385b194b0b4a0b4909460))).map Grid.toRows)
private def box21995_15_gram265_run32 : Option (Grid 12) := box21995_15_gram265_run32Rows.map Grid.ofRows
private theorem box21995_15_gram265_run32_eq : (box21995_15_gram265_run0.bind (run row21995Orientation.signs 15 0xa34242b1b481a241432184baa1b84296a1b4815385b194b0b4a0b4909460)) = box21995_15_gram265_run32 := by decide +kernel

private theorem box21995_15_gram265_run : box21995_15_gram263_right.bind (run row21995Orientation.signs 47 0xa34242b1b481a241432184baa1b84296a1b4815385b194b0b4a0b4909460a2b3a0b3928390838253815385b142b140b1849194b091b0b4a0b49094603210a3b898b3a0b380b3908381538053a8b240b1b351b251b051b4a0b46021505310) = box21995_15_gram265_run32 :=
  run_from_eq row21995Orientation.signs 32 15 0xa34242b1b481a241432184baa1b84296a1b4815385b194b0b4a0b4909460a2b3a0b3928390838253815385b142b140b1849194b091b0b4a0b49094603210a3b898b3a0b380b3908381538053a8b240b1b351b251b051b4a0b46021505310 box21995_15_gram265_run0_eq (box21995_15_gram265_run32_eq)

def box21995_15_gram265 : Tree 12 := .close 47 0xa34242b1b481a241432184baa1b84296a1b4815385b194b0b4a0b4909460a2b3a0b3928390838253815385b142b140b1849194b091b0b4a0b49094603210a3b898b3a0b380b3908381538053a8b240b1b351b251b051b4a0b46021505310
private theorem box21995_15_gram265_checked : box21995_15_gram265.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram263_right = true :=
  Tree.checkToFrom_close_eq box21995_15_gram265_run (by decide +kernel)

def box21995_15_gram263 : Tree 12 := .split 49 0x40b1b4a0b46040b1b4a0b46085b140b1b4a0b46040b1b4a0b46040b1b4a0b460815385b140b1b4a0b4608493815340b1435143b0b4a0b6909460a0b3908385b154b140b1b4a0b460a3b898b3a0b380b381538053b310a3b8a8b2a0b2b351b251b051 0 5 (201640992974081) box21995_15_gram264 box21995_15_gram265
private theorem box21995_15_gram263_checked : box21995_15_gram263.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram259_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram263_run box21995_15_gram263_left_eq box21995_15_gram263_right_eq box21995_15_gram264_checked box21995_15_gram265_checked

def box21995_15_gram259 : Tree 12 := .split 6 0xa3b8a8b2b351b25121505310 1 11 (88635463576268) box21995_15_gram260 box21995_15_gram263
private theorem box21995_15_gram259_checked : box21995_15_gram259.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram258_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram259_run box21995_15_gram259_left_eq box21995_15_gram259_right_eq box21995_15_gram260_checked box21995_15_gram263_checked

private def box21995_15_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram258_right.bind (run row21995Orientation.signs 31 0x40b1b4a0a1b8815385b140b1b4a040b1b4a040b1b4a0b4909460a0b39083825381538053a1323210a3b898b3a8b2a3b2a0b2a2b1b351b251b05121505310))).map Grid.toRows)
private def box21995_15_gram266_run0 : Option (Grid 12) := box21995_15_gram266_run0Rows.map Grid.ofRows
private theorem box21995_15_gram266_run0_eq : (box21995_15_gram258_right.bind (run row21995Orientation.signs 31 0x40b1b4a0a1b8815385b140b1b4a040b1b4a040b1b4a0b4909460a0b39083825381538053a1323210a3b898b3a8b2a3b2a0b2a2b1b351b251b05121505310)) = box21995_15_gram266_run0 := by decide +kernel

private theorem box21995_15_gram266_run : box21995_15_gram258_right.bind (run row21995Orientation.signs 31 0x40b1b4a0a1b8815385b140b1b4a040b1b4a040b1b4a0b4909460a0b39083825381538053a1323210a3b898b3a8b2a3b2a0b2a2b1b351b251b05121505310) = box21995_15_gram266_run0 :=
  box21995_15_gram266_run0_eq

private def box21995_15_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram266_run0 0 0 1 11 (88635463576268) false).map Grid.toRows)
private def box21995_15_gram266_left : Option (Grid 12) := box21995_15_gram266_leftRows.map Grid.ofRows
private theorem box21995_15_gram266_left_eq : splitChild? row21995Orientation.signs box21995_15_gram266_run0 0 0 1 11 (88635463576268) false = box21995_15_gram266_left := by decide +kernel

private def box21995_15_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram266_run0 0 0 1 11 (88635463576268) true).map Grid.toRows)
private def box21995_15_gram266_right : Option (Grid 12) := box21995_15_gram266_rightRows.map Grid.ofRows
private theorem box21995_15_gram266_right_eq : splitChild? row21995Orientation.signs box21995_15_gram266_run0 0 0 1 11 (88635463576268) true = box21995_15_gram266_right := by decide +kernel

private def box21995_15_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram266_left.bind (run row21995Orientation.signs 32 0xb064b4834382604240b1b481823142314321b690b4909460824084ba81ba43b8a1b84296a194a8b184b140b194b091b0b4a0b490946084baa1b440b1b4a094a0b49084909460a0b38493928390838153805385b140b143b0b4a0b4909460a3b898b3a0b3908381538053a8b2a0b285b140b1b351b251b051))).map Grid.toRows)
private def box21995_15_gram267_run0 : Option (Grid 12) := box21995_15_gram267_run0Rows.map Grid.ofRows
private theorem box21995_15_gram267_run0_eq : (box21995_15_gram266_left.bind (run row21995Orientation.signs 32 0xb064b4834382604240b1b481823142314321b690b4909460824084ba81ba43b8a1b84296a194a8b184b140b194b091b0b4a0b490946084baa1b440b1b4a094a0b49084909460a0b38493928390838153805385b140b143b0b4a0b4909460a3b898b3a0b3908381538053a8b2a0b285b140b1b351b251b051)) = box21995_15_gram267_run0 := by decide +kernel

private def box21995_15_gram267_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram267_run0.bind (run row21995Orientation.signs 28 0xb064b4834382604240b1b481823142314321b690b4909460824084ba81ba43b8a1b84296a194a8b184b140b194b091b0b4a0b490946084ba))).map Grid.toRows)
private def box21995_15_gram267_run32 : Option (Grid 12) := box21995_15_gram267_run32Rows.map Grid.ofRows
private theorem box21995_15_gram267_run32_eq : (box21995_15_gram267_run0.bind (run row21995Orientation.signs 28 0xb064b4834382604240b1b481823142314321b690b4909460824084ba81ba43b8a1b84296a194a8b184b140b194b091b0b4a0b490946084ba)) = box21995_15_gram267_run32 := by decide +kernel

private theorem box21995_15_gram267_run : box21995_15_gram266_left.bind (run row21995Orientation.signs 60 0xb064b4834382604240b1b481823142314321b690b4909460824084ba81ba43b8a1b84296a194a8b184b140b194b091b0b4a0b490946084baa1b440b1b4a094a0b49084909460a0b38493928390838153805385b140b143b0b4a0b4909460a3b898b3a0b3908381538053a8b2a0b285b140b1b351b251b051) = box21995_15_gram267_run32 :=
  run_from_eq row21995Orientation.signs 32 28 0xb064b4834382604240b1b481823142314321b690b4909460824084ba81ba43b8a1b84296a194a8b184b140b194b091b0b4a0b490946084baa1b440b1b4a094a0b49084909460a0b38493928390838153805385b140b143b0b4a0b4909460a3b898b3a0b3908381538053a8b2a0b285b140b1b351b251b051 box21995_15_gram267_run0_eq (box21995_15_gram267_run32_eq)

def box21995_15_gram267 : Tree 12 := .close 60 0xb064b4834382604240b1b481823142314321b690b4909460824084ba81ba43b8a1b84296a194a8b184b140b194b091b0b4a0b490946084baa1b440b1b4a094a0b49084909460a0b38493928390838153805385b140b143b0b4a0b4909460a3b898b3a0b3908381538053a8b2a0b285b140b1b351b251b051
private theorem box21995_15_gram267_checked : box21995_15_gram267.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram266_left = true :=
  Tree.checkToFrom_close_eq box21995_15_gram267_run (by decide +kernel)

private def box21995_15_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram266_right.bind (run row21995Orientation.signs 32 0x843282414231432132a0a24084ba43b84296a09492a38493a2538153a243a043a342a5b185b140b1b4814231432194b0b4909460a24084ba81ba43b84296a19492839083a2536042a8b1a5b184b140b1b481a341423194a0b4909460a940824084ba43b8a1b8429680b4a194a09484b140b1b481435194a0b4909460a94084baa1b4a094a0b354b140b1b48191b094a0b4909460a94084baa3b8a0b4908381538053a84285b184b142b1a0b140b194b0b4a0b490946084baa1b490838153805385b140b194b0b4a0b49084909460a2b3a0b38493928390838153805385b140b143b0b4a0b4909460a3b898b3a0b3908381538053a8b285b1a0b140b1b351b251b051b4a0))).map Grid.toRows)
private def box21995_15_gram268_run0 : Option (Grid 12) := box21995_15_gram268_run0Rows.map Grid.ofRows
private theorem box21995_15_gram268_run0_eq : (box21995_15_gram266_right.bind (run row21995Orientation.signs 32 0x843282414231432132a0a24084ba43b84296a09492a38493a2538153a243a043a342a5b185b140b1b4814231432194b0b4909460a24084ba81ba43b84296a19492839083a2536042a8b1a5b184b140b1b481a341423194a0b4909460a940824084ba43b8a1b8429680b4a194a09484b140b1b481435194a0b4909460a94084baa1b4a094a0b354b140b1b48191b094a0b4909460a94084baa3b8a0b4908381538053a84285b184b142b1a0b140b194b0b4a0b490946084baa1b490838153805385b140b194b0b4a0b49084909460a2b3a0b38493928390838153805385b140b143b0b4a0b4909460a3b898b3a0b3908381538053a8b285b1a0b140b1b351b251b051b4a0)) = box21995_15_gram268_run0 := by decide +kernel

private def box21995_15_gram268_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram268_run0.bind (run row21995Orientation.signs 32 0x843282414231432132a0a24084ba43b84296a09492a38493a2538153a243a043a342a5b185b140b1b4814231432194b0b4909460a24084ba81ba43b84296a19492839083a2536042a8b1a5b184b140b1b481a341423194a0b4909460a940824084ba43b8a1b8429680b4a194a09484b140b1b481435194a0b4909460a94084baa1b4a094a0b354b140b1b48191b094a0b4909460a94084baa3b8a0b4908381538053a84285b184b142b1a0b140b194b0b4a0b490946084baa1b490838153805385b140b1))).map Grid.toRows)
private def box21995_15_gram268_run32 : Option (Grid 12) := box21995_15_gram268_run32Rows.map Grid.ofRows
private theorem box21995_15_gram268_run32_eq : (box21995_15_gram268_run0.bind (run row21995Orientation.signs 32 0x843282414231432132a0a24084ba43b84296a09492a38493a2538153a243a043a342a5b185b140b1b4814231432194b0b4909460a24084ba81ba43b84296a19492839083a2536042a8b1a5b184b140b1b481a341423194a0b4909460a940824084ba43b8a1b8429680b4a194a09484b140b1b481435194a0b4909460a94084baa1b4a094a0b354b140b1b48191b094a0b4909460a94084baa3b8a0b4908381538053a84285b184b142b1a0b140b194b0b4a0b490946084baa1b490838153805385b140b1)) = box21995_15_gram268_run32 := by decide +kernel

private def box21995_15_gram268_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram268_run32.bind (run row21995Orientation.signs 32 0x843282414231432132a0a24084ba43b84296a09492a38493a2538153a243a043a342a5b185b140b1b4814231432194b0b4909460a24084ba81ba43b84296a19492839083a2536042a8b1a5b184b140b1b481a341423194a0b4909460a940824084ba43b8a1b8429680b4a194a09484b140b1b481435194a0b4909460a94084baa1b4a094))).map Grid.toRows)
private def box21995_15_gram268_run64 : Option (Grid 12) := box21995_15_gram268_run64Rows.map Grid.ofRows
private theorem box21995_15_gram268_run64_eq : (box21995_15_gram268_run32.bind (run row21995Orientation.signs 32 0x843282414231432132a0a24084ba43b84296a09492a38493a2538153a243a043a342a5b185b140b1b4814231432194b0b4909460a24084ba81ba43b84296a19492839083a2536042a8b1a5b184b140b1b481a341423194a0b4909460a940824084ba43b8a1b8429680b4a194a09484b140b1b481435194a0b4909460a94084baa1b4a094)) = box21995_15_gram268_run64 := by decide +kernel

private def box21995_15_gram268_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram268_run64.bind (run row21995Orientation.signs 32 0x843282414231432132a0a24084ba43b84296a09492a38493a2538153a243a043a342a5b185b140b1b4814231432194b0b4909460a24084ba81ba43b84296a19492839083))).map Grid.toRows)
private def box21995_15_gram268_run96 : Option (Grid 12) := box21995_15_gram268_run96Rows.map Grid.ofRows
private theorem box21995_15_gram268_run96_eq : (box21995_15_gram268_run64.bind (run row21995Orientation.signs 32 0x843282414231432132a0a24084ba43b84296a09492a38493a2538153a243a043a342a5b185b140b1b4814231432194b0b4909460a24084ba81ba43b84296a19492839083)) = box21995_15_gram268_run96 := by decide +kernel

private def box21995_15_gram268_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram268_run96.bind (run row21995Orientation.signs 2 0x84328241))).map Grid.toRows)
private def box21995_15_gram268_run128 : Option (Grid 12) := box21995_15_gram268_run128Rows.map Grid.ofRows
private theorem box21995_15_gram268_run128_eq : (box21995_15_gram268_run96.bind (run row21995Orientation.signs 2 0x84328241)) = box21995_15_gram268_run128 := by decide +kernel

private theorem box21995_15_gram268_run : box21995_15_gram266_right.bind (run row21995Orientation.signs 130 0x843282414231432132a0a24084ba43b84296a09492a38493a2538153a243a043a342a5b185b140b1b4814231432194b0b4909460a24084ba81ba43b84296a19492839083a2536042a8b1a5b184b140b1b481a341423194a0b4909460a940824084ba43b8a1b8429680b4a194a09484b140b1b481435194a0b4909460a94084baa1b4a094a0b354b140b1b48191b094a0b4909460a94084baa3b8a0b4908381538053a84285b184b142b1a0b140b194b0b4a0b490946084baa1b490838153805385b140b194b0b4a0b49084909460a2b3a0b38493928390838153805385b140b143b0b4a0b4909460a3b898b3a0b3908381538053a8b285b1a0b140b1b351b251b051b4a0) = box21995_15_gram268_run128 :=
  run_from_eq row21995Orientation.signs 32 98 0x843282414231432132a0a24084ba43b84296a09492a38493a2538153a243a043a342a5b185b140b1b4814231432194b0b4909460a24084ba81ba43b84296a19492839083a2536042a8b1a5b184b140b1b481a341423194a0b4909460a940824084ba43b8a1b8429680b4a194a09484b140b1b481435194a0b4909460a94084baa1b4a094a0b354b140b1b48191b094a0b4909460a94084baa3b8a0b4908381538053a84285b184b142b1a0b140b194b0b4a0b490946084baa1b490838153805385b140b194b0b4a0b49084909460a2b3a0b38493928390838153805385b140b143b0b4a0b4909460a3b898b3a0b3908381538053a8b285b1a0b140b1b351b251b051b4a0 box21995_15_gram268_run0_eq (run_from_eq row21995Orientation.signs 32 66 0x843282414231432132a0a24084ba43b84296a09492a38493a2538153a243a043a342a5b185b140b1b4814231432194b0b4909460a24084ba81ba43b84296a19492839083a2536042a8b1a5b184b140b1b481a341423194a0b4909460a940824084ba43b8a1b8429680b4a194a09484b140b1b481435194a0b4909460a94084baa1b4a094a0b354b140b1b48191b094a0b4909460a94084baa3b8a0b4908381538053a84285b184b142b1a0b140b194b0b4a0b490946084baa1b490838153805385b140b1 box21995_15_gram268_run32_eq (run_from_eq row21995Orientation.signs 32 34 0x843282414231432132a0a24084ba43b84296a09492a38493a2538153a243a043a342a5b185b140b1b4814231432194b0b4909460a24084ba81ba43b84296a19492839083a2536042a8b1a5b184b140b1b481a341423194a0b4909460a940824084ba43b8a1b8429680b4a194a09484b140b1b481435194a0b4909460a94084baa1b4a094 box21995_15_gram268_run64_eq (run_from_eq row21995Orientation.signs 32 2 0x843282414231432132a0a24084ba43b84296a09492a38493a2538153a243a043a342a5b185b140b1b4814231432194b0b4909460a24084ba81ba43b84296a19492839083 box21995_15_gram268_run96_eq (box21995_15_gram268_run128_eq))))

def box21995_15_gram268 : Tree 12 := .close 130 0x843282414231432132a0a24084ba43b84296a09492a38493a2538153a243a043a342a5b185b140b1b4814231432194b0b4909460a24084ba81ba43b84296a19492839083a2536042a8b1a5b184b140b1b481a341423194a0b4909460a940824084ba43b8a1b8429680b4a194a09484b140b1b481435194a0b4909460a94084baa1b4a094a0b354b140b1b48191b094a0b4909460a94084baa3b8a0b4908381538053a84285b184b142b1a0b140b194b0b4a0b490946084baa1b490838153805385b140b194b0b4a0b49084909460a2b3a0b38493928390838153805385b140b143b0b4a0b4909460a3b898b3a0b3908381538053a8b285b1a0b140b1b351b251b051b4a0
private theorem box21995_15_gram268_checked : box21995_15_gram268.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram266_right = true :=
  Tree.checkToFrom_close_eq box21995_15_gram268_run (by decide +kernel)

def box21995_15_gram266 : Tree 12 := .split 31 0x40b1b4a0a1b8815385b140b1b4a040b1b4a040b1b4a0b4909460a0b39083825381538053a1323210a3b898b3a8b2a3b2a0b2a2b1b351b251b05121505310 1 11 (88635463576268) box21995_15_gram267 box21995_15_gram268
private theorem box21995_15_gram266_checked : box21995_15_gram266.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram258_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram266_run box21995_15_gram266_left_eq box21995_15_gram266_right_eq box21995_15_gram267_checked box21995_15_gram268_checked

def box21995_15_gram258 : Tree 12 := .split 0 0x0 0 5 (204326947865867) box21995_15_gram259 box21995_15_gram266
private theorem box21995_15_gram258_checked : box21995_15_gram258.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram250_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram258_run box21995_15_gram258_left_eq box21995_15_gram258_right_eq box21995_15_gram259_checked box21995_15_gram266_checked

def box21995_15_gram250 : Tree 12 := .split 2 0x80b1b051 1 11 (83293727974208) box21995_15_gram251 box21995_15_gram258
theorem box21995_15_gram250_checked : box21995_15_gram250.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram220_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram250_run box21995_15_gram250_left_eq box21995_15_gram250_right_eq box21995_15_gram251_checked box21995_15_gram258_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
