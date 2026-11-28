module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box06.Bounds

/-! # Gram checks for row 11986 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11986_6_gram10_run : box11986_6_gram0_right.bind (run row11986Orientation.signs 0 0x0) = box11986_6_gram0_right :=
  run_from_zero row11986Orientation.signs 0 box11986_6_gram0_right

private def box11986_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_6_gram0_right 0 0 0 5 (104161570402685) false).map Grid.toRows)
private def box11986_6_gram10_left : Option (Grid 12) := box11986_6_gram10_leftRows.map Grid.ofRows
private theorem box11986_6_gram10_left_eq : splitChild? row11986Orientation.signs box11986_6_gram0_right 0 0 0 5 (104161570402685) false = box11986_6_gram10_left := by decide +kernel

private def box11986_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_6_gram0_right 0 0 0 5 (104161570402685) true).map Grid.toRows)
private def box11986_6_gram10_right : Option (Grid 12) := box11986_6_gram10_rightRows.map Grid.ofRows
private theorem box11986_6_gram10_right_eq : splitChild? row11986Orientation.signs box11986_6_gram0_right 0 0 0 5 (104161570402685) true = box11986_6_gram10_right := by decide +kernel

private theorem box11986_6_gram11_run : box11986_6_gram10_left.bind (run row11986Orientation.signs 0 0x0) = box11986_6_gram10_left :=
  run_from_zero row11986Orientation.signs 0 box11986_6_gram10_left

private def box11986_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_6_gram10_left 0 0 0 10 (132309408610955) false).map Grid.toRows)
private def box11986_6_gram11_left : Option (Grid 12) := box11986_6_gram11_leftRows.map Grid.ofRows
private theorem box11986_6_gram11_left_eq : splitChild? row11986Orientation.signs box11986_6_gram10_left 0 0 0 10 (132309408610955) false = box11986_6_gram11_left := by decide +kernel

private def box11986_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_6_gram10_left 0 0 0 10 (132309408610955) true).map Grid.toRows)
private def box11986_6_gram11_right : Option (Grid 12) := box11986_6_gram11_rightRows.map Grid.ofRows
private theorem box11986_6_gram11_right_eq : splitChild? row11986Orientation.signs box11986_6_gram10_left 0 0 0 10 (132309408610955) true = box11986_6_gram11_right := by decide +kernel

private theorem box11986_6_gram12_run : box11986_6_gram11_left.bind (run row11986Orientation.signs 0 0x0) = box11986_6_gram11_left :=
  run_from_zero row11986Orientation.signs 0 box11986_6_gram11_left

private def box11986_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_6_gram11_left 0 0 0 5 (62112839244331) false).map Grid.toRows)
private def box11986_6_gram12_left : Option (Grid 12) := box11986_6_gram12_leftRows.map Grid.ofRows
private theorem box11986_6_gram12_left_eq : splitChild? row11986Orientation.signs box11986_6_gram11_left 0 0 0 5 (62112839244331) false = box11986_6_gram12_left := by decide +kernel

private def box11986_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_6_gram11_left 0 0 0 5 (62112839244331) true).map Grid.toRows)
private def box11986_6_gram12_right : Option (Grid 12) := box11986_6_gram12_rightRows.map Grid.ofRows
private theorem box11986_6_gram12_right_eq : splitChild? row11986Orientation.signs box11986_6_gram11_left 0 0 0 5 (62112839244331) true = box11986_6_gram12_right := by decide +kernel

private def box11986_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_6_gram12_left.bind (run row11986Orientation.signs 3 0x312021505130))).map Grid.toRows)
private def box11986_6_gram13_run0 : Option (Grid 12) := box11986_6_gram13_run0Rows.map Grid.ofRows
private theorem box11986_6_gram13_run0_eq : (box11986_6_gram12_left.bind (run row11986Orientation.signs 3 0x312021505130)) = box11986_6_gram13_run0 := by decide +kernel

private theorem box11986_6_gram13_run : box11986_6_gram12_left.bind (run row11986Orientation.signs 3 0x312021505130) = box11986_6_gram13_run0 :=
  box11986_6_gram13_run0_eq

def box11986_6_gram13 : Tree 12 := .close 3 0x312021505130
private theorem box11986_6_gram13_checked : box11986_6_gram13.checkToFrom row11986Orientation.signs (fun _ => false) box11986_6_gram12_left = true :=
  Tree.checkToFrom_close_eq box11986_6_gram13_run (by decide +kernel)

private def box11986_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_6_gram12_right.bind (run row11986Orientation.signs 32 0x905454a3958340539543504390a29342a04250425432a341403154a042a032a0a3504350a940a2405430431093a842977285a8759084927454a342a38073a75384537453a25382534253a0537053504390629271a341403184a054a042a032a0a3504350a940431074ba9174907454a3a753a253a053906292719071a941a3414031b480a3504350a13071304310321074bab0a8a87591a454a38073a7538453a0539172607270329271a941a3414031b480a3504350a1304310b0a87285a0539172a732a341403184a054a0a35043507130213043108453a2538253a053a341403154a043504310403154a0435043103210403154a04350213043103210403154a04350213043107253705382714051904154a0325021303210708591a481538053405154a0a350a15021505130))).map Grid.toRows)
private def box11986_6_gram14_run0 : Option (Grid 12) := box11986_6_gram14_run0Rows.map Grid.ofRows
private theorem box11986_6_gram14_run0_eq : (box11986_6_gram12_right.bind (run row11986Orientation.signs 32 0x905454a3958340539543504390a29342a04250425432a341403154a042a032a0a3504350a940a2405430431093a842977285a8759084927454a342a38073a75384537453a25382534253a0537053504390629271a341403184a054a042a032a0a3504350a940431074ba9174907454a3a753a253a053906292719071a941a3414031b480a3504350a13071304310321074bab0a8a87591a454a38073a7538453a0539172607270329271a941a3414031b480a3504350a1304310b0a87285a0539172a732a341403184a054a0a35043507130213043108453a2538253a053a341403154a043504310403154a0435043103210403154a04350213043103210403154a04350213043107253705382714051904154a0325021303210708591a481538053405154a0a350a15021505130)) = box11986_6_gram14_run0 := by decide +kernel

private def box11986_6_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_6_gram14_run0.bind (run row11986Orientation.signs 32 0x905454a3958340539543504390a29342a04250425432a341403154a042a032a0a3504350a940a2405430431093a842977285a8759084927454a342a38073a75384537453a25382534253a0537053504390629271a341403184a054a042a032a0a3504350a940431074ba9174907454a3a753a253a053906292719071a941a3414031b480a3504350a13071304310321074bab0a8a87591a454a38073a7538453a0539172607270329271a941a3414031b480a3504350a1304310b0a87285a0539172a732a341403184a054a0a35043507130213043108453a2538253a053a341403154a043504310403154a04350))).map Grid.toRows)
private def box11986_6_gram14_run32 : Option (Grid 12) := box11986_6_gram14_run32Rows.map Grid.ofRows
private theorem box11986_6_gram14_run32_eq : (box11986_6_gram14_run0.bind (run row11986Orientation.signs 32 0x905454a3958340539543504390a29342a04250425432a341403154a042a032a0a3504350a940a2405430431093a842977285a8759084927454a342a38073a75384537453a25382534253a0537053504390629271a341403184a054a042a032a0a3504350a940431074ba9174907454a3a753a253a053906292719071a941a3414031b480a3504350a13071304310321074bab0a8a87591a454a38073a7538453a0539172607270329271a941a3414031b480a3504350a1304310b0a87285a0539172a732a341403184a054a0a35043507130213043108453a2538253a053a341403154a043504310403154a04350)) = box11986_6_gram14_run32 := by decide +kernel

private def box11986_6_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_6_gram14_run32.bind (run row11986Orientation.signs 32 0x905454a3958340539543504390a29342a04250425432a341403154a042a032a0a3504350a940a2405430431093a842977285a8759084927454a342a38073a75384537453a25382534253a0537053504390629271a341403184a054a042a032a0a3504350a940431074ba9174907454a3a753a253a053906292719071a941a3414031b480a3504350a13071304310321074bab0a8a87591a454a38073a7538453a0539172607270329271a941a341))).map Grid.toRows)
private def box11986_6_gram14_run64 : Option (Grid 12) := box11986_6_gram14_run64Rows.map Grid.ofRows
private theorem box11986_6_gram14_run64_eq : (box11986_6_gram14_run32.bind (run row11986Orientation.signs 32 0x905454a3958340539543504390a29342a04250425432a341403154a042a032a0a3504350a940a2405430431093a842977285a8759084927454a342a38073a75384537453a25382534253a0537053504390629271a341403184a054a042a032a0a3504350a940431074ba9174907454a3a753a253a053906292719071a941a3414031b480a3504350a13071304310321074bab0a8a87591a454a38073a7538453a0539172607270329271a941a341)) = box11986_6_gram14_run64 := by decide +kernel

private def box11986_6_gram14_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_6_gram14_run64.bind (run row11986Orientation.signs 32 0x905454a3958340539543504390a29342a04250425432a341403154a042a032a0a3504350a940a2405430431093a842977285a8759084927454a342a38073a75384537453a25382534253a0537053504390629271a341403184a054a042a032a0a3504350a940431074ba91749074))).map Grid.toRows)
private def box11986_6_gram14_run96 : Option (Grid 12) := box11986_6_gram14_run96Rows.map Grid.ofRows
private theorem box11986_6_gram14_run96_eq : (box11986_6_gram14_run64.bind (run row11986Orientation.signs 32 0x905454a3958340539543504390a29342a04250425432a341403154a042a032a0a3504350a940a2405430431093a842977285a8759084927454a342a38073a75384537453a25382534253a0537053504390629271a341403184a054a042a032a0a3504350a940431074ba91749074)) = box11986_6_gram14_run96 := by decide +kernel

private def box11986_6_gram14_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_6_gram14_run96.bind (run row11986Orientation.signs 23 0x905454a3958340539543504390a29342a04250425432a341403154a042a032a0a3504350a940a2405430431093a8))).map Grid.toRows)
private def box11986_6_gram14_run128 : Option (Grid 12) := box11986_6_gram14_run128Rows.map Grid.ofRows
private theorem box11986_6_gram14_run128_eq : (box11986_6_gram14_run96.bind (run row11986Orientation.signs 23 0x905454a3958340539543504390a29342a04250425432a341403154a042a032a0a3504350a940a2405430431093a8)) = box11986_6_gram14_run128 := by decide +kernel

private theorem box11986_6_gram14_run : box11986_6_gram12_right.bind (run row11986Orientation.signs 151 0x905454a3958340539543504390a29342a04250425432a341403154a042a032a0a3504350a940a2405430431093a842977285a8759084927454a342a38073a75384537453a25382534253a0537053504390629271a341403184a054a042a032a0a3504350a940431074ba9174907454a3a753a253a053906292719071a941a3414031b480a3504350a13071304310321074bab0a8a87591a454a38073a7538453a0539172607270329271a941a3414031b480a3504350a1304310b0a87285a0539172a732a341403184a054a0a35043507130213043108453a2538253a053a341403154a043504310403154a0435043103210403154a04350213043103210403154a04350213043107253705382714051904154a0325021303210708591a481538053405154a0a350a15021505130) = box11986_6_gram14_run128 :=
  run_from_eq row11986Orientation.signs 32 119 0x905454a3958340539543504390a29342a04250425432a341403154a042a032a0a3504350a940a2405430431093a842977285a8759084927454a342a38073a75384537453a25382534253a0537053504390629271a341403184a054a042a032a0a3504350a940431074ba9174907454a3a753a253a053906292719071a941a3414031b480a3504350a13071304310321074bab0a8a87591a454a38073a7538453a0539172607270329271a941a3414031b480a3504350a1304310b0a87285a0539172a732a341403184a054a0a35043507130213043108453a2538253a053a341403154a043504310403154a0435043103210403154a04350213043103210403154a04350213043107253705382714051904154a0325021303210708591a481538053405154a0a350a15021505130 box11986_6_gram14_run0_eq (run_from_eq row11986Orientation.signs 32 87 0x905454a3958340539543504390a29342a04250425432a341403154a042a032a0a3504350a940a2405430431093a842977285a8759084927454a342a38073a75384537453a25382534253a0537053504390629271a341403184a054a042a032a0a3504350a940431074ba9174907454a3a753a253a053906292719071a941a3414031b480a3504350a13071304310321074bab0a8a87591a454a38073a7538453a0539172607270329271a941a3414031b480a3504350a1304310b0a87285a0539172a732a341403184a054a0a35043507130213043108453a2538253a053a341403154a043504310403154a04350 box11986_6_gram14_run32_eq (run_from_eq row11986Orientation.signs 32 55 0x905454a3958340539543504390a29342a04250425432a341403154a042a032a0a3504350a940a2405430431093a842977285a8759084927454a342a38073a75384537453a25382534253a0537053504390629271a341403184a054a042a032a0a3504350a940431074ba9174907454a3a753a253a053906292719071a941a3414031b480a3504350a13071304310321074bab0a8a87591a454a38073a7538453a0539172607270329271a941a341 box11986_6_gram14_run64_eq (run_from_eq row11986Orientation.signs 32 23 0x905454a3958340539543504390a29342a04250425432a341403154a042a032a0a3504350a940a2405430431093a842977285a8759084927454a342a38073a75384537453a25382534253a0537053504390629271a341403184a054a042a032a0a3504350a940431074ba91749074 box11986_6_gram14_run96_eq (box11986_6_gram14_run128_eq))))

def box11986_6_gram14 : Tree 12 := .close 151 0x905454a3958340539543504390a29342a04250425432a341403154a042a032a0a3504350a940a2405430431093a842977285a8759084927454a342a38073a75384537453a25382534253a0537053504390629271a341403184a054a042a032a0a3504350a940431074ba9174907454a3a753a253a053906292719071a941a3414031b480a3504350a13071304310321074bab0a8a87591a454a38073a7538453a0539172607270329271a941a3414031b480a3504350a1304310b0a87285a0539172a732a341403184a054a0a35043507130213043108453a2538253a053a341403154a043504310403154a0435043103210403154a04350213043103210403154a04350213043107253705382714051904154a0325021303210708591a481538053405154a0a350a15021505130
private theorem box11986_6_gram14_checked : box11986_6_gram14.checkToFrom row11986Orientation.signs (fun _ => false) box11986_6_gram12_right = true :=
  Tree.checkToFrom_close_eq box11986_6_gram14_run (by decide +kernel)

def box11986_6_gram12 : Tree 12 := .split 0 0x0 0 5 (62112839244331) box11986_6_gram13 box11986_6_gram14
private theorem box11986_6_gram12_checked : box11986_6_gram12.checkToFrom row11986Orientation.signs (fun _ => false) box11986_6_gram11_left = true :=
  Tree.checkToFrom_split_eq box11986_6_gram12_run box11986_6_gram12_left_eq box11986_6_gram12_right_eq box11986_6_gram13_checked box11986_6_gram14_checked

private theorem box11986_6_gram15_run : box11986_6_gram11_right.bind (run row11986Orientation.signs 0 0x0) = box11986_6_gram11_right :=
  run_from_zero row11986Orientation.signs 0 box11986_6_gram11_right

private def box11986_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_6_gram11_right 0 0 0 5 (62112839244331) false).map Grid.toRows)
private def box11986_6_gram15_left : Option (Grid 12) := box11986_6_gram15_leftRows.map Grid.ofRows
private theorem box11986_6_gram15_left_eq : splitChild? row11986Orientation.signs box11986_6_gram11_right 0 0 0 5 (62112839244331) false = box11986_6_gram15_left := by decide +kernel

private def box11986_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_6_gram11_right 0 0 0 5 (62112839244331) true).map Grid.toRows)
private def box11986_6_gram15_right : Option (Grid 12) := box11986_6_gram15_rightRows.map Grid.ofRows
private theorem box11986_6_gram15_right_eq : splitChild? row11986Orientation.signs box11986_6_gram11_right 0 0 0 5 (62112839244331) true = box11986_6_gram15_right := by decide +kernel

private def box11986_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_6_gram15_left.bind (run row11986Orientation.signs 2 0xa0515130))).map Grid.toRows)
private def box11986_6_gram16_run0 : Option (Grid 12) := box11986_6_gram16_run0Rows.map Grid.ofRows
private theorem box11986_6_gram16_run0_eq : (box11986_6_gram15_left.bind (run row11986Orientation.signs 2 0xa0515130)) = box11986_6_gram16_run0 := by decide +kernel

private theorem box11986_6_gram16_run : box11986_6_gram15_left.bind (run row11986Orientation.signs 2 0xa0515130) = box11986_6_gram16_run0 :=
  box11986_6_gram16_run0_eq

def box11986_6_gram16 : Tree 12 := .close 2 0xa0515130
private theorem box11986_6_gram16_checked : box11986_6_gram16.checkToFrom row11986Orientation.signs (fun _ => false) box11986_6_gram15_left = true :=
  Tree.checkToFrom_close_eq box11986_6_gram16_run (by decide +kernel)

private def box11986_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_6_gram15_right.bind (run row11986Orientation.signs 6 0xa150513050a1a051a1505130))).map Grid.toRows)
private def box11986_6_gram17_run0 : Option (Grid 12) := box11986_6_gram17_run0Rows.map Grid.ofRows
private theorem box11986_6_gram17_run0_eq : (box11986_6_gram15_right.bind (run row11986Orientation.signs 6 0xa150513050a1a051a1505130)) = box11986_6_gram17_run0 := by decide +kernel

private theorem box11986_6_gram17_run : box11986_6_gram15_right.bind (run row11986Orientation.signs 6 0xa150513050a1a051a1505130) = box11986_6_gram17_run0 :=
  box11986_6_gram17_run0_eq

def box11986_6_gram17 : Tree 12 := .close 6 0xa150513050a1a051a1505130
private theorem box11986_6_gram17_checked : box11986_6_gram17.checkToFrom row11986Orientation.signs (fun _ => false) box11986_6_gram15_right = true :=
  Tree.checkToFrom_close_eq box11986_6_gram17_run (by decide +kernel)

def box11986_6_gram15 : Tree 12 := .split 0 0x0 0 5 (62112839244331) box11986_6_gram16 box11986_6_gram17
private theorem box11986_6_gram15_checked : box11986_6_gram15.checkToFrom row11986Orientation.signs (fun _ => false) box11986_6_gram11_right = true :=
  Tree.checkToFrom_split_eq box11986_6_gram15_run box11986_6_gram15_left_eq box11986_6_gram15_right_eq box11986_6_gram16_checked box11986_6_gram17_checked

def box11986_6_gram11 : Tree 12 := .split 0 0x0 0 10 (132309408610955) box11986_6_gram12 box11986_6_gram15
private theorem box11986_6_gram11_checked : box11986_6_gram11.checkToFrom row11986Orientation.signs (fun _ => false) box11986_6_gram10_left = true :=
  Tree.checkToFrom_split_eq box11986_6_gram11_run box11986_6_gram11_left_eq box11986_6_gram11_right_eq box11986_6_gram12_checked box11986_6_gram15_checked

private def box11986_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_6_gram10_right.bind (run row11986Orientation.signs 1 0x7053))).map Grid.toRows)
private def box11986_6_gram18_run0 : Option (Grid 12) := box11986_6_gram18_run0Rows.map Grid.ofRows
private theorem box11986_6_gram18_run0_eq : (box11986_6_gram10_right.bind (run row11986Orientation.signs 1 0x7053)) = box11986_6_gram18_run0 := by decide +kernel

private theorem box11986_6_gram18_run : box11986_6_gram10_right.bind (run row11986Orientation.signs 1 0x7053) = box11986_6_gram18_run0 :=
  box11986_6_gram18_run0_eq

private def box11986_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_6_gram18_run0 0 0 0 10 (132309408610955) false).map Grid.toRows)
private def box11986_6_gram18_left : Option (Grid 12) := box11986_6_gram18_leftRows.map Grid.ofRows
private theorem box11986_6_gram18_left_eq : splitChild? row11986Orientation.signs box11986_6_gram18_run0 0 0 0 10 (132309408610955) false = box11986_6_gram18_left := by decide +kernel

private def box11986_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_6_gram18_run0 0 0 0 10 (132309408610955) true).map Grid.toRows)
private def box11986_6_gram18_right : Option (Grid 12) := box11986_6_gram18_rightRows.map Grid.ofRows
private theorem box11986_6_gram18_right_eq : splitChild? row11986Orientation.signs box11986_6_gram18_run0 0 0 0 10 (132309408610955) true = box11986_6_gram18_right := by decide +kernel

private def box11986_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_6_gram18_left.bind (run row11986Orientation.signs 2 0xa375a780))).map Grid.toRows)
private def box11986_6_gram19_run0 : Option (Grid 12) := box11986_6_gram19_run0Rows.map Grid.ofRows
private theorem box11986_6_gram19_run0_eq : (box11986_6_gram18_left.bind (run row11986Orientation.signs 2 0xa375a780)) = box11986_6_gram19_run0 := by decide +kernel

private theorem box11986_6_gram19_run : box11986_6_gram18_left.bind (run row11986Orientation.signs 2 0xa375a780) = box11986_6_gram19_run0 :=
  box11986_6_gram19_run0_eq

private def box11986_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_6_gram19_run0 0 0 0 5 (141904389958707) false).map Grid.toRows)
private def box11986_6_gram19_left : Option (Grid 12) := box11986_6_gram19_leftRows.map Grid.ofRows
private theorem box11986_6_gram19_left_eq : splitChild? row11986Orientation.signs box11986_6_gram19_run0 0 0 0 5 (141904389958707) false = box11986_6_gram19_left := by decide +kernel

private def box11986_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_6_gram19_run0 0 0 0 5 (141904389958707) true).map Grid.toRows)
private def box11986_6_gram19_right : Option (Grid 12) := box11986_6_gram19_rightRows.map Grid.ofRows
private theorem box11986_6_gram19_right_eq : splitChild? row11986Orientation.signs box11986_6_gram19_run0 0 0 0 5 (141904389958707) true = box11986_6_gram19_right := by decide +kernel

private theorem box11986_6_gram20_run : box11986_6_gram19_left.bind (run row11986Orientation.signs 0 0x0) = box11986_6_gram19_left :=
  run_from_zero row11986Orientation.signs 0 box11986_6_gram19_left

private def box11986_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_6_gram19_left 0 0 0 10 (95277145672911) false).map Grid.toRows)
private def box11986_6_gram20_left : Option (Grid 12) := box11986_6_gram20_leftRows.map Grid.ofRows
private theorem box11986_6_gram20_left_eq : splitChild? row11986Orientation.signs box11986_6_gram19_left 0 0 0 10 (95277145672911) false = box11986_6_gram20_left := by decide +kernel

private def box11986_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_6_gram19_left 0 0 0 10 (95277145672911) true).map Grid.toRows)
private def box11986_6_gram20_right : Option (Grid 12) := box11986_6_gram20_rightRows.map Grid.ofRows
private theorem box11986_6_gram20_right_eq : splitChild? row11986Orientation.signs box11986_6_gram19_left 0 0 0 10 (95277145672911) true = box11986_6_gram20_right := by decide +kernel

private def box11986_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_6_gram20_left.bind (run row11986Orientation.signs 32 0xb296b980b072b296b980b0724031b296b980b07243a0b296b9809072905292719580907121704310728591a4a9418253917232a081702170b0a870a5728590a4a753a253825340a182a032a0a250a130a310))).map Grid.toRows)
private def box11986_6_gram21_run0 : Option (Grid 12) := box11986_6_gram21_run0Rows.map Grid.ofRows
private theorem box11986_6_gram21_run0_eq : (box11986_6_gram20_left.bind (run row11986Orientation.signs 32 0xb296b980b072b296b980b0724031b296b980b07243a0b296b9809072905292719580907121704310728591a4a9418253917232a081702170b0a870a5728590a4a753a253825340a182a032a0a250a130a310)) = box11986_6_gram21_run0 := by decide +kernel

private def box11986_6_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_6_gram21_run0.bind (run row11986Orientation.signs 9 0xb296b980b072b296b980b0724031b296b980))).map Grid.toRows)
private def box11986_6_gram21_run32 : Option (Grid 12) := box11986_6_gram21_run32Rows.map Grid.ofRows
private theorem box11986_6_gram21_run32_eq : (box11986_6_gram21_run0.bind (run row11986Orientation.signs 9 0xb296b980b072b296b980b0724031b296b980)) = box11986_6_gram21_run32 := by decide +kernel

private theorem box11986_6_gram21_run : box11986_6_gram20_left.bind (run row11986Orientation.signs 41 0xb296b980b072b296b980b0724031b296b980b07243a0b296b9809072905292719580907121704310728591a4a9418253917232a081702170b0a870a5728590a4a753a253825340a182a032a0a250a130a310) = box11986_6_gram21_run32 :=
  run_from_eq row11986Orientation.signs 32 9 0xb296b980b072b296b980b0724031b296b980b07243a0b296b9809072905292719580907121704310728591a4a9418253917232a081702170b0a870a5728590a4a753a253825340a182a032a0a250a130a310 box11986_6_gram21_run0_eq (box11986_6_gram21_run32_eq)

private def box11986_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_6_gram21_run32 0 0 0 5 (123032980180696) false).map Grid.toRows)
private def box11986_6_gram21_left : Option (Grid 12) := box11986_6_gram21_leftRows.map Grid.ofRows
private theorem box11986_6_gram21_left_eq : splitChild? row11986Orientation.signs box11986_6_gram21_run32 0 0 0 5 (123032980180696) false = box11986_6_gram21_left := by decide +kernel

private def box11986_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_6_gram21_run32 0 0 0 5 (123032980180696) true).map Grid.toRows)
private def box11986_6_gram21_right : Option (Grid 12) := box11986_6_gram21_rightRows.map Grid.ofRows
private theorem box11986_6_gram21_right_eq : splitChild? row11986Orientation.signs box11986_6_gram21_run32 0 0 0 5 (123032980180696) true = box11986_6_gram21_right := by decide +kernel

private def box11986_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_6_gram21_left.bind (run row11986Orientation.signs 10 0xa094a08484a08490a980a9408053405154a05130))).map Grid.toRows)
private def box11986_6_gram22_run0 : Option (Grid 12) := box11986_6_gram22_run0Rows.map Grid.ofRows
private theorem box11986_6_gram22_run0_eq : (box11986_6_gram21_left.bind (run row11986Orientation.signs 10 0xa094a08484a08490a980a9408053405154a05130)) = box11986_6_gram22_run0 := by decide +kernel

private theorem box11986_6_gram22_run : box11986_6_gram21_left.bind (run row11986Orientation.signs 10 0xa094a08484a08490a980a9408053405154a05130) = box11986_6_gram22_run0 :=
  box11986_6_gram22_run0_eq

def box11986_6_gram22 : Tree 12 := .close 10 0xa094a08484a08490a980a9408053405154a05130
private theorem box11986_6_gram22_checked : box11986_6_gram22.checkToFrom row11986Orientation.signs (fun _ => false) box11986_6_gram21_left = true :=
  Tree.checkToFrom_close_eq box11986_6_gram22_run (by decide +kernel)

private def box11986_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_6_gram21_right.bind (run row11986Orientation.signs 16 0x7210219792b6b2857285b5a37183825381537053b372513232a0a350a2505130))).map Grid.toRows)
private def box11986_6_gram23_run0 : Option (Grid 12) := box11986_6_gram23_run0Rows.map Grid.ofRows
private theorem box11986_6_gram23_run0_eq : (box11986_6_gram21_right.bind (run row11986Orientation.signs 16 0x7210219792b6b2857285b5a37183825381537053b372513232a0a350a2505130)) = box11986_6_gram23_run0 := by decide +kernel

private theorem box11986_6_gram23_run : box11986_6_gram21_right.bind (run row11986Orientation.signs 16 0x7210219792b6b2857285b5a37183825381537053b372513232a0a350a2505130) = box11986_6_gram23_run0 :=
  box11986_6_gram23_run0_eq

def box11986_6_gram23 : Tree 12 := .close 16 0x7210219792b6b2857285b5a37183825381537053b372513232a0a350a2505130
private theorem box11986_6_gram23_checked : box11986_6_gram23.checkToFrom row11986Orientation.signs (fun _ => false) box11986_6_gram21_right = true :=
  Tree.checkToFrom_close_eq box11986_6_gram23_run (by decide +kernel)

def box11986_6_gram21 : Tree 12 := .split 41 0xb296b980b072b296b980b0724031b296b980b07243a0b296b9809072905292719580907121704310728591a4a9418253917232a081702170b0a870a5728590a4a753a253825340a182a032a0a250a130a310 0 5 (123032980180696) box11986_6_gram22 box11986_6_gram23
private theorem box11986_6_gram21_checked : box11986_6_gram21.checkToFrom row11986Orientation.signs (fun _ => false) box11986_6_gram20_left = true :=
  Tree.checkToFrom_split_eq box11986_6_gram21_run box11986_6_gram21_left_eq box11986_6_gram21_right_eq box11986_6_gram22_checked box11986_6_gram23_checked

private def box11986_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_6_gram20_right.bind (run row11986Orientation.signs 7 0xb0a8a875a753a31091a440a1a130))).map Grid.toRows)
private def box11986_6_gram24_run0 : Option (Grid 12) := box11986_6_gram24_run0Rows.map Grid.ofRows
private theorem box11986_6_gram24_run0_eq : (box11986_6_gram20_right.bind (run row11986Orientation.signs 7 0xb0a8a875a753a31091a440a1a130)) = box11986_6_gram24_run0 := by decide +kernel

private theorem box11986_6_gram24_run : box11986_6_gram20_right.bind (run row11986Orientation.signs 7 0xb0a8a875a753a31091a440a1a130) = box11986_6_gram24_run0 :=
  box11986_6_gram24_run0_eq

private def box11986_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_6_gram24_run0 0 0 0 5 (123032980180696) false).map Grid.toRows)
private def box11986_6_gram24_left : Option (Grid 12) := box11986_6_gram24_leftRows.map Grid.ofRows
private theorem box11986_6_gram24_left_eq : splitChild? row11986Orientation.signs box11986_6_gram24_run0 0 0 0 5 (123032980180696) false = box11986_6_gram24_left := by decide +kernel

private def box11986_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_6_gram24_run0 0 0 0 5 (123032980180696) true).map Grid.toRows)
private def box11986_6_gram24_right : Option (Grid 12) := box11986_6_gram24_rightRows.map Grid.ofRows
private theorem box11986_6_gram24_right_eq : splitChild? row11986Orientation.signs box11986_6_gram24_run0 0 0 0 5 (123032980180696) true = box11986_6_gram24_right := by decide +kernel

private def box11986_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_6_gram24_left.bind (run row11986Orientation.signs 32 0x3041435040989072927154a084ba728591a482534051a94154a0b480845032503210b0a890a882a5a875a753715380539172405154a051a0a350a250a15021505130))).map Grid.toRows)
private def box11986_6_gram25_run0 : Option (Grid 12) := box11986_6_gram25_run0Rows.map Grid.ofRows
private theorem box11986_6_gram25_run0_eq : (box11986_6_gram24_left.bind (run row11986Orientation.signs 32 0x3041435040989072927154a084ba728591a482534051a94154a0b480845032503210b0a890a882a5a875a753715380539172405154a051a0a350a250a15021505130)) = box11986_6_gram25_run0 := by decide +kernel

private def box11986_6_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_6_gram25_run0.bind (run row11986Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11986_6_gram25_run32 : Option (Grid 12) := box11986_6_gram25_run32Rows.map Grid.ofRows
private theorem box11986_6_gram25_run32_eq : (box11986_6_gram25_run0.bind (run row11986Orientation.signs 1 0x3041)) = box11986_6_gram25_run32 := by decide +kernel

private theorem box11986_6_gram25_run : box11986_6_gram24_left.bind (run row11986Orientation.signs 33 0x3041435040989072927154a084ba728591a482534051a94154a0b480845032503210b0a890a882a5a875a753715380539172405154a051a0a350a250a15021505130) = box11986_6_gram25_run32 :=
  run_from_eq row11986Orientation.signs 32 1 0x3041435040989072927154a084ba728591a482534051a94154a0b480845032503210b0a890a882a5a875a753715380539172405154a051a0a350a250a15021505130 box11986_6_gram25_run0_eq (box11986_6_gram25_run32_eq)

def box11986_6_gram25 : Tree 12 := .close 33 0x3041435040989072927154a084ba728591a482534051a94154a0b480845032503210b0a890a882a5a875a753715380539172405154a051a0a350a250a15021505130
private theorem box11986_6_gram25_checked : box11986_6_gram25.checkToFrom row11986Orientation.signs (fun _ => false) box11986_6_gram24_left = true :=
  Tree.checkToFrom_close_eq box11986_6_gram25_run (by decide +kernel)

private def box11986_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_6_gram24_right.bind (run row11986Orientation.signs 32 0xb296b970b072b296b970b072b296b970b072b296b970b07292719071b296b9809172907292719071217072858253917290728170217082a532a570539271a25021505130))).map Grid.toRows)
private def box11986_6_gram26_run0 : Option (Grid 12) := box11986_6_gram26_run0Rows.map Grid.ofRows
private theorem box11986_6_gram26_run0_eq : (box11986_6_gram24_right.bind (run row11986Orientation.signs 32 0xb296b970b072b296b970b072b296b970b072b296b970b07292719071b296b9809172907292719071217072858253917290728170217082a532a570539271a25021505130)) = box11986_6_gram26_run0 := by decide +kernel

private def box11986_6_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_6_gram26_run0.bind (run row11986Orientation.signs 2 0xb296b970))).map Grid.toRows)
private def box11986_6_gram26_run32 : Option (Grid 12) := box11986_6_gram26_run32Rows.map Grid.ofRows
private theorem box11986_6_gram26_run32_eq : (box11986_6_gram26_run0.bind (run row11986Orientation.signs 2 0xb296b970)) = box11986_6_gram26_run32 := by decide +kernel

private theorem box11986_6_gram26_run : box11986_6_gram24_right.bind (run row11986Orientation.signs 34 0xb296b970b072b296b970b072b296b970b072b296b970b07292719071b296b9809172907292719071217072858253917290728170217082a532a570539271a25021505130) = box11986_6_gram26_run32 :=
  run_from_eq row11986Orientation.signs 32 2 0xb296b970b072b296b970b072b296b970b072b296b970b07292719071b296b9809172907292719071217072858253917290728170217082a532a570539271a25021505130 box11986_6_gram26_run0_eq (box11986_6_gram26_run32_eq)

private def box11986_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_6_gram26_run32 0 0 0 10 (113793277141933) false).map Grid.toRows)
private def box11986_6_gram26_left : Option (Grid 12) := box11986_6_gram26_leftRows.map Grid.ofRows
private theorem box11986_6_gram26_left_eq : splitChild? row11986Orientation.signs box11986_6_gram26_run32 0 0 0 10 (113793277141933) false = box11986_6_gram26_left := by decide +kernel

private def box11986_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_6_gram26_run32 0 0 0 10 (113793277141933) true).map Grid.toRows)
private def box11986_6_gram26_right : Option (Grid 12) := box11986_6_gram26_rightRows.map Grid.ofRows
private theorem box11986_6_gram26_right_eq : splitChild? row11986Orientation.signs box11986_6_gram26_run32 0 0 0 10 (113793277141933) true = box11986_6_gram26_right := by decide +kernel

private def box11986_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_6_gram26_left.bind (run row11986Orientation.signs 20 0x92b69271b970b2702170b0a870a57285a87591a47183a75382538153b072a94132a051a0a350a130))).map Grid.toRows)
private def box11986_6_gram27_run0 : Option (Grid 12) := box11986_6_gram27_run0Rows.map Grid.ofRows
private theorem box11986_6_gram27_run0_eq : (box11986_6_gram26_left.bind (run row11986Orientation.signs 20 0x92b69271b970b2702170b0a870a57285a87591a47183a75382538153b072a94132a051a0a350a130)) = box11986_6_gram27_run0 := by decide +kernel

private theorem box11986_6_gram27_run : box11986_6_gram26_left.bind (run row11986Orientation.signs 20 0x92b69271b970b2702170b0a870a57285a87591a47183a75382538153b072a94132a051a0a350a130) = box11986_6_gram27_run0 :=
  box11986_6_gram27_run0_eq

def box11986_6_gram27 : Tree 12 := .close 20 0x92b69271b970b2702170b0a870a57285a87591a47183a75382538153b072a94132a051a0a350a130
private theorem box11986_6_gram27_checked : box11986_6_gram27.checkToFrom row11986Orientation.signs (fun _ => false) box11986_6_gram26_left = true :=
  Tree.checkToFrom_close_eq box11986_6_gram27_run (by decide +kernel)

private def box11986_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_6_gram26_right.bind (run row11986Orientation.signs 32 0xb052b270b520b0a8b8a7b5a7b2a7b29680a570a5a875a7b2b072b9629271b970b2702170b296b0729072b970b0a8b2967285a8757183a7538153b072907292719071b970a31082a5728591a451a48253b072a94132a0a250a130))).map Grid.toRows)
private def box11986_6_gram28_run0 : Option (Grid 12) := box11986_6_gram28_run0Rows.map Grid.ofRows
private theorem box11986_6_gram28_run0_eq : (box11986_6_gram26_right.bind (run row11986Orientation.signs 32 0xb052b270b520b0a8b8a7b5a7b2a7b29680a570a5a875a7b2b072b9629271b970b2702170b296b0729072b970b0a8b2967285a8757183a7538153b072907292719071b970a31082a5728591a451a48253b072a94132a0a250a130)) = box11986_6_gram28_run0 := by decide +kernel

private def box11986_6_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_6_gram28_run0.bind (run row11986Orientation.signs 13 0xb052b270b520b0a8b8a7b5a7b2a7b29680a570a5a875a7b2b072))).map Grid.toRows)
private def box11986_6_gram28_run32 : Option (Grid 12) := box11986_6_gram28_run32Rows.map Grid.ofRows
private theorem box11986_6_gram28_run32_eq : (box11986_6_gram28_run0.bind (run row11986Orientation.signs 13 0xb052b270b520b0a8b8a7b5a7b2a7b29680a570a5a875a7b2b072)) = box11986_6_gram28_run32 := by decide +kernel

private theorem box11986_6_gram28_run : box11986_6_gram26_right.bind (run row11986Orientation.signs 45 0xb052b270b520b0a8b8a7b5a7b2a7b29680a570a5a875a7b2b072b9629271b970b2702170b296b0729072b970b0a8b2967285a8757183a7538153b072907292719071b970a31082a5728591a451a48253b072a94132a0a250a130) = box11986_6_gram28_run32 :=
  run_from_eq row11986Orientation.signs 32 13 0xb052b270b520b0a8b8a7b5a7b2a7b29680a570a5a875a7b2b072b9629271b970b2702170b296b0729072b970b0a8b2967285a8757183a7538153b072907292719071b970a31082a5728591a451a48253b072a94132a0a250a130 box11986_6_gram28_run0_eq (box11986_6_gram28_run32_eq)

def box11986_6_gram28 : Tree 12 := .close 45 0xb052b270b520b0a8b8a7b5a7b2a7b29680a570a5a875a7b2b072b9629271b970b2702170b296b0729072b970b0a8b2967285a8757183a7538153b072907292719071b970a31082a5728591a451a48253b072a94132a0a250a130
private theorem box11986_6_gram28_checked : box11986_6_gram28.checkToFrom row11986Orientation.signs (fun _ => false) box11986_6_gram26_right = true :=
  Tree.checkToFrom_close_eq box11986_6_gram28_run (by decide +kernel)

def box11986_6_gram26 : Tree 12 := .split 34 0xb296b970b072b296b970b072b296b970b072b296b970b07292719071b296b9809172907292719071217072858253917290728170217082a532a570539271a25021505130 0 10 (113793277141933) box11986_6_gram27 box11986_6_gram28
private theorem box11986_6_gram26_checked : box11986_6_gram26.checkToFrom row11986Orientation.signs (fun _ => false) box11986_6_gram24_right = true :=
  Tree.checkToFrom_split_eq box11986_6_gram26_run box11986_6_gram26_left_eq box11986_6_gram26_right_eq box11986_6_gram27_checked box11986_6_gram28_checked

def box11986_6_gram24 : Tree 12 := .split 7 0xb0a8a875a753a31091a440a1a130 0 5 (123032980180696) box11986_6_gram25 box11986_6_gram26
private theorem box11986_6_gram24_checked : box11986_6_gram24.checkToFrom row11986Orientation.signs (fun _ => false) box11986_6_gram20_right = true :=
  Tree.checkToFrom_split_eq box11986_6_gram24_run box11986_6_gram24_left_eq box11986_6_gram24_right_eq box11986_6_gram25_checked box11986_6_gram26_checked

def box11986_6_gram20 : Tree 12 := .split 0 0x0 0 10 (95277145672911) box11986_6_gram21 box11986_6_gram24
private theorem box11986_6_gram20_checked : box11986_6_gram20.checkToFrom row11986Orientation.signs (fun _ => false) box11986_6_gram19_left = true :=
  Tree.checkToFrom_split_eq box11986_6_gram20_run box11986_6_gram20_left_eq box11986_6_gram20_right_eq box11986_6_gram21_checked box11986_6_gram24_checked

private def box11986_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_6_gram19_right.bind (run row11986Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11986_6_gram29_run0 : Option (Grid 12) := box11986_6_gram29_run0Rows.map Grid.ofRows
private theorem box11986_6_gram29_run0_eq : (box11986_6_gram19_right.bind (run row11986Orientation.signs 1 0x5130)) = box11986_6_gram29_run0 := by decide +kernel

private theorem box11986_6_gram29_run : box11986_6_gram19_right.bind (run row11986Orientation.signs 1 0x5130) = box11986_6_gram29_run0 :=
  box11986_6_gram29_run0_eq

def box11986_6_gram29 : Tree 12 := .close 1 0x5130
private theorem box11986_6_gram29_checked : box11986_6_gram29.checkToFrom row11986Orientation.signs (fun _ => false) box11986_6_gram19_right = true :=
  Tree.checkToFrom_close_eq box11986_6_gram29_run (by decide +kernel)

def box11986_6_gram19 : Tree 12 := .split 2 0xa375a780 0 5 (141904389958707) box11986_6_gram20 box11986_6_gram29
private theorem box11986_6_gram19_checked : box11986_6_gram19.checkToFrom row11986Orientation.signs (fun _ => false) box11986_6_gram18_left = true :=
  Tree.checkToFrom_split_eq box11986_6_gram19_run box11986_6_gram19_left_eq box11986_6_gram19_right_eq box11986_6_gram20_checked box11986_6_gram29_checked

private theorem box11986_6_gram30_run : box11986_6_gram18_right.bind (run row11986Orientation.signs 0 0x0) = box11986_6_gram18_right :=
  run_from_zero row11986Orientation.signs 0 box11986_6_gram18_right

private def box11986_6_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_6_gram18_right 0 0 0 5 (141904389958707) false).map Grid.toRows)
private def box11986_6_gram30_left : Option (Grid 12) := box11986_6_gram30_leftRows.map Grid.ofRows
private theorem box11986_6_gram30_left_eq : splitChild? row11986Orientation.signs box11986_6_gram18_right 0 0 0 5 (141904389958707) false = box11986_6_gram30_left := by decide +kernel

private def box11986_6_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_6_gram18_right 0 0 0 5 (141904389958707) true).map Grid.toRows)
private def box11986_6_gram30_right : Option (Grid 12) := box11986_6_gram30_rightRows.map Grid.ofRows
private theorem box11986_6_gram30_right_eq : splitChild? row11986Orientation.signs box11986_6_gram18_right 0 0 0 5 (141904389958707) true = box11986_6_gram30_right := by decide +kernel

private theorem box11986_6_gram31_run : box11986_6_gram30_left.bind (run row11986Orientation.signs 0 0x0) = box11986_6_gram30_left :=
  run_from_zero row11986Orientation.signs 0 box11986_6_gram30_left

private def box11986_6_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_6_gram30_left 0 0 0 10 (169341671548999) false).map Grid.toRows)
private def box11986_6_gram31_left : Option (Grid 12) := box11986_6_gram31_leftRows.map Grid.ofRows
private theorem box11986_6_gram31_left_eq : splitChild? row11986Orientation.signs box11986_6_gram30_left 0 0 0 10 (169341671548999) false = box11986_6_gram31_left := by decide +kernel

private def box11986_6_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_6_gram30_left 0 0 0 10 (169341671548999) true).map Grid.toRows)
private def box11986_6_gram31_right : Option (Grid 12) := box11986_6_gram31_rightRows.map Grid.ofRows
private theorem box11986_6_gram31_right_eq : splitChild? row11986Orientation.signs box11986_6_gram30_left 0 0 0 10 (169341671548999) true = box11986_6_gram31_right := by decide +kernel

private theorem box11986_6_gram32_run : box11986_6_gram31_left.bind (run row11986Orientation.signs 0 0x0) = box11986_6_gram31_left :=
  run_from_zero row11986Orientation.signs 0 box11986_6_gram31_left

private def box11986_6_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_6_gram31_left 0 0 0 5 (123032980180696) false).map Grid.toRows)
private def box11986_6_gram32_left : Option (Grid 12) := box11986_6_gram32_leftRows.map Grid.ofRows
private theorem box11986_6_gram32_left_eq : splitChild? row11986Orientation.signs box11986_6_gram31_left 0 0 0 5 (123032980180696) false = box11986_6_gram32_left := by decide +kernel

private def box11986_6_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_6_gram31_left 0 0 0 5 (123032980180696) true).map Grid.toRows)
private def box11986_6_gram32_right : Option (Grid 12) := box11986_6_gram32_rightRows.map Grid.ofRows
private theorem box11986_6_gram32_right_eq : splitChild? row11986Orientation.signs box11986_6_gram31_left 0 0 0 5 (123032980180696) true = box11986_6_gram32_right := by decide +kernel

private def box11986_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_6_gram32_left.bind (run row11986Orientation.signs 6 0x541040a554a150a1a1505130))).map Grid.toRows)
private def box11986_6_gram33_run0 : Option (Grid 12) := box11986_6_gram33_run0Rows.map Grid.ofRows
private theorem box11986_6_gram33_run0_eq : (box11986_6_gram32_left.bind (run row11986Orientation.signs 6 0x541040a554a150a1a1505130)) = box11986_6_gram33_run0 := by decide +kernel

private theorem box11986_6_gram33_run : box11986_6_gram32_left.bind (run row11986Orientation.signs 6 0x541040a554a150a1a1505130) = box11986_6_gram33_run0 :=
  box11986_6_gram33_run0_eq

def box11986_6_gram33 : Tree 12 := .close 6 0x541040a554a150a1a1505130
private theorem box11986_6_gram33_checked : box11986_6_gram33.checkToFrom row11986Orientation.signs (fun _ => false) box11986_6_gram32_left = true :=
  Tree.checkToFrom_close_eq box11986_6_gram33_run (by decide +kernel)

private def box11986_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_6_gram32_right.bind (run row11986Orientation.signs 32 0x40a5403154a0431040a5403154a0431040a5403154a0431040a5403154a0431040a5403154a0431040a5403154a0431040a5403154a08170431040a5705354a0a2505120))).map Grid.toRows)
private def box11986_6_gram34_run0 : Option (Grid 12) := box11986_6_gram34_run0Rows.map Grid.ofRows
private theorem box11986_6_gram34_run0_eq : (box11986_6_gram32_right.bind (run row11986Orientation.signs 32 0x40a5403154a0431040a5403154a0431040a5403154a0431040a5403154a0431040a5403154a0431040a5403154a0431040a5403154a08170431040a5705354a0a2505120)) = box11986_6_gram34_run0 := by decide +kernel

private def box11986_6_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_6_gram34_run0.bind (run row11986Orientation.signs 2 0x40a54031))).map Grid.toRows)
private def box11986_6_gram34_run32 : Option (Grid 12) := box11986_6_gram34_run32Rows.map Grid.ofRows
private theorem box11986_6_gram34_run32_eq : (box11986_6_gram34_run0.bind (run row11986Orientation.signs 2 0x40a54031)) = box11986_6_gram34_run32 := by decide +kernel

private theorem box11986_6_gram34_run : box11986_6_gram32_right.bind (run row11986Orientation.signs 34 0x40a5403154a0431040a5403154a0431040a5403154a0431040a5403154a0431040a5403154a0431040a5403154a0431040a5403154a08170431040a5705354a0a2505120) = box11986_6_gram34_run32 :=
  run_from_eq row11986Orientation.signs 32 2 0x40a5403154a0431040a5403154a0431040a5403154a0431040a5403154a0431040a5403154a0431040a5403154a0431040a5403154a08170431040a5705354a0a2505120 box11986_6_gram34_run0_eq (box11986_6_gram34_run32_eq)

private def box11986_6_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_6_gram34_run32 0 0 0 10 (150825540079977) false).map Grid.toRows)
private def box11986_6_gram34_left : Option (Grid 12) := box11986_6_gram34_leftRows.map Grid.ofRows
private theorem box11986_6_gram34_left_eq : splitChild? row11986Orientation.signs box11986_6_gram34_run32 0 0 0 10 (150825540079977) false = box11986_6_gram34_left := by decide +kernel

private def box11986_6_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_6_gram34_run32 0 0 0 10 (150825540079977) true).map Grid.toRows)
private def box11986_6_gram34_right : Option (Grid 12) := box11986_6_gram34_rightRows.map Grid.ofRows
private theorem box11986_6_gram34_right_eq : splitChild? row11986Orientation.signs box11986_6_gram34_run32 0 0 0 10 (150825540079977) true = box11986_6_gram34_right := by decide +kernel

private def box11986_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_6_gram34_left.bind (run row11986Orientation.signs 32 0x42b7b2967453b962b271927154a0b97042504310b29640a54375b1a4917471838153b4729071407154a042a0b9704297b29640a5917451747183745381539172907292719071407154a0b970431074ba40a59174517490747453407154a0b480431074ba40a574838453407154a0b480431084ba74ba84534071b480431084ba74ba40a554a384539072907140714351b48074ba54a37483a75384539172907292714351403184a0b480b0a842a540a5a875a37591a454a3a75384534351403184a054a051a021a0a780a250a130a3104310))).map Grid.toRows)
private def box11986_6_gram35_run0 : Option (Grid 12) := box11986_6_gram35_run0Rows.map Grid.ofRows
private theorem box11986_6_gram35_run0_eq : (box11986_6_gram34_left.bind (run row11986Orientation.signs 32 0x42b7b2967453b962b271927154a0b97042504310b29640a54375b1a4917471838153b4729071407154a042a0b9704297b29640a5917451747183745381539172907292719071407154a0b970431074ba40a59174517490747453407154a0b480431074ba40a574838453407154a0b480431084ba74ba84534071b480431084ba74ba40a554a384539072907140714351b48074ba54a37483a75384539172907292714351403184a0b480b0a842a540a5a875a37591a454a3a75384534351403184a054a051a021a0a780a250a130a3104310)) = box11986_6_gram35_run0 := by decide +kernel

private def box11986_6_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_6_gram35_run0.bind (run row11986Orientation.signs 32 0x42b7b2967453b962b271927154a0b97042504310b29640a54375b1a4917471838153b4729071407154a042a0b9704297b29640a5917451747183745381539172907292719071407154a0b970431074ba40a59174517490747453407154a0b480431074ba40a574838453407154a0b480431084ba74ba84534071b480431084ba74ba40a554a384539072907140714351b480))).map Grid.toRows)
private def box11986_6_gram35_run32 : Option (Grid 12) := box11986_6_gram35_run32Rows.map Grid.ofRows
private theorem box11986_6_gram35_run32_eq : (box11986_6_gram35_run0.bind (run row11986Orientation.signs 32 0x42b7b2967453b962b271927154a0b97042504310b29640a54375b1a4917471838153b4729071407154a042a0b9704297b29640a5917451747183745381539172907292719071407154a0b970431074ba40a59174517490747453407154a0b480431074ba40a574838453407154a0b480431084ba74ba84534071b480431084ba74ba40a554a384539072907140714351b480)) = box11986_6_gram35_run32 := by decide +kernel

private def box11986_6_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_6_gram35_run32.bind (run row11986Orientation.signs 32 0x42b7b2967453b962b271927154a0b97042504310b29640a54375b1a4917471838153b4729071407154a042a0b9704297b29640a5917451747183745381539172907292719071407154a0b970431074ba40a5))).map Grid.toRows)
private def box11986_6_gram35_run64 : Option (Grid 12) := box11986_6_gram35_run64Rows.map Grid.ofRows
private theorem box11986_6_gram35_run64_eq : (box11986_6_gram35_run32.bind (run row11986Orientation.signs 32 0x42b7b2967453b962b271927154a0b97042504310b29640a54375b1a4917471838153b4729071407154a042a0b9704297b29640a5917451747183745381539172907292719071407154a0b970431074ba40a5)) = box11986_6_gram35_run64 := by decide +kernel

private def box11986_6_gram35_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_6_gram35_run64.bind (run row11986Orientation.signs 9 0x42b7b2967453b962b271927154a0b9704250))).map Grid.toRows)
private def box11986_6_gram35_run96 : Option (Grid 12) := box11986_6_gram35_run96Rows.map Grid.ofRows
private theorem box11986_6_gram35_run96_eq : (box11986_6_gram35_run64.bind (run row11986Orientation.signs 9 0x42b7b2967453b962b271927154a0b9704250)) = box11986_6_gram35_run96 := by decide +kernel

private theorem box11986_6_gram35_run : box11986_6_gram34_left.bind (run row11986Orientation.signs 105 0x42b7b2967453b962b271927154a0b97042504310b29640a54375b1a4917471838153b4729071407154a042a0b9704297b29640a5917451747183745381539172907292719071407154a0b970431074ba40a59174517490747453407154a0b480431074ba40a574838453407154a0b480431084ba74ba84534071b480431084ba74ba40a554a384539072907140714351b48074ba54a37483a75384539172907292714351403184a0b480b0a842a540a5a875a37591a454a3a75384534351403184a054a051a021a0a780a250a130a3104310) = box11986_6_gram35_run96 :=
  run_from_eq row11986Orientation.signs 32 73 0x42b7b2967453b962b271927154a0b97042504310b29640a54375b1a4917471838153b4729071407154a042a0b9704297b29640a5917451747183745381539172907292719071407154a0b970431074ba40a59174517490747453407154a0b480431074ba40a574838453407154a0b480431084ba74ba84534071b480431084ba74ba40a554a384539072907140714351b48074ba54a37483a75384539172907292714351403184a0b480b0a842a540a5a875a37591a454a3a75384534351403184a054a051a021a0a780a250a130a3104310 box11986_6_gram35_run0_eq (run_from_eq row11986Orientation.signs 32 41 0x42b7b2967453b962b271927154a0b97042504310b29640a54375b1a4917471838153b4729071407154a042a0b9704297b29640a5917451747183745381539172907292719071407154a0b970431074ba40a59174517490747453407154a0b480431074ba40a574838453407154a0b480431084ba74ba84534071b480431084ba74ba40a554a384539072907140714351b480 box11986_6_gram35_run32_eq (run_from_eq row11986Orientation.signs 32 9 0x42b7b2967453b962b271927154a0b97042504310b29640a54375b1a4917471838153b4729071407154a042a0b9704297b29640a5917451747183745381539172907292719071407154a0b970431074ba40a5 box11986_6_gram35_run64_eq (box11986_6_gram35_run96_eq)))

def box11986_6_gram35 : Tree 12 := .close 105 0x42b7b2967453b962b271927154a0b97042504310b29640a54375b1a4917471838153b4729071407154a042a0b9704297b29640a5917451747183745381539172907292719071407154a0b970431074ba40a59174517490747453407154a0b480431074ba40a574838453407154a0b480431084ba74ba84534071b480431084ba74ba40a554a384539072907140714351b48074ba54a37483a75384539172907292714351403184a0b480b0a842a540a5a875a37591a454a3a75384534351403184a054a051a021a0a780a250a130a3104310
private theorem box11986_6_gram35_checked : box11986_6_gram35.checkToFrom row11986Orientation.signs (fun _ => false) box11986_6_gram34_left = true :=
  Tree.checkToFrom_close_eq box11986_6_gram35_run (by decide +kernel)

private def box11986_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_6_gram34_right.bind (run row11986Orientation.signs 32 0xba74a753745354a0b470a3407410431074ba40717041b47074ba40a554a3a753b470a310431074ba40a5a375a15454a3a7837453403154a051a0b4807410a3104310b0a840a5a15454a3748384534351403154a051a0a120a3104310))).map Grid.toRows)
private def box11986_6_gram36_run0 : Option (Grid 12) := box11986_6_gram36_run0Rows.map Grid.ofRows
private theorem box11986_6_gram36_run0_eq : (box11986_6_gram34_right.bind (run row11986Orientation.signs 32 0xba74a753745354a0b470a3407410431074ba40717041b47074ba40a554a3a753b470a310431074ba40a5a375a15454a3a7837453403154a051a0b4807410a3104310b0a840a5a15454a3748384534351403154a051a0a120a3104310)) = box11986_6_gram36_run0 := by decide +kernel

private def box11986_6_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_6_gram36_run0.bind (run row11986Orientation.signs 14 0xba74a753745354a0b470a3407410431074ba40717041b47074ba40a5))).map Grid.toRows)
private def box11986_6_gram36_run32 : Option (Grid 12) := box11986_6_gram36_run32Rows.map Grid.ofRows
private theorem box11986_6_gram36_run32_eq : (box11986_6_gram36_run0.bind (run row11986Orientation.signs 14 0xba74a753745354a0b470a3407410431074ba40717041b47074ba40a5)) = box11986_6_gram36_run32 := by decide +kernel

private theorem box11986_6_gram36_run : box11986_6_gram34_right.bind (run row11986Orientation.signs 46 0xba74a753745354a0b470a3407410431074ba40717041b47074ba40a554a3a753b470a310431074ba40a5a375a15454a3a7837453403154a051a0b4807410a3104310b0a840a5a15454a3748384534351403154a051a0a120a3104310) = box11986_6_gram36_run32 :=
  run_from_eq row11986Orientation.signs 32 14 0xba74a753745354a0b470a3407410431074ba40717041b47074ba40a554a3a753b470a310431074ba40a5a375a15454a3a7837453403154a051a0b4807410a3104310b0a840a5a15454a3748384534351403154a051a0a120a3104310 box11986_6_gram36_run0_eq (box11986_6_gram36_run32_eq)

def box11986_6_gram36 : Tree 12 := .close 46 0xba74a753745354a0b470a3407410431074ba40717041b47074ba40a554a3a753b470a310431074ba40a5a375a15454a3a7837453403154a051a0b4807410a3104310b0a840a5a15454a3748384534351403154a051a0a120a3104310
private theorem box11986_6_gram36_checked : box11986_6_gram36.checkToFrom row11986Orientation.signs (fun _ => false) box11986_6_gram34_right = true :=
  Tree.checkToFrom_close_eq box11986_6_gram36_run (by decide +kernel)

def box11986_6_gram34 : Tree 12 := .split 34 0x40a5403154a0431040a5403154a0431040a5403154a0431040a5403154a0431040a5403154a0431040a5403154a0431040a5403154a08170431040a5705354a0a2505120 0 10 (150825540079977) box11986_6_gram35 box11986_6_gram36
private theorem box11986_6_gram34_checked : box11986_6_gram34.checkToFrom row11986Orientation.signs (fun _ => false) box11986_6_gram32_right = true :=
  Tree.checkToFrom_split_eq box11986_6_gram34_run box11986_6_gram34_left_eq box11986_6_gram34_right_eq box11986_6_gram35_checked box11986_6_gram36_checked

def box11986_6_gram32 : Tree 12 := .split 0 0x0 0 5 (123032980180696) box11986_6_gram33 box11986_6_gram34
private theorem box11986_6_gram32_checked : box11986_6_gram32.checkToFrom row11986Orientation.signs (fun _ => false) box11986_6_gram31_left = true :=
  Tree.checkToFrom_split_eq box11986_6_gram32_run box11986_6_gram32_left_eq box11986_6_gram32_right_eq box11986_6_gram33_checked box11986_6_gram34_checked

private def box11986_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_6_gram31_right.bind (run row11986Orientation.signs 32 0xb0a840a55483845380434031431084ba40a554834031b480431084ba40a5548384534031b480431084ba40a5548384534031b480431084ba40a584534031b480431054ba40a584534031b480431084ba54ba40a584534031b480431054ba40a584534031b480431054ba84534031b480431084534031431040314310b0a840a5))).map Grid.toRows)
private def box11986_6_gram37_run0 : Option (Grid 12) := box11986_6_gram37_run0Rows.map Grid.ofRows
private theorem box11986_6_gram37_run0_eq : (box11986_6_gram31_right.bind (run row11986Orientation.signs 32 0xb0a840a55483845380434031431084ba40a554834031b480431084ba40a5548384534031b480431084ba40a5548384534031b480431084ba40a584534031b480431054ba40a584534031b480431084ba54ba40a584534031b480431054ba40a584534031b480431054ba84534031b480431084534031431040314310b0a840a5)) = box11986_6_gram37_run0 := by decide +kernel

private def box11986_6_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_6_gram37_run0.bind (run row11986Orientation.signs 32 0xb0a840a55483845380434031431084ba40a554834031b480431084ba40a5548384534031b480431084ba40a5548384534031b480431084ba40a584534031b480))).map Grid.toRows)
private def box11986_6_gram37_run32 : Option (Grid 12) := box11986_6_gram37_run32Rows.map Grid.ofRows
private theorem box11986_6_gram37_run32_eq : (box11986_6_gram37_run0.bind (run row11986Orientation.signs 32 0xb0a840a55483845380434031431084ba40a554834031b480431084ba40a5548384534031b480431084ba40a5548384534031b480431084ba40a584534031b480)) = box11986_6_gram37_run32 := by decide +kernel

private theorem box11986_6_gram37_run : box11986_6_gram31_right.bind (run row11986Orientation.signs 64 0xb0a840a55483845380434031431084ba40a554834031b480431084ba40a5548384534031b480431084ba40a5548384534031b480431084ba40a584534031b480431054ba40a584534031b480431084ba54ba40a584534031b480431054ba40a584534031b480431054ba84534031b480431084534031431040314310b0a840a5) = box11986_6_gram37_run32 :=
  run_from_eq row11986Orientation.signs 32 32 0xb0a840a55483845380434031431084ba40a554834031b480431084ba40a5548384534031b480431084ba40a5548384534031b480431084ba40a584534031b480431054ba40a584534031b480431084ba54ba40a584534031b480431054ba40a584534031b480431054ba84534031b480431084534031431040314310b0a840a5 box11986_6_gram37_run0_eq (box11986_6_gram37_run32_eq)

private def box11986_6_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_6_gram37_run32 0 0 0 10 (187857803018021) false).map Grid.toRows)
private def box11986_6_gram37_left : Option (Grid 12) := box11986_6_gram37_leftRows.map Grid.ofRows
private theorem box11986_6_gram37_left_eq : splitChild? row11986Orientation.signs box11986_6_gram37_run32 0 0 0 10 (187857803018021) false = box11986_6_gram37_left := by decide +kernel

private def box11986_6_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_6_gram37_run32 0 0 0 10 (187857803018021) true).map Grid.toRows)
private def box11986_6_gram37_right : Option (Grid 12) := box11986_6_gram37_rightRows.map Grid.ofRows
private theorem box11986_6_gram37_right_eq : splitChild? row11986Orientation.signs box11986_6_gram37_run32 0 0 0 10 (187857803018021) true = box11986_6_gram37_right := by decide +kernel

private def box11986_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_6_gram37_left.bind (run row11986Orientation.signs 13 0x704174b0b0a840a5b084748354837083845380434031b4804310))).map Grid.toRows)
private def box11986_6_gram38_run0 : Option (Grid 12) := box11986_6_gram38_run0Rows.map Grid.ofRows
private theorem box11986_6_gram38_run0_eq : (box11986_6_gram37_left.bind (run row11986Orientation.signs 13 0x704174b0b0a840a5b084748354837083845380434031b4804310)) = box11986_6_gram38_run0 := by decide +kernel

private theorem box11986_6_gram38_run : box11986_6_gram37_left.bind (run row11986Orientation.signs 13 0x704174b0b0a840a5b084748354837083845380434031b4804310) = box11986_6_gram38_run0 :=
  box11986_6_gram38_run0_eq

def box11986_6_gram38 : Tree 12 := .close 13 0x704174b0b0a840a5b084748354837083845380434031b4804310
private theorem box11986_6_gram38_checked : box11986_6_gram38.checkToFrom row11986Orientation.signs (fun _ => false) box11986_6_gram37_left = true :=
  Tree.checkToFrom_close_eq box11986_6_gram38_run (by decide +kernel)

private def box11986_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_6_gram37_right.bind (run row11986Orientation.signs 5 0x40a550a4548340314310))).map Grid.toRows)
private def box11986_6_gram39_run0 : Option (Grid 12) := box11986_6_gram39_run0Rows.map Grid.ofRows
private theorem box11986_6_gram39_run0_eq : (box11986_6_gram37_right.bind (run row11986Orientation.signs 5 0x40a550a4548340314310)) = box11986_6_gram39_run0 := by decide +kernel

private theorem box11986_6_gram39_run : box11986_6_gram37_right.bind (run row11986Orientation.signs 5 0x40a550a4548340314310) = box11986_6_gram39_run0 :=
  box11986_6_gram39_run0_eq

def box11986_6_gram39 : Tree 12 := .close 5 0x40a550a4548340314310
private theorem box11986_6_gram39_checked : box11986_6_gram39.checkToFrom row11986Orientation.signs (fun _ => false) box11986_6_gram37_right = true :=
  Tree.checkToFrom_close_eq box11986_6_gram39_run (by decide +kernel)

def box11986_6_gram37 : Tree 12 := .split 64 0xb0a840a55483845380434031431084ba40a554834031b480431084ba40a5548384534031b480431084ba40a5548384534031b480431084ba40a584534031b480431054ba40a584534031b480431084ba54ba40a584534031b480431054ba40a584534031b480431054ba84534031b480431084534031431040314310b0a840a5 0 10 (187857803018021) box11986_6_gram38 box11986_6_gram39
private theorem box11986_6_gram37_checked : box11986_6_gram37.checkToFrom row11986Orientation.signs (fun _ => false) box11986_6_gram31_right = true :=
  Tree.checkToFrom_split_eq box11986_6_gram37_run box11986_6_gram37_left_eq box11986_6_gram37_right_eq box11986_6_gram38_checked box11986_6_gram39_checked

def box11986_6_gram31 : Tree 12 := .split 0 0x0 0 10 (169341671548999) box11986_6_gram32 box11986_6_gram37
private theorem box11986_6_gram31_checked : box11986_6_gram31.checkToFrom row11986Orientation.signs (fun _ => false) box11986_6_gram30_left = true :=
  Tree.checkToFrom_split_eq box11986_6_gram31_run box11986_6_gram31_left_eq box11986_6_gram31_right_eq box11986_6_gram32_checked box11986_6_gram37_checked

private def box11986_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_6_gram30_right.bind (run row11986Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11986_6_gram40_run0 : Option (Grid 12) := box11986_6_gram40_run0Rows.map Grid.ofRows
private theorem box11986_6_gram40_run0_eq : (box11986_6_gram30_right.bind (run row11986Orientation.signs 1 0x5130)) = box11986_6_gram40_run0 := by decide +kernel

private theorem box11986_6_gram40_run : box11986_6_gram30_right.bind (run row11986Orientation.signs 1 0x5130) = box11986_6_gram40_run0 :=
  box11986_6_gram40_run0_eq

def box11986_6_gram40 : Tree 12 := .close 1 0x5130
private theorem box11986_6_gram40_checked : box11986_6_gram40.checkToFrom row11986Orientation.signs (fun _ => false) box11986_6_gram30_right = true :=
  Tree.checkToFrom_close_eq box11986_6_gram40_run (by decide +kernel)

def box11986_6_gram30 : Tree 12 := .split 0 0x0 0 5 (141904389958707) box11986_6_gram31 box11986_6_gram40
private theorem box11986_6_gram30_checked : box11986_6_gram30.checkToFrom row11986Orientation.signs (fun _ => false) box11986_6_gram18_right = true :=
  Tree.checkToFrom_split_eq box11986_6_gram30_run box11986_6_gram30_left_eq box11986_6_gram30_right_eq box11986_6_gram31_checked box11986_6_gram40_checked

def box11986_6_gram18 : Tree 12 := .split 1 0x7053 0 10 (132309408610955) box11986_6_gram19 box11986_6_gram30
private theorem box11986_6_gram18_checked : box11986_6_gram18.checkToFrom row11986Orientation.signs (fun _ => false) box11986_6_gram10_right = true :=
  Tree.checkToFrom_split_eq box11986_6_gram18_run box11986_6_gram18_left_eq box11986_6_gram18_right_eq box11986_6_gram19_checked box11986_6_gram30_checked

def box11986_6_gram10 : Tree 12 := .split 0 0x0 0 5 (104161570402685) box11986_6_gram11 box11986_6_gram18
theorem box11986_6_gram10_checked : box11986_6_gram10.checkToFrom row11986Orientation.signs (fun _ => false) box11986_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box11986_6_gram10_run box11986_6_gram10_left_eq box11986_6_gram10_right_eq box11986_6_gram11_checked box11986_6_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
