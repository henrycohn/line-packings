module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box08.Bounds

/-! # Gram checks for row 11986 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11986_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram8_left.bind (run row11986Orientation.signs 2 0x21303270))).map Grid.toRows)
private def box11986_8_gram9_run0 : Option (Grid 12) := box11986_8_gram9_run0Rows.map Grid.ofRows
private theorem box11986_8_gram9_run0_eq : (box11986_8_gram8_left.bind (run row11986Orientation.signs 2 0x21303270)) = box11986_8_gram9_run0 := by decide +kernel

private theorem box11986_8_gram9_run : box11986_8_gram8_left.bind (run row11986Orientation.signs 2 0x21303270) = box11986_8_gram9_run0 :=
  box11986_8_gram9_run0_eq

private def box11986_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_8_gram9_run0 0 0 0 10 (133777499562586) false).map Grid.toRows)
private def box11986_8_gram9_left : Option (Grid 12) := box11986_8_gram9_leftRows.map Grid.ofRows
private theorem box11986_8_gram9_left_eq : splitChild? row11986Orientation.signs box11986_8_gram9_run0 0 0 0 10 (133777499562586) false = box11986_8_gram9_left := by decide +kernel

private def box11986_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_8_gram9_run0 0 0 0 10 (133777499562586) true).map Grid.toRows)
private def box11986_8_gram9_right : Option (Grid 12) := box11986_8_gram9_rightRows.map Grid.ofRows
private theorem box11986_8_gram9_right_eq : splitChild? row11986Orientation.signs box11986_8_gram9_run0 0 0 0 10 (133777499562586) true = box11986_8_gram9_right := by decide +kernel

private theorem box11986_8_gram10_run : box11986_8_gram9_left.bind (run row11986Orientation.signs 0 0x0) = box11986_8_gram9_left :=
  run_from_zero row11986Orientation.signs 0 box11986_8_gram9_left

private def box11986_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_8_gram9_left 0 0 0 5 (63016036071739) false).map Grid.toRows)
private def box11986_8_gram10_left : Option (Grid 12) := box11986_8_gram10_leftRows.map Grid.ofRows
private theorem box11986_8_gram10_left_eq : splitChild? row11986Orientation.signs box11986_8_gram9_left 0 0 0 5 (63016036071739) false = box11986_8_gram10_left := by decide +kernel

private def box11986_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_8_gram9_left 0 0 0 5 (63016036071739) true).map Grid.toRows)
private def box11986_8_gram10_right : Option (Grid 12) := box11986_8_gram10_rightRows.map Grid.ofRows
private theorem box11986_8_gram10_right_eq : splitChild? row11986Orientation.signs box11986_8_gram9_left 0 0 0 5 (63016036071739) true = box11986_8_gram10_right := by decide +kernel

private def box11986_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram10_left.bind (run row11986Orientation.signs 3 0x312021505130))).map Grid.toRows)
private def box11986_8_gram11_run0 : Option (Grid 12) := box11986_8_gram11_run0Rows.map Grid.ofRows
private theorem box11986_8_gram11_run0_eq : (box11986_8_gram10_left.bind (run row11986Orientation.signs 3 0x312021505130)) = box11986_8_gram11_run0 := by decide +kernel

private theorem box11986_8_gram11_run : box11986_8_gram10_left.bind (run row11986Orientation.signs 3 0x312021505130) = box11986_8_gram11_run0 :=
  box11986_8_gram11_run0_eq

def box11986_8_gram11 : Tree 12 := .close 3 0x312021505130
private theorem box11986_8_gram11_checked : box11986_8_gram11.checkToFrom row11986Orientation.signs (fun _ => false) box11986_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box11986_8_gram11_run (by decide +kernel)

private def box11986_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram10_right.bind (run row11986Orientation.signs 32 0x403143504310403154a043504310403154a043504310403154a043504310403154a043504310403154a043504310403154a043504310403154a043504310405154a091726072513290714051904154a071302130728591a480738253705351328271405154a0a180325021303210708581538053405121505130))).map Grid.toRows)
private def box11986_8_gram12_run0 : Option (Grid 12) := box11986_8_gram12_run0Rows.map Grid.ofRows
private theorem box11986_8_gram12_run0_eq : (box11986_8_gram10_right.bind (run row11986Orientation.signs 32 0x403143504310403154a043504310403154a043504310403154a043504310403154a043504310403154a043504310403154a043504310403154a043504310405154a091726072513290714051904154a071302130728591a480738253705351328271405154a0a180325021303210708581538053405121505130)) = box11986_8_gram12_run0 := by decide +kernel

private def box11986_8_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram12_run0.bind (run row11986Orientation.signs 29 0x403143504310403154a043504310403154a043504310403154a043504310403154a043504310403154a043504310403154a043504310403154a0))).map Grid.toRows)
private def box11986_8_gram12_run32 : Option (Grid 12) := box11986_8_gram12_run32Rows.map Grid.ofRows
private theorem box11986_8_gram12_run32_eq : (box11986_8_gram12_run0.bind (run row11986Orientation.signs 29 0x403143504310403154a043504310403154a043504310403154a043504310403154a043504310403154a043504310403154a043504310403154a0)) = box11986_8_gram12_run32 := by decide +kernel

private theorem box11986_8_gram12_run : box11986_8_gram10_right.bind (run row11986Orientation.signs 61 0x403143504310403154a043504310403154a043504310403154a043504310403154a043504310403154a043504310403154a043504310403154a043504310405154a091726072513290714051904154a071302130728591a480738253705351328271405154a0a180325021303210708581538053405121505130) = box11986_8_gram12_run32 :=
  run_from_eq row11986Orientation.signs 32 29 0x403143504310403154a043504310403154a043504310403154a043504310403154a043504310403154a043504310403154a043504310403154a043504310405154a091726072513290714051904154a071302130728591a480738253705351328271405154a0a180325021303210708581538053405121505130 box11986_8_gram12_run0_eq (box11986_8_gram12_run32_eq)

private def box11986_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_8_gram12_run32 0 0 0 10 (97109846193425) false).map Grid.toRows)
private def box11986_8_gram12_left : Option (Grid 12) := box11986_8_gram12_leftRows.map Grid.ofRows
private theorem box11986_8_gram12_left_eq : splitChild? row11986Orientation.signs box11986_8_gram12_run32 0 0 0 10 (97109846193425) false = box11986_8_gram12_left := by decide +kernel

private def box11986_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_8_gram12_run32 0 0 0 10 (97109846193425) true).map Grid.toRows)
private def box11986_8_gram12_right : Option (Grid 12) := box11986_8_gram12_rightRows.map Grid.ofRows
private theorem box11986_8_gram12_right_eq : splitChild? row11986Orientation.signs box11986_8_gram12_run32 0 0 0 10 (97109846193425) true = box11986_8_gram12_right := by decide +kernel

private def box11986_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram12_left.bind (run row11986Orientation.signs 32 0x3094935454a393a290629532a341403132a0a3504350a940a2405430431093a890a8429792857285a875609454a38073a7537453a2538253a0537053a94395435043937290629271a341403154a032a0a35043505430713021306420431074ba93a842977285a87591849084a75384537453a2538253425370535043a341403184a054a042a032a0b4804350a9407430431074bab0a8908480738453a253906270329271a941a341403184a054a032a04350a1304310a87581949184a7538453a253403184a054a043a081a0a780a350a3104310))).map Grid.toRows)
private def box11986_8_gram13_run0 : Option (Grid 12) := box11986_8_gram13_run0Rows.map Grid.ofRows
private theorem box11986_8_gram13_run0_eq : (box11986_8_gram12_left.bind (run row11986Orientation.signs 32 0x3094935454a393a290629532a341403132a0a3504350a940a2405430431093a890a8429792857285a875609454a38073a7537453a2538253a0537053a94395435043937290629271a341403154a032a0a35043505430713021306420431074ba93a842977285a87591849084a75384537453a2538253425370535043a341403184a054a042a032a0b4804350a9407430431074bab0a8908480738453a253906270329271a941a341403184a054a032a04350a1304310a87581949184a7538453a253403184a054a043a081a0a780a350a3104310)) = box11986_8_gram13_run0 := by decide +kernel

private def box11986_8_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram13_run0.bind (run row11986Orientation.signs 32 0x3094935454a393a290629532a341403132a0a3504350a940a2405430431093a890a8429792857285a875609454a38073a7537453a2538253a0537053a94395435043937290629271a341403154a032a0a35043505430713021306420431074ba93a842977285a87591849084a75384537453a2538253425370535043a341403184a054a042a032a0b4804350a9407430431074ba))).map Grid.toRows)
private def box11986_8_gram13_run32 : Option (Grid 12) := box11986_8_gram13_run32Rows.map Grid.ofRows
private theorem box11986_8_gram13_run32_eq : (box11986_8_gram13_run0.bind (run row11986Orientation.signs 32 0x3094935454a393a290629532a341403132a0a3504350a940a2405430431093a890a8429792857285a875609454a38073a7537453a2538253a0537053a94395435043937290629271a341403154a032a0a35043505430713021306420431074ba93a842977285a87591849084a75384537453a2538253425370535043a341403184a054a042a032a0b4804350a9407430431074ba)) = box11986_8_gram13_run32 := by decide +kernel

private def box11986_8_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram13_run32.bind (run row11986Orientation.signs 32 0x3094935454a393a290629532a341403132a0a3504350a940a2405430431093a890a8429792857285a875609454a38073a7537453a2538253a0537053a94395435043937290629271a341403154a032a0a3504350))).map Grid.toRows)
private def box11986_8_gram13_run64 : Option (Grid 12) := box11986_8_gram13_run64Rows.map Grid.ofRows
private theorem box11986_8_gram13_run64_eq : (box11986_8_gram13_run32.bind (run row11986Orientation.signs 32 0x3094935454a393a290629532a341403132a0a3504350a940a2405430431093a890a8429792857285a875609454a38073a7537453a2538253a0537053a94395435043937290629271a341403154a032a0a3504350)) = box11986_8_gram13_run64 := by decide +kernel

private def box11986_8_gram13_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram13_run64.bind (run row11986Orientation.signs 10 0x3094935454a393a290629532a341403132a0a350))).map Grid.toRows)
private def box11986_8_gram13_run96 : Option (Grid 12) := box11986_8_gram13_run96Rows.map Grid.ofRows
private theorem box11986_8_gram13_run96_eq : (box11986_8_gram13_run64.bind (run row11986Orientation.signs 10 0x3094935454a393a290629532a341403132a0a350)) = box11986_8_gram13_run96 := by decide +kernel

private theorem box11986_8_gram13_run : box11986_8_gram12_left.bind (run row11986Orientation.signs 106 0x3094935454a393a290629532a341403132a0a3504350a940a2405430431093a890a8429792857285a875609454a38073a7537453a2538253a0537053a94395435043937290629271a341403154a032a0a35043505430713021306420431074ba93a842977285a87591849084a75384537453a2538253425370535043a341403184a054a042a032a0b4804350a9407430431074bab0a8908480738453a253906270329271a941a341403184a054a032a04350a1304310a87581949184a7538453a253403184a054a043a081a0a780a350a3104310) = box11986_8_gram13_run96 :=
  run_from_eq row11986Orientation.signs 32 74 0x3094935454a393a290629532a341403132a0a3504350a940a2405430431093a890a8429792857285a875609454a38073a7537453a2538253a0537053a94395435043937290629271a341403154a032a0a35043505430713021306420431074ba93a842977285a87591849084a75384537453a2538253425370535043a341403184a054a042a032a0b4804350a9407430431074bab0a8908480738453a253906270329271a941a341403184a054a032a04350a1304310a87581949184a7538453a253403184a054a043a081a0a780a350a3104310 box11986_8_gram13_run0_eq (run_from_eq row11986Orientation.signs 32 42 0x3094935454a393a290629532a341403132a0a3504350a940a2405430431093a890a8429792857285a875609454a38073a7537453a2538253a0537053a94395435043937290629271a341403154a032a0a35043505430713021306420431074ba93a842977285a87591849084a75384537453a2538253425370535043a341403184a054a042a032a0b4804350a9407430431074ba box11986_8_gram13_run32_eq (run_from_eq row11986Orientation.signs 32 10 0x3094935454a393a290629532a341403132a0a3504350a940a2405430431093a890a8429792857285a875609454a38073a7537453a2538253a0537053a94395435043937290629271a341403154a032a0a3504350 box11986_8_gram13_run64_eq (box11986_8_gram13_run96_eq)))

def box11986_8_gram13 : Tree 12 := .close 106 0x3094935454a393a290629532a341403132a0a3504350a940a2405430431093a890a8429792857285a875609454a38073a7537453a2538253a0537053a94395435043937290629271a341403154a032a0a35043505430713021306420431074ba93a842977285a87591849084a75384537453a2538253425370535043a341403184a054a042a032a0b4804350a9407430431074bab0a8908480738453a253906270329271a941a341403184a054a032a04350a1304310a87581949184a7538453a253403184a054a043a081a0a780a350a3104310
private theorem box11986_8_gram13_checked : box11986_8_gram13.checkToFrom row11986Orientation.signs (fun _ => false) box11986_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box11986_8_gram13_run (by decide +kernel)

private def box11986_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram12_right.bind (run row11986Orientation.signs 4 0x3041435040a554a0))).map Grid.toRows)
private def box11986_8_gram14_run0 : Option (Grid 12) := box11986_8_gram14_run0Rows.map Grid.ofRows
private theorem box11986_8_gram14_run0_eq : (box11986_8_gram12_right.bind (run row11986Orientation.signs 4 0x3041435040a554a0)) = box11986_8_gram14_run0 := by decide +kernel

private theorem box11986_8_gram14_run : box11986_8_gram12_right.bind (run row11986Orientation.signs 4 0x3041435040a554a0) = box11986_8_gram14_run0 :=
  box11986_8_gram14_run0_eq

def box11986_8_gram14 : Tree 12 := .close 4 0x3041435040a554a0
private theorem box11986_8_gram14_checked : box11986_8_gram14.checkToFrom row11986Orientation.signs (fun _ => false) box11986_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box11986_8_gram14_run (by decide +kernel)

def box11986_8_gram12 : Tree 12 := .split 61 0x403143504310403154a043504310403154a043504310403154a043504310403154a043504310403154a043504310403154a043504310403154a043504310405154a091726072513290714051904154a071302130728591a480738253705351328271405154a0a180325021303210708581538053405121505130 0 10 (97109846193425) box11986_8_gram13 box11986_8_gram14
private theorem box11986_8_gram12_checked : box11986_8_gram12.checkToFrom row11986Orientation.signs (fun _ => false) box11986_8_gram10_right = true :=
  Tree.checkToFrom_split_eq box11986_8_gram12_run box11986_8_gram12_left_eq box11986_8_gram12_right_eq box11986_8_gram13_checked box11986_8_gram14_checked

def box11986_8_gram10 : Tree 12 := .split 0 0x0 0 5 (63016036071739) box11986_8_gram11 box11986_8_gram12
private theorem box11986_8_gram10_checked : box11986_8_gram10.checkToFrom row11986Orientation.signs (fun _ => false) box11986_8_gram9_left = true :=
  Tree.checkToFrom_split_eq box11986_8_gram10_run box11986_8_gram10_left_eq box11986_8_gram10_right_eq box11986_8_gram11_checked box11986_8_gram12_checked

private theorem box11986_8_gram15_run : box11986_8_gram9_right.bind (run row11986Orientation.signs 0 0x0) = box11986_8_gram9_right :=
  run_from_zero row11986Orientation.signs 0 box11986_8_gram9_right

private def box11986_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_8_gram9_right 0 0 0 5 (63016036071739) false).map Grid.toRows)
private def box11986_8_gram15_left : Option (Grid 12) := box11986_8_gram15_leftRows.map Grid.ofRows
private theorem box11986_8_gram15_left_eq : splitChild? row11986Orientation.signs box11986_8_gram9_right 0 0 0 5 (63016036071739) false = box11986_8_gram15_left := by decide +kernel

private def box11986_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_8_gram9_right 0 0 0 5 (63016036071739) true).map Grid.toRows)
private def box11986_8_gram15_right : Option (Grid 12) := box11986_8_gram15_rightRows.map Grid.ofRows
private theorem box11986_8_gram15_right_eq : splitChild? row11986Orientation.signs box11986_8_gram9_right 0 0 0 5 (63016036071739) true = box11986_8_gram15_right := by decide +kernel

private def box11986_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram15_left.bind (run row11986Orientation.signs 2 0xa0515130))).map Grid.toRows)
private def box11986_8_gram16_run0 : Option (Grid 12) := box11986_8_gram16_run0Rows.map Grid.ofRows
private theorem box11986_8_gram16_run0_eq : (box11986_8_gram15_left.bind (run row11986Orientation.signs 2 0xa0515130)) = box11986_8_gram16_run0 := by decide +kernel

private theorem box11986_8_gram16_run : box11986_8_gram15_left.bind (run row11986Orientation.signs 2 0xa0515130) = box11986_8_gram16_run0 :=
  box11986_8_gram16_run0_eq

def box11986_8_gram16 : Tree 12 := .close 2 0xa0515130
private theorem box11986_8_gram16_checked : box11986_8_gram16.checkToFrom row11986Orientation.signs (fun _ => false) box11986_8_gram15_left = true :=
  Tree.checkToFrom_close_eq box11986_8_gram16_run (by decide +kernel)

private def box11986_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram15_right.bind (run row11986Orientation.signs 6 0x51a0513050a1a051a1505130))).map Grid.toRows)
private def box11986_8_gram17_run0 : Option (Grid 12) := box11986_8_gram17_run0Rows.map Grid.ofRows
private theorem box11986_8_gram17_run0_eq : (box11986_8_gram15_right.bind (run row11986Orientation.signs 6 0x51a0513050a1a051a1505130)) = box11986_8_gram17_run0 := by decide +kernel

private theorem box11986_8_gram17_run : box11986_8_gram15_right.bind (run row11986Orientation.signs 6 0x51a0513050a1a051a1505130) = box11986_8_gram17_run0 :=
  box11986_8_gram17_run0_eq

def box11986_8_gram17 : Tree 12 := .close 6 0x51a0513050a1a051a1505130
private theorem box11986_8_gram17_checked : box11986_8_gram17.checkToFrom row11986Orientation.signs (fun _ => false) box11986_8_gram15_right = true :=
  Tree.checkToFrom_close_eq box11986_8_gram17_run (by decide +kernel)

def box11986_8_gram15 : Tree 12 := .split 0 0x0 0 5 (63016036071739) box11986_8_gram16 box11986_8_gram17
private theorem box11986_8_gram15_checked : box11986_8_gram15.checkToFrom row11986Orientation.signs (fun _ => false) box11986_8_gram9_right = true :=
  Tree.checkToFrom_split_eq box11986_8_gram15_run box11986_8_gram15_left_eq box11986_8_gram15_right_eq box11986_8_gram16_checked box11986_8_gram17_checked

def box11986_8_gram9 : Tree 12 := .split 2 0x21303270 0 10 (133777499562586) box11986_8_gram10 box11986_8_gram15
theorem box11986_8_gram9_checked : box11986_8_gram9.checkToFrom row11986Orientation.signs (fun _ => false) box11986_8_gram8_left = true :=
  Tree.checkToFrom_split_eq box11986_8_gram9_run box11986_8_gram9_left_eq box11986_8_gram9_right_eq box11986_8_gram10_checked box11986_8_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
