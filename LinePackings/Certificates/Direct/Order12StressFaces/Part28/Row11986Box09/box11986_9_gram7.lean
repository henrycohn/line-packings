module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box09.Bounds

/-! # Gram checks for row 11986 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11986_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram6_left.bind (run row11986Orientation.signs 2 0x21303270))).map Grid.toRows)
private def box11986_9_gram7_run0 : Option (Grid 12) := box11986_9_gram7_run0Rows.map Grid.ofRows
private theorem box11986_9_gram7_run0_eq : (box11986_9_gram6_left.bind (run row11986Orientation.signs 2 0x21303270)) = box11986_9_gram7_run0 := by decide +kernel

private theorem box11986_9_gram7_run : box11986_9_gram6_left.bind (run row11986Orientation.signs 2 0x21303270) = box11986_9_gram7_run0 :=
  box11986_9_gram7_run0_eq

private def box11986_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_9_gram7_run0 0 0 0 10 (134521851719982) false).map Grid.toRows)
private def box11986_9_gram7_left : Option (Grid 12) := box11986_9_gram7_leftRows.map Grid.ofRows
private theorem box11986_9_gram7_left_eq : splitChild? row11986Orientation.signs box11986_9_gram7_run0 0 0 0 10 (134521851719982) false = box11986_9_gram7_left := by decide +kernel

private def box11986_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_9_gram7_run0 0 0 0 10 (134521851719982) true).map Grid.toRows)
private def box11986_9_gram7_right : Option (Grid 12) := box11986_9_gram7_rightRows.map Grid.ofRows
private theorem box11986_9_gram7_right_eq : splitChild? row11986Orientation.signs box11986_9_gram7_run0 0 0 0 10 (134521851719982) true = box11986_9_gram7_right := by decide +kernel

private theorem box11986_9_gram8_run : box11986_9_gram7_left.bind (run row11986Orientation.signs 0 0x0) = box11986_9_gram7_left :=
  run_from_zero row11986Orientation.signs 0 box11986_9_gram7_left

private def box11986_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_9_gram7_left 0 0 0 5 (63466790828425) false).map Grid.toRows)
private def box11986_9_gram8_left : Option (Grid 12) := box11986_9_gram8_leftRows.map Grid.ofRows
private theorem box11986_9_gram8_left_eq : splitChild? row11986Orientation.signs box11986_9_gram7_left 0 0 0 5 (63466790828425) false = box11986_9_gram8_left := by decide +kernel

private def box11986_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_9_gram7_left 0 0 0 5 (63466790828425) true).map Grid.toRows)
private def box11986_9_gram8_right : Option (Grid 12) := box11986_9_gram8_rightRows.map Grid.ofRows
private theorem box11986_9_gram8_right_eq : splitChild? row11986Orientation.signs box11986_9_gram7_left 0 0 0 5 (63466790828425) true = box11986_9_gram8_right := by decide +kernel

private def box11986_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram8_left.bind (run row11986Orientation.signs 3 0x312021505130))).map Grid.toRows)
private def box11986_9_gram9_run0 : Option (Grid 12) := box11986_9_gram9_run0Rows.map Grid.ofRows
private theorem box11986_9_gram9_run0_eq : (box11986_9_gram8_left.bind (run row11986Orientation.signs 3 0x312021505130)) = box11986_9_gram9_run0 := by decide +kernel

private theorem box11986_9_gram9_run : box11986_9_gram8_left.bind (run row11986Orientation.signs 3 0x312021505130) = box11986_9_gram9_run0 :=
  box11986_9_gram9_run0_eq

def box11986_9_gram9 : Tree 12 := .close 3 0x312021505130
private theorem box11986_9_gram9_checked : box11986_9_gram9.checkToFrom row11986Orientation.signs (fun _ => false) box11986_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box11986_9_gram9_run (by decide +kernel)

private def box11986_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram8_right.bind (run row11986Orientation.signs 32 0x403143504310403154a043504310403154a04350431040314350431054a0405154a060725132904171302130728591a48073825370538271405154a0a180325021303210708581538053405121505130))).map Grid.toRows)
private def box11986_9_gram10_run0 : Option (Grid 12) := box11986_9_gram10_run0Rows.map Grid.ofRows
private theorem box11986_9_gram10_run0_eq : (box11986_9_gram8_right.bind (run row11986Orientation.signs 32 0x403143504310403154a043504310403154a04350431040314350431054a0405154a060725132904171302130728591a48073825370538271405154a0a180325021303210708581538053405121505130)) = box11986_9_gram10_run0 := by decide +kernel

private def box11986_9_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram10_run0.bind (run row11986Orientation.signs 8 0x403143504310403154a0435043104031))).map Grid.toRows)
private def box11986_9_gram10_run32 : Option (Grid 12) := box11986_9_gram10_run32Rows.map Grid.ofRows
private theorem box11986_9_gram10_run32_eq : (box11986_9_gram10_run0.bind (run row11986Orientation.signs 8 0x403143504310403154a0435043104031)) = box11986_9_gram10_run32 := by decide +kernel

private theorem box11986_9_gram10_run : box11986_9_gram8_right.bind (run row11986Orientation.signs 40 0x403143504310403154a043504310403154a04350431040314350431054a0405154a060725132904171302130728591a48073825370538271405154a0a180325021303210708581538053405121505130) = box11986_9_gram10_run32 :=
  run_from_eq row11986Orientation.signs 32 8 0x403143504310403154a043504310403154a04350431040314350431054a0405154a060725132904171302130728591a48073825370538271405154a0a180325021303210708581538053405121505130 box11986_9_gram10_run0_eq (box11986_9_gram10_run32_eq)

private def box11986_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_9_gram10_run32 0 0 0 10 (98041656476052) false).map Grid.toRows)
private def box11986_9_gram10_left : Option (Grid 12) := box11986_9_gram10_leftRows.map Grid.ofRows
private theorem box11986_9_gram10_left_eq : splitChild? row11986Orientation.signs box11986_9_gram10_run32 0 0 0 10 (98041656476052) false = box11986_9_gram10_left := by decide +kernel

private def box11986_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_9_gram10_run32 0 0 0 10 (98041656476052) true).map Grid.toRows)
private def box11986_9_gram10_right : Option (Grid 12) := box11986_9_gram10_rightRows.map Grid.ofRows
private theorem box11986_9_gram10_right_eq : splitChild? row11986Orientation.signs box11986_9_gram10_run32 0 0 0 10 (98041656476052) true = box11986_9_gram10_right := by decide +kernel

private def box11986_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram10_left.bind (run row11986Orientation.signs 32 0x4310409880948073705350439062403184a054a0435043109285a875609490848073a75384538253705395435043937290629271a341403184a054a032a0a35043506420431093a842977285a87591848073a75384537453a25382534253705350436072a341403184a054a042a032a04350a940431074ba7285a875819490848453a253917290629271a941a341403154a032a0b4804350213043109184a7538453a253825391729071a341403184a054a032a04350a1304310b0a8a87591a4a753a253403154a043a0a780a350a130a3104310))).map Grid.toRows)
private def box11986_9_gram11_run0 : Option (Grid 12) := box11986_9_gram11_run0Rows.map Grid.ofRows
private theorem box11986_9_gram11_run0_eq : (box11986_9_gram10_left.bind (run row11986Orientation.signs 32 0x4310409880948073705350439062403184a054a0435043109285a875609490848073a75384538253705395435043937290629271a341403184a054a032a0a35043506420431093a842977285a87591848073a75384537453a25382534253705350436072a341403184a054a042a032a04350a940431074ba7285a875819490848453a253917290629271a941a341403154a032a0b4804350213043109184a7538453a253825391729071a341403184a054a032a04350a1304310b0a8a87591a4a753a253403154a043a0a780a350a130a3104310)) = box11986_9_gram11_run0 := by decide +kernel

private def box11986_9_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram11_run0.bind (run row11986Orientation.signs 32 0x4310409880948073705350439062403184a054a0435043109285a875609490848073a75384538253705395435043937290629271a341403184a054a032a0a35043506420431093a842977285a87591848073a75384537453a25382534253705350436072a341403184a054a042a032a04350a940431074ba7285a875819490848453a253917290629271a941a341403154a032a0))).map Grid.toRows)
private def box11986_9_gram11_run32 : Option (Grid 12) := box11986_9_gram11_run32Rows.map Grid.ofRows
private theorem box11986_9_gram11_run32_eq : (box11986_9_gram11_run0.bind (run row11986Orientation.signs 32 0x4310409880948073705350439062403184a054a0435043109285a875609490848073a75384538253705395435043937290629271a341403184a054a032a0a35043506420431093a842977285a87591848073a75384537453a25382534253705350436072a341403184a054a042a032a04350a940431074ba7285a875819490848453a253917290629271a941a341403154a032a0)) = box11986_9_gram11_run32 := by decide +kernel

private def box11986_9_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram11_run32.bind (run row11986Orientation.signs 32 0x4310409880948073705350439062403184a054a0435043109285a875609490848073a75384538253705395435043937290629271a341403184a054a032a0a35043506420431093a842977285a87591848073a753))).map Grid.toRows)
private def box11986_9_gram11_run64 : Option (Grid 12) := box11986_9_gram11_run64Rows.map Grid.ofRows
private theorem box11986_9_gram11_run64_eq : (box11986_9_gram11_run32.bind (run row11986Orientation.signs 32 0x4310409880948073705350439062403184a054a0435043109285a875609490848073a75384538253705395435043937290629271a341403184a054a032a0a35043506420431093a842977285a87591848073a753)) = box11986_9_gram11_run64 := by decide +kernel

private def box11986_9_gram11_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram11_run64.bind (run row11986Orientation.signs 10 0x4310409880948073705350439062403184a054a0))).map Grid.toRows)
private def box11986_9_gram11_run96 : Option (Grid 12) := box11986_9_gram11_run96Rows.map Grid.ofRows
private theorem box11986_9_gram11_run96_eq : (box11986_9_gram11_run64.bind (run row11986Orientation.signs 10 0x4310409880948073705350439062403184a054a0)) = box11986_9_gram11_run96 := by decide +kernel

private theorem box11986_9_gram11_run : box11986_9_gram10_left.bind (run row11986Orientation.signs 106 0x4310409880948073705350439062403184a054a0435043109285a875609490848073a75384538253705395435043937290629271a341403184a054a032a0a35043506420431093a842977285a87591848073a75384537453a25382534253705350436072a341403184a054a042a032a04350a940431074ba7285a875819490848453a253917290629271a941a341403154a032a0b4804350213043109184a7538453a253825391729071a341403184a054a032a04350a1304310b0a8a87591a4a753a253403154a043a0a780a350a130a3104310) = box11986_9_gram11_run96 :=
  run_from_eq row11986Orientation.signs 32 74 0x4310409880948073705350439062403184a054a0435043109285a875609490848073a75384538253705395435043937290629271a341403184a054a032a0a35043506420431093a842977285a87591848073a75384537453a25382534253705350436072a341403184a054a042a032a04350a940431074ba7285a875819490848453a253917290629271a941a341403154a032a0b4804350213043109184a7538453a253825391729071a341403184a054a032a04350a1304310b0a8a87591a4a753a253403154a043a0a780a350a130a3104310 box11986_9_gram11_run0_eq (run_from_eq row11986Orientation.signs 32 42 0x4310409880948073705350439062403184a054a0435043109285a875609490848073a75384538253705395435043937290629271a341403184a054a032a0a35043506420431093a842977285a87591848073a75384537453a25382534253705350436072a341403184a054a042a032a04350a940431074ba7285a875819490848453a253917290629271a941a341403154a032a0 box11986_9_gram11_run32_eq (run_from_eq row11986Orientation.signs 32 10 0x4310409880948073705350439062403184a054a0435043109285a875609490848073a75384538253705395435043937290629271a341403184a054a032a0a35043506420431093a842977285a87591848073a753 box11986_9_gram11_run64_eq (box11986_9_gram11_run96_eq)))

def box11986_9_gram11 : Tree 12 := .close 106 0x4310409880948073705350439062403184a054a0435043109285a875609490848073a75384538253705395435043937290629271a341403184a054a032a0a35043506420431093a842977285a87591848073a75384537453a25382534253705350436072a341403184a054a042a032a04350a940431074ba7285a875819490848453a253917290629271a941a341403154a032a0b4804350213043109184a7538453a253825391729071a341403184a054a032a04350a1304310b0a8a87591a4a753a253403154a043a0a780a350a130a3104310
private theorem box11986_9_gram11_checked : box11986_9_gram11.checkToFrom row11986Orientation.signs (fun _ => false) box11986_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box11986_9_gram11_run (by decide +kernel)

private def box11986_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram10_right.bind (run row11986Orientation.signs 17 0xa053a043a341a35043505430431040a5a375a78350a1405154a051a0a780a180a310))).map Grid.toRows)
private def box11986_9_gram12_run0 : Option (Grid 12) := box11986_9_gram12_run0Rows.map Grid.ofRows
private theorem box11986_9_gram12_run0_eq : (box11986_9_gram10_right.bind (run row11986Orientation.signs 17 0xa053a043a341a35043505430431040a5a375a78350a1405154a051a0a780a180a310)) = box11986_9_gram12_run0 := by decide +kernel

private theorem box11986_9_gram12_run : box11986_9_gram10_right.bind (run row11986Orientation.signs 17 0xa053a043a341a35043505430431040a5a375a78350a1405154a051a0a780a180a310) = box11986_9_gram12_run0 :=
  box11986_9_gram12_run0_eq

def box11986_9_gram12 : Tree 12 := .close 17 0xa053a043a341a35043505430431040a5a375a78350a1405154a051a0a780a180a310
private theorem box11986_9_gram12_checked : box11986_9_gram12.checkToFrom row11986Orientation.signs (fun _ => false) box11986_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box11986_9_gram12_run (by decide +kernel)

def box11986_9_gram10 : Tree 12 := .split 40 0x403143504310403154a043504310403154a04350431040314350431054a0405154a060725132904171302130728591a48073825370538271405154a0a180325021303210708581538053405121505130 0 10 (98041656476052) box11986_9_gram11 box11986_9_gram12
private theorem box11986_9_gram10_checked : box11986_9_gram10.checkToFrom row11986Orientation.signs (fun _ => false) box11986_9_gram8_right = true :=
  Tree.checkToFrom_split_eq box11986_9_gram10_run box11986_9_gram10_left_eq box11986_9_gram10_right_eq box11986_9_gram11_checked box11986_9_gram12_checked

def box11986_9_gram8 : Tree 12 := .split 0 0x0 0 5 (63466790828425) box11986_9_gram9 box11986_9_gram10
private theorem box11986_9_gram8_checked : box11986_9_gram8.checkToFrom row11986Orientation.signs (fun _ => false) box11986_9_gram7_left = true :=
  Tree.checkToFrom_split_eq box11986_9_gram8_run box11986_9_gram8_left_eq box11986_9_gram8_right_eq box11986_9_gram9_checked box11986_9_gram10_checked

private theorem box11986_9_gram13_run : box11986_9_gram7_right.bind (run row11986Orientation.signs 0 0x0) = box11986_9_gram7_right :=
  run_from_zero row11986Orientation.signs 0 box11986_9_gram7_right

private def box11986_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_9_gram7_right 0 0 0 5 (63466790828425) false).map Grid.toRows)
private def box11986_9_gram13_left : Option (Grid 12) := box11986_9_gram13_leftRows.map Grid.ofRows
private theorem box11986_9_gram13_left_eq : splitChild? row11986Orientation.signs box11986_9_gram7_right 0 0 0 5 (63466790828425) false = box11986_9_gram13_left := by decide +kernel

private def box11986_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_9_gram7_right 0 0 0 5 (63466790828425) true).map Grid.toRows)
private def box11986_9_gram13_right : Option (Grid 12) := box11986_9_gram13_rightRows.map Grid.ofRows
private theorem box11986_9_gram13_right_eq : splitChild? row11986Orientation.signs box11986_9_gram7_right 0 0 0 5 (63466790828425) true = box11986_9_gram13_right := by decide +kernel

private def box11986_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram13_left.bind (run row11986Orientation.signs 2 0xa0515130))).map Grid.toRows)
private def box11986_9_gram14_run0 : Option (Grid 12) := box11986_9_gram14_run0Rows.map Grid.ofRows
private theorem box11986_9_gram14_run0_eq : (box11986_9_gram13_left.bind (run row11986Orientation.signs 2 0xa0515130)) = box11986_9_gram14_run0 := by decide +kernel

private theorem box11986_9_gram14_run : box11986_9_gram13_left.bind (run row11986Orientation.signs 2 0xa0515130) = box11986_9_gram14_run0 :=
  box11986_9_gram14_run0_eq

def box11986_9_gram14 : Tree 12 := .close 2 0xa0515130
private theorem box11986_9_gram14_checked : box11986_9_gram14.checkToFrom row11986Orientation.signs (fun _ => false) box11986_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box11986_9_gram14_run (by decide +kernel)

private def box11986_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram13_right.bind (run row11986Orientation.signs 5 0xa05151a0a051a1505130))).map Grid.toRows)
private def box11986_9_gram15_run0 : Option (Grid 12) := box11986_9_gram15_run0Rows.map Grid.ofRows
private theorem box11986_9_gram15_run0_eq : (box11986_9_gram13_right.bind (run row11986Orientation.signs 5 0xa05151a0a051a1505130)) = box11986_9_gram15_run0 := by decide +kernel

private theorem box11986_9_gram15_run : box11986_9_gram13_right.bind (run row11986Orientation.signs 5 0xa05151a0a051a1505130) = box11986_9_gram15_run0 :=
  box11986_9_gram15_run0_eq

def box11986_9_gram15 : Tree 12 := .close 5 0xa05151a0a051a1505130
private theorem box11986_9_gram15_checked : box11986_9_gram15.checkToFrom row11986Orientation.signs (fun _ => false) box11986_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box11986_9_gram15_run (by decide +kernel)

def box11986_9_gram13 : Tree 12 := .split 0 0x0 0 5 (63466790828425) box11986_9_gram14 box11986_9_gram15
private theorem box11986_9_gram13_checked : box11986_9_gram13.checkToFrom row11986Orientation.signs (fun _ => false) box11986_9_gram7_right = true :=
  Tree.checkToFrom_split_eq box11986_9_gram13_run box11986_9_gram13_left_eq box11986_9_gram13_right_eq box11986_9_gram14_checked box11986_9_gram15_checked

def box11986_9_gram7 : Tree 12 := .split 2 0x21303270 0 10 (134521851719982) box11986_9_gram8 box11986_9_gram13
theorem box11986_9_gram7_checked : box11986_9_gram7.checkToFrom row11986Orientation.signs (fun _ => false) box11986_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box11986_9_gram7_run box11986_9_gram7_left_eq box11986_9_gram7_right_eq box11986_9_gram8_checked box11986_9_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
