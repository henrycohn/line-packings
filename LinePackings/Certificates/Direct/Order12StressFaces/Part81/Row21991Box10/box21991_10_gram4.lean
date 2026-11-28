module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box10.Bounds

/-! # Gram checks for row 21991 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21991_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_10_gram0_right.bind (run row21991Orientation.signs 5 0x50212130321082a7a253))).map Grid.toRows)
private def box21991_10_gram4_run0 : Option (Grid 12) := box21991_10_gram4_run0Rows.map Grid.ofRows
private theorem box21991_10_gram4_run0_eq : (box21991_10_gram0_right.bind (run row21991Orientation.signs 5 0x50212130321082a7a253)) = box21991_10_gram4_run0 := by decide +kernel

private theorem box21991_10_gram4_run : box21991_10_gram0_right.bind (run row21991Orientation.signs 5 0x50212130321082a7a253) = box21991_10_gram4_run0 :=
  box21991_10_gram4_run0_eq

private def box21991_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_10_gram4_run0 0 0 0 8 (149745852563895) false).map Grid.toRows)
private def box21991_10_gram4_left : Option (Grid 12) := box21991_10_gram4_leftRows.map Grid.ofRows
private theorem box21991_10_gram4_left_eq : splitChild? row21991Orientation.signs box21991_10_gram4_run0 0 0 0 8 (149745852563895) false = box21991_10_gram4_left := by decide +kernel

private def box21991_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_10_gram4_run0 0 0 0 8 (149745852563895) true).map Grid.toRows)
private def box21991_10_gram4_right : Option (Grid 12) := box21991_10_gram4_rightRows.map Grid.ofRows
private theorem box21991_10_gram4_right_eq : splitChild? row21991Orientation.signs box21991_10_gram4_run0 0 0 0 8 (149745852563895) true = box21991_10_gram4_right := by decide +kernel

private def box21991_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_10_gram4_left.bind (run row21991Orientation.signs 30 0xa08790839840805194a094608130a0879083805198408130805194a0218094608130a087908380518130805181308051984081308051813080518130))).map Grid.toRows)
private def box21991_10_gram5_run0 : Option (Grid 12) := box21991_10_gram5_run0Rows.map Grid.ofRows
private theorem box21991_10_gram5_run0_eq : (box21991_10_gram4_left.bind (run row21991Orientation.signs 30 0xa08790839840805194a094608130a0879083805198408130805194a0218094608130a087908380518130805181308051984081308051813080518130)) = box21991_10_gram5_run0 := by decide +kernel

private theorem box21991_10_gram5_run : box21991_10_gram4_left.bind (run row21991Orientation.signs 30 0xa08790839840805194a094608130a0879083805198408130805194a0218094608130a087908380518130805181308051984081308051813080518130) = box21991_10_gram5_run0 :=
  box21991_10_gram5_run0_eq

private def box21991_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_10_gram5_run0 0 0 0 7 (170972010597627) false).map Grid.toRows)
private def box21991_10_gram5_left : Option (Grid 12) := box21991_10_gram5_leftRows.map Grid.ofRows
private theorem box21991_10_gram5_left_eq : splitChild? row21991Orientation.signs box21991_10_gram5_run0 0 0 0 7 (170972010597627) false = box21991_10_gram5_left := by decide +kernel

private def box21991_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_10_gram5_run0 0 0 0 7 (170972010597627) true).map Grid.toRows)
private def box21991_10_gram5_right : Option (Grid 12) := box21991_10_gram5_rightRows.map Grid.ofRows
private theorem box21991_10_gram5_right_eq : splitChild? row21991Orientation.signs box21991_10_gram5_run0 0 0 0 7 (170972010597627) true = box21991_10_gram5_right := by decide +kernel

private def box21991_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_10_gram5_left.bind (run row21991Orientation.signs 32 0x312032a992a6a263a25363a292a0a64053103210a25321536072a63250817690218081305310321097b876a39083a253215363a2508180512180984081305310321063a9908321535081805194a063a0a69021809840a640813053103210a0877385215350818051a690946081303210))).map Grid.toRows)
private def box21991_10_gram6_run0 : Option (Grid 12) := box21991_10_gram6_run0Rows.map Grid.ofRows
private theorem box21991_10_gram6_run0_eq : (box21991_10_gram5_left.bind (run row21991Orientation.signs 32 0x312032a992a6a263a25363a292a0a64053103210a25321536072a63250817690218081305310321097b876a39083a253215363a2508180512180984081305310321063a9908321535081805194a063a0a69021809840a640813053103210a0877385215350818051a690946081303210)) = box21991_10_gram6_run0 := by decide +kernel

private def box21991_10_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_10_gram6_run0.bind (run row21991Orientation.signs 24 0x312032a992a6a263a25363a292a0a64053103210a25321536072a63250817690218081305310321097b876a39083a253))).map Grid.toRows)
private def box21991_10_gram6_run32 : Option (Grid 12) := box21991_10_gram6_run32Rows.map Grid.ofRows
private theorem box21991_10_gram6_run32_eq : (box21991_10_gram6_run0.bind (run row21991Orientation.signs 24 0x312032a992a6a263a25363a292a0a64053103210a25321536072a63250817690218081305310321097b876a39083a253)) = box21991_10_gram6_run32 := by decide +kernel

private theorem box21991_10_gram6_run : box21991_10_gram5_left.bind (run row21991Orientation.signs 56 0x312032a992a6a263a25363a292a0a64053103210a25321536072a63250817690218081305310321097b876a39083a253215363a2508180512180984081305310321063a9908321535081805194a063a0a69021809840a640813053103210a0877385215350818051a690946081303210) = box21991_10_gram6_run32 :=
  run_from_eq row21991Orientation.signs 32 24 0x312032a992a6a263a25363a292a0a64053103210a25321536072a63250817690218081305310321097b876a39083a253215363a2508180512180984081305310321063a9908321535081805194a063a0a69021809840a640813053103210a0877385215350818051a690946081303210 box21991_10_gram6_run0_eq (box21991_10_gram6_run32_eq)

def box21991_10_gram6 : Tree 12 := .close 56 0x312032a992a6a263a25363a292a0a64053103210a25321536072a63250817690218081305310321097b876a39083a253215363a2508180512180984081305310321063a9908321535081805194a063a0a69021809840a640813053103210a0877385215350818051a690946081303210
private theorem box21991_10_gram6_checked : box21991_10_gram6.checkToFrom row21991Orientation.signs (fun _ => false) box21991_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box21991_10_gram6_run (by decide +kernel)

private def box21991_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_10_gram5_right.bind (run row21991Orientation.signs 15 0x90a321532180946053103210a08790a321535081805194a081303210a087))).map Grid.toRows)
private def box21991_10_gram7_run0 : Option (Grid 12) := box21991_10_gram7_run0Rows.map Grid.ofRows
private theorem box21991_10_gram7_run0_eq : (box21991_10_gram5_right.bind (run row21991Orientation.signs 15 0x90a321532180946053103210a08790a321535081805194a081303210a087)) = box21991_10_gram7_run0 := by decide +kernel

private theorem box21991_10_gram7_run : box21991_10_gram5_right.bind (run row21991Orientation.signs 15 0x90a321532180946053103210a08790a321535081805194a081303210a087) = box21991_10_gram7_run0 :=
  box21991_10_gram7_run0_eq

private def box21991_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_10_gram7_run0 0 0 0 8 (124942074807283) false).map Grid.toRows)
private def box21991_10_gram7_left : Option (Grid 12) := box21991_10_gram7_leftRows.map Grid.ofRows
private theorem box21991_10_gram7_left_eq : splitChild? row21991Orientation.signs box21991_10_gram7_run0 0 0 0 8 (124942074807283) false = box21991_10_gram7_left := by decide +kernel

private def box21991_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_10_gram7_run0 0 0 0 8 (124942074807283) true).map Grid.toRows)
private def box21991_10_gram7_right : Option (Grid 12) := box21991_10_gram7_rightRows.map Grid.ofRows
private theorem box21991_10_gram7_right_eq : splitChild? row21991Orientation.signs box21991_10_gram7_run0 0 0 0 8 (124942074807283) true = box21991_10_gram7_right := by decide +kernel

private def box21991_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_10_gram7_left.bind (run row21991Orientation.signs 4 0x1085502121808510))).map Grid.toRows)
private def box21991_10_gram8_run0 : Option (Grid 12) := box21991_10_gram8_run0Rows.map Grid.ofRows
private theorem box21991_10_gram8_run0_eq : (box21991_10_gram7_left.bind (run row21991Orientation.signs 4 0x1085502121808510)) = box21991_10_gram8_run0 := by decide +kernel

private theorem box21991_10_gram8_run : box21991_10_gram7_left.bind (run row21991Orientation.signs 4 0x1085502121808510) = box21991_10_gram8_run0 :=
  box21991_10_gram8_run0_eq

def box21991_10_gram8 : Tree 12 := .close 4 0x1085502121808510
private theorem box21991_10_gram8_checked : box21991_10_gram8.checkToFrom row21991Orientation.signs (fun _ => false) box21991_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box21991_10_gram8_run (by decide +kernel)

private def box21991_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_10_gram7_right.bind (run row21991Orientation.signs 32 0x842084104296409692a3908360a2a382a04242814031432194a0a2408240321098ba42964096a0942184a2649083428194a092a0a6909460a9409840a24082404296409660a4a094218492a3908394a0a6909460a9409840a640a240824032104296a09492a39083a25321534281403194a09460984082103210a09490832153435194a09460984053103210a08790832153548143815081408194a021809460984081303210))).map Grid.toRows)
private def box21991_10_gram9_run0 : Option (Grid 12) := box21991_10_gram9_run0Rows.map Grid.ofRows
private theorem box21991_10_gram9_run0_eq : (box21991_10_gram7_right.bind (run row21991Orientation.signs 32 0x842084104296409692a3908360a2a382a04242814031432194a0a2408240321098ba42964096a0942184a2649083428194a092a0a6909460a9409840a24082404296409660a4a094218492a3908394a0a6909460a9409840a640a240824032104296a09492a39083a25321534281403194a09460984082103210a09490832153435194a09460984053103210a08790832153548143815081408194a021809460984081303210)) = box21991_10_gram9_run0 := by decide +kernel

private def box21991_10_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_10_gram9_run0.bind (run row21991Orientation.signs 32 0x842084104296409692a3908360a2a382a04242814031432194a0a2408240321098ba42964096a0942184a2649083428194a092a0a6909460a9409840a24082404296409660a4a094218492a3908394a0a6909460a9409840a640a240824032104296a09492a3))).map Grid.toRows)
private def box21991_10_gram9_run32 : Option (Grid 12) := box21991_10_gram9_run32Rows.map Grid.ofRows
private theorem box21991_10_gram9_run32_eq : (box21991_10_gram9_run0.bind (run row21991Orientation.signs 32 0x842084104296409692a3908360a2a382a04242814031432194a0a2408240321098ba42964096a0942184a2649083428194a092a0a6909460a9409840a24082404296409660a4a094218492a3908394a0a6909460a9409840a640a240824032104296a09492a3)) = box21991_10_gram9_run32 := by decide +kernel

private def box21991_10_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_10_gram9_run32.bind (run row21991Orientation.signs 19 0x842084104296409692a3908360a2a382a04242814031432194a0a2408240321098ba42964096))).map Grid.toRows)
private def box21991_10_gram9_run64 : Option (Grid 12) := box21991_10_gram9_run64Rows.map Grid.ofRows
private theorem box21991_10_gram9_run64_eq : (box21991_10_gram9_run32.bind (run row21991Orientation.signs 19 0x842084104296409692a3908360a2a382a04242814031432194a0a2408240321098ba42964096)) = box21991_10_gram9_run64 := by decide +kernel

private theorem box21991_10_gram9_run : box21991_10_gram7_right.bind (run row21991Orientation.signs 83 0x842084104296409692a3908360a2a382a04242814031432194a0a2408240321098ba42964096a0942184a2649083428194a092a0a6909460a9409840a24082404296409660a4a094218492a3908394a0a6909460a9409840a640a240824032104296a09492a39083a25321534281403194a09460984082103210a09490832153435194a09460984053103210a08790832153548143815081408194a021809460984081303210) = box21991_10_gram9_run64 :=
  run_from_eq row21991Orientation.signs 32 51 0x842084104296409692a3908360a2a382a04242814031432194a0a2408240321098ba42964096a0942184a2649083428194a092a0a6909460a9409840a24082404296409660a4a094218492a3908394a0a6909460a9409840a640a240824032104296a09492a39083a25321534281403194a09460984082103210a09490832153435194a09460984053103210a08790832153548143815081408194a021809460984081303210 box21991_10_gram9_run0_eq (run_from_eq row21991Orientation.signs 32 19 0x842084104296409692a3908360a2a382a04242814031432194a0a2408240321098ba42964096a0942184a2649083428194a092a0a6909460a9409840a24082404296409660a4a094218492a3908394a0a6909460a9409840a640a240824032104296a09492a3 box21991_10_gram9_run32_eq (box21991_10_gram9_run64_eq))

def box21991_10_gram9 : Tree 12 := .close 83 0x842084104296409692a3908360a2a382a04242814031432194a0a2408240321098ba42964096a0942184a2649083428194a092a0a6909460a9409840a24082404296409660a4a094218492a3908394a0a6909460a9409840a640a240824032104296a09492a39083a25321534281403194a09460984082103210a09490832153435194a09460984053103210a08790832153548143815081408194a021809460984081303210
private theorem box21991_10_gram9_checked : box21991_10_gram9.checkToFrom row21991Orientation.signs (fun _ => false) box21991_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box21991_10_gram9_run (by decide +kernel)

def box21991_10_gram7 : Tree 12 := .split 15 0x90a321532180946053103210a08790a321535081805194a081303210a087 0 8 (124942074807283) box21991_10_gram8 box21991_10_gram9
private theorem box21991_10_gram7_checked : box21991_10_gram7.checkToFrom row21991Orientation.signs (fun _ => false) box21991_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box21991_10_gram7_run box21991_10_gram7_left_eq box21991_10_gram7_right_eq box21991_10_gram8_checked box21991_10_gram9_checked

def box21991_10_gram5 : Tree 12 := .split 30 0xa08790839840805194a094608130a0879083805198408130805194a0218094608130a087908380518130805181308051984081308051813080518130 0 7 (170972010597627) box21991_10_gram6 box21991_10_gram7
private theorem box21991_10_gram5_checked : box21991_10_gram5.checkToFrom row21991Orientation.signs (fun _ => false) box21991_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box21991_10_gram5_run box21991_10_gram5_left_eq box21991_10_gram5_right_eq box21991_10_gram6_checked box21991_10_gram7_checked

private theorem box21991_10_gram10_run : box21991_10_gram4_right.bind (run row21991Orientation.signs 0 0x0) = box21991_10_gram4_right :=
  run_from_zero row21991Orientation.signs 0 box21991_10_gram4_right

private def box21991_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_10_gram4_right 0 0 0 7 (170972010597627) false).map Grid.toRows)
private def box21991_10_gram10_left : Option (Grid 12) := box21991_10_gram10_leftRows.map Grid.ofRows
private theorem box21991_10_gram10_left_eq : splitChild? row21991Orientation.signs box21991_10_gram4_right 0 0 0 7 (170972010597627) false = box21991_10_gram10_left := by decide +kernel

private def box21991_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_10_gram4_right 0 0 0 7 (170972010597627) true).map Grid.toRows)
private def box21991_10_gram10_right : Option (Grid 12) := box21991_10_gram10_rightRows.map Grid.ofRows
private theorem box21991_10_gram10_right_eq : splitChild? row21991Orientation.signs box21991_10_gram4_right 0 0 0 7 (170972010597627) true = box21991_10_gram10_right := by decide +kernel

private def box21991_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_10_gram10_left.bind (run row21991Orientation.signs 32 0xb0a7a0b6b0a6b076a09476a0b6909460a640b0a7a09490a3607276b0a6909460a094a064607276b0b690a6909460607276b0b690b6a994a0a69090a3b087a087b075))).map Grid.toRows)
private def box21991_10_gram11_run0 : Option (Grid 12) := box21991_10_gram11_run0Rows.map Grid.ofRows
private theorem box21991_10_gram11_run0_eq : (box21991_10_gram10_left.bind (run row21991Orientation.signs 32 0xb0a7a0b6b0a6b076a09476a0b6909460a640b0a7a09490a3607276b0a6909460a094a064607276b0b690a6909460607276b0b690b6a994a0a69090a3b087a087b075)) = box21991_10_gram11_run0 := by decide +kernel

private def box21991_10_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_10_gram11_run0.bind (run row21991Orientation.signs 1 0xb0a7))).map Grid.toRows)
private def box21991_10_gram11_run32 : Option (Grid 12) := box21991_10_gram11_run32Rows.map Grid.ofRows
private theorem box21991_10_gram11_run32_eq : (box21991_10_gram11_run0.bind (run row21991Orientation.signs 1 0xb0a7)) = box21991_10_gram11_run32 := by decide +kernel

private theorem box21991_10_gram11_run : box21991_10_gram10_left.bind (run row21991Orientation.signs 33 0xb0a7a0b6b0a6b076a09476a0b6909460a640b0a7a09490a3607276b0a6909460a094a064607276b0b690a6909460607276b0b690b6a994a0a69090a3b087a087b075) = box21991_10_gram11_run32 :=
  run_from_eq row21991Orientation.signs 32 1 0xb0a7a0b6b0a6b076a09476a0b6909460a640b0a7a09490a3607276b0a6909460a094a064607276b0b690a6909460607276b0b690b6a994a0a69090a3b087a087b075 box21991_10_gram11_run0_eq (box21991_10_gram11_run32_eq)

def box21991_10_gram11 : Tree 12 := .close 33 0xb0a7a0b6b0a6b076a09476a0b6909460a640b0a7a09490a3607276b0a6909460a094a064607276b0b690a6909460607276b0b690b6a994a0a69090a3b087a087b075
private theorem box21991_10_gram11_checked : box21991_10_gram11.checkToFrom row21991Orientation.signs (fun _ => false) box21991_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box21991_10_gram11_run (by decide +kernel)

private def box21991_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_10_gram10_right.bind (run row21991Orientation.signs 5 0xb6a9a690a087b3757320))).map Grid.toRows)
private def box21991_10_gram12_run0 : Option (Grid 12) := box21991_10_gram12_run0Rows.map Grid.ofRows
private theorem box21991_10_gram12_run0_eq : (box21991_10_gram10_right.bind (run row21991Orientation.signs 5 0xb6a9a690a087b3757320)) = box21991_10_gram12_run0 := by decide +kernel

private theorem box21991_10_gram12_run : box21991_10_gram10_right.bind (run row21991Orientation.signs 5 0xb6a9a690a087b3757320) = box21991_10_gram12_run0 :=
  box21991_10_gram12_run0_eq

private def box21991_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_10_gram12_run0 0 0 0 8 (178983483292801) false).map Grid.toRows)
private def box21991_10_gram12_left : Option (Grid 12) := box21991_10_gram12_leftRows.map Grid.ofRows
private theorem box21991_10_gram12_left_eq : splitChild? row21991Orientation.signs box21991_10_gram12_run0 0 0 0 8 (178983483292801) false = box21991_10_gram12_left := by decide +kernel

private def box21991_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_10_gram12_run0 0 0 0 8 (178983483292801) true).map Grid.toRows)
private def box21991_10_gram12_right : Option (Grid 12) := box21991_10_gram12_rightRows.map Grid.ofRows
private theorem box21991_10_gram12_right_eq : splitChild? row21991Orientation.signs box21991_10_gram12_run0 0 0 0 8 (178983483292801) true = box21991_10_gram12_right := by decide +kernel

private def box21991_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_10_gram12_left.bind (run row21991Orientation.signs 8 0xb690908398409460b087b08390839840))).map Grid.toRows)
private def box21991_10_gram13_run0 : Option (Grid 12) := box21991_10_gram13_run0Rows.map Grid.ofRows
private theorem box21991_10_gram13_run0_eq : (box21991_10_gram12_left.bind (run row21991Orientation.signs 8 0xb690908398409460b087b08390839840)) = box21991_10_gram13_run0 := by decide +kernel

private theorem box21991_10_gram13_run : box21991_10_gram12_left.bind (run row21991Orientation.signs 8 0xb690908398409460b087b08390839840) = box21991_10_gram13_run0 :=
  box21991_10_gram13_run0_eq

private def box21991_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_10_gram13_run0 0 0 0 7 (189596562309667) false).map Grid.toRows)
private def box21991_10_gram13_left : Option (Grid 12) := box21991_10_gram13_leftRows.map Grid.ofRows
private theorem box21991_10_gram13_left_eq : splitChild? row21991Orientation.signs box21991_10_gram13_run0 0 0 0 7 (189596562309667) false = box21991_10_gram13_left := by decide +kernel

private def box21991_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_10_gram13_run0 0 0 0 7 (189596562309667) true).map Grid.toRows)
private def box21991_10_gram13_right : Option (Grid 12) := box21991_10_gram13_rightRows.map Grid.ofRows
private theorem box21991_10_gram13_right_eq : splitChild? row21991Orientation.signs box21991_10_gram13_run0 0 0 0 7 (189596562309667) true = box21991_10_gram13_right := by decide +kernel

private def box21991_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_10_gram13_left.bind (run row21991Orientation.signs 25 0x6130631063a961a460a4a69494a063a0a9609460a640a1304096a06490a3607276b094a0a690a960a640b087a087607276b0))).map Grid.toRows)
private def box21991_10_gram14_run0 : Option (Grid 12) := box21991_10_gram14_run0Rows.map Grid.ofRows
private theorem box21991_10_gram14_run0_eq : (box21991_10_gram13_left.bind (run row21991Orientation.signs 25 0x6130631063a961a460a4a69494a063a0a9609460a640a1304096a06490a3607276b094a0a690a960a640b087a087607276b0)) = box21991_10_gram14_run0 := by decide +kernel

private theorem box21991_10_gram14_run : box21991_10_gram13_left.bind (run row21991Orientation.signs 25 0x6130631063a961a460a4a69494a063a0a9609460a640a1304096a06490a3607276b094a0a690a960a640b087a087607276b0) = box21991_10_gram14_run0 :=
  box21991_10_gram14_run0_eq

def box21991_10_gram14 : Tree 12 := .close 25 0x6130631063a961a460a4a69494a063a0a9609460a640a1304096a06490a3607276b094a0a690a960a640b087a087607276b0
private theorem box21991_10_gram14_checked : box21991_10_gram14.checkToFrom row21991Orientation.signs (fun _ => false) box21991_10_gram13_left = true :=
  Tree.checkToFrom_close_eq box21991_10_gram14_run (by decide +kernel)

private def box21991_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_10_gram13_right.bind (run row21991Orientation.signs 19 0xa3b873b8b37590a3a273a3b873b8b387b37573b8b375b17586a4a640713073b8a087b3757320))).map Grid.toRows)
private def box21991_10_gram15_run0 : Option (Grid 12) := box21991_10_gram15_run0Rows.map Grid.ofRows
private theorem box21991_10_gram15_run0_eq : (box21991_10_gram13_right.bind (run row21991Orientation.signs 19 0xa3b873b8b37590a3a273a3b873b8b387b37573b8b375b17586a4a640713073b8a087b3757320)) = box21991_10_gram15_run0 := by decide +kernel

private theorem box21991_10_gram15_run : box21991_10_gram13_right.bind (run row21991Orientation.signs 19 0xa3b873b8b37590a3a273a3b873b8b387b37573b8b375b17586a4a640713073b8a087b3757320) = box21991_10_gram15_run0 :=
  box21991_10_gram15_run0_eq

private def box21991_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_10_gram15_run0 0 0 0 8 (164364667928348) false).map Grid.toRows)
private def box21991_10_gram15_left : Option (Grid 12) := box21991_10_gram15_leftRows.map Grid.ofRows
private theorem box21991_10_gram15_left_eq : splitChild? row21991Orientation.signs box21991_10_gram15_run0 0 0 0 8 (164364667928348) false = box21991_10_gram15_left := by decide +kernel

private def box21991_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_10_gram15_run0 0 0 0 8 (164364667928348) true).map Grid.toRows)
private def box21991_10_gram15_right : Option (Grid 12) := box21991_10_gram15_rightRows.map Grid.ofRows
private theorem box21991_10_gram15_right_eq : splitChild? row21991Orientation.signs box21991_10_gram15_run0 0 0 0 8 (164364667928348) true = box21991_10_gram15_right := by decide +kernel

private def box21991_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_10_gram15_left.bind (run row21991Orientation.signs 32 0x4310409660526581403186214321213032104296218661a4658286b1435161b094a092a0b690a690a960a6408640a1302130a3b8b387b187b087a087b37561a49083a2735481438150814081a690738032808270a1308130))).map Grid.toRows)
private def box21991_10_gram16_run0 : Option (Grid 12) := box21991_10_gram16_run0Rows.map Grid.ofRows
private theorem box21991_10_gram16_run0_eq : (box21991_10_gram15_left.bind (run row21991Orientation.signs 32 0x4310409660526581403186214321213032104296218661a4658286b1435161b094a092a0b690a690a960a6408640a1302130a3b8b387b187b087a087b37561a49083a2735481438150814081a690738032808270a1308130)) = box21991_10_gram16_run0 := by decide +kernel

private def box21991_10_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_10_gram16_run0.bind (run row21991Orientation.signs 12 0x4310409660526581403186214321213032104296218661a4))).map Grid.toRows)
private def box21991_10_gram16_run32 : Option (Grid 12) := box21991_10_gram16_run32Rows.map Grid.ofRows
private theorem box21991_10_gram16_run32_eq : (box21991_10_gram16_run0.bind (run row21991Orientation.signs 12 0x4310409660526581403186214321213032104296218661a4)) = box21991_10_gram16_run32 := by decide +kernel

private theorem box21991_10_gram16_run : box21991_10_gram15_left.bind (run row21991Orientation.signs 44 0x4310409660526581403186214321213032104296218661a4658286b1435161b094a092a0b690a690a960a6408640a1302130a3b8b387b187b087a087b37561a49083a2735481438150814081a690738032808270a1308130) = box21991_10_gram16_run32 :=
  run_from_eq row21991Orientation.signs 32 12 0x4310409660526581403186214321213032104296218661a4658286b1435161b094a092a0b690a690a960a6408640a1302130a3b8b387b187b087a087b37561a49083a2735481438150814081a690738032808270a1308130 box21991_10_gram16_run0_eq (box21991_10_gram16_run32_eq)

def box21991_10_gram16 : Tree 12 := .close 44 0x4310409660526581403186214321213032104296218661a4658286b1435161b094a092a0b690a690a960a6408640a1302130a3b8b387b187b087a087b37561a49083a2735481438150814081a690738032808270a1308130
private theorem box21991_10_gram16_checked : box21991_10_gram16.checkToFrom row21991Orientation.signs (fun _ => false) box21991_10_gram15_left = true :=
  Tree.checkToFrom_close_eq box21991_10_gram16_run (by decide +kernel)

private def box21991_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_10_gram15_right.bind (run row21991Orientation.signs 32 0xa083a382a342a042428182414031432132a0a2402130321084ba429621a4a06492a343a2428140314321b4a094a0a690b4909460a94021303210429621a492a3a27343a24281403194a02130321084ba429621a492a3a27343a242814031b4a094a0b4909460a94021303210429621a492a3a27343a24281403194a021303210429621a443a24281403192a032a0213042962184a27343a292a032a0429690a3a27394a092a032a0a130a3b8b387b087a087b37590a3a2734381428132a073808270946082308130))).map Grid.toRows)
private def box21991_10_gram17_run0 : Option (Grid 12) := box21991_10_gram17_run0Rows.map Grid.ofRows
private theorem box21991_10_gram17_run0_eq : (box21991_10_gram15_right.bind (run row21991Orientation.signs 32 0xa083a382a342a042428182414031432132a0a2402130321084ba429621a4a06492a343a2428140314321b4a094a0a690b4909460a94021303210429621a492a3a27343a24281403194a02130321084ba429621a492a3a27343a242814031b4a094a0b4909460a94021303210429621a492a3a27343a24281403194a021303210429621a443a24281403192a032a0213042962184a27343a292a032a0429690a3a27394a092a032a0a130a3b8b387b087a087b37590a3a2734381428132a073808270946082308130)) = box21991_10_gram17_run0 := by decide +kernel

private def box21991_10_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_10_gram17_run0.bind (run row21991Orientation.signs 32 0xa083a382a342a042428182414031432132a0a2402130321084ba429621a4a06492a343a2428140314321b4a094a0a690b4909460a94021303210429621a492a3a27343a24281403194a02130321084ba429621a492a3a27343a242814031b4a094a0b4909460a94021303210429621a492a3a27343a24281403194a021303210429621a443a24281))).map Grid.toRows)
private def box21991_10_gram17_run32 : Option (Grid 12) := box21991_10_gram17_run32Rows.map Grid.ofRows
private theorem box21991_10_gram17_run32_eq : (box21991_10_gram17_run0.bind (run row21991Orientation.signs 32 0xa083a382a342a042428182414031432132a0a2402130321084ba429621a4a06492a343a2428140314321b4a094a0a690b4909460a94021303210429621a492a3a27343a24281403194a02130321084ba429621a492a3a27343a242814031b4a094a0b4909460a94021303210429621a492a3a27343a24281403194a021303210429621a443a24281)) = box21991_10_gram17_run32 := by decide +kernel

private def box21991_10_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_10_gram17_run32.bind (run row21991Orientation.signs 32 0xa083a382a342a042428182414031432132a0a2402130321084ba429621a4a06492a343a2428140314321b4a094a0a690b4909460a94021303210429621a492a3a27343a242814031))).map Grid.toRows)
private def box21991_10_gram17_run64 : Option (Grid 12) := box21991_10_gram17_run64Rows.map Grid.ofRows
private theorem box21991_10_gram17_run64_eq : (box21991_10_gram17_run32.bind (run row21991Orientation.signs 32 0xa083a382a342a042428182414031432132a0a2402130321084ba429621a4a06492a343a2428140314321b4a094a0a690b4909460a94021303210429621a492a3a27343a242814031)) = box21991_10_gram17_run64 := by decide +kernel

private def box21991_10_gram17_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_10_gram17_run64.bind (run row21991Orientation.signs 4 0xa083a382a342a042))).map Grid.toRows)
private def box21991_10_gram17_run96 : Option (Grid 12) := box21991_10_gram17_run96Rows.map Grid.ofRows
private theorem box21991_10_gram17_run96_eq : (box21991_10_gram17_run64.bind (run row21991Orientation.signs 4 0xa083a382a342a042)) = box21991_10_gram17_run96 := by decide +kernel

private theorem box21991_10_gram17_run : box21991_10_gram15_right.bind (run row21991Orientation.signs 100 0xa083a382a342a042428182414031432132a0a2402130321084ba429621a4a06492a343a2428140314321b4a094a0a690b4909460a94021303210429621a492a3a27343a24281403194a02130321084ba429621a492a3a27343a242814031b4a094a0b4909460a94021303210429621a492a3a27343a24281403194a021303210429621a443a24281403192a032a0213042962184a27343a292a032a0429690a3a27394a092a032a0a130a3b8b387b087a087b37590a3a2734381428132a073808270946082308130) = box21991_10_gram17_run96 :=
  run_from_eq row21991Orientation.signs 32 68 0xa083a382a342a042428182414031432132a0a2402130321084ba429621a4a06492a343a2428140314321b4a094a0a690b4909460a94021303210429621a492a3a27343a24281403194a02130321084ba429621a492a3a27343a242814031b4a094a0b4909460a94021303210429621a492a3a27343a24281403194a021303210429621a443a24281403192a032a0213042962184a27343a292a032a0429690a3a27394a092a032a0a130a3b8b387b087a087b37590a3a2734381428132a073808270946082308130 box21991_10_gram17_run0_eq (run_from_eq row21991Orientation.signs 32 36 0xa083a382a342a042428182414031432132a0a2402130321084ba429621a4a06492a343a2428140314321b4a094a0a690b4909460a94021303210429621a492a3a27343a24281403194a02130321084ba429621a492a3a27343a242814031b4a094a0b4909460a94021303210429621a492a3a27343a24281403194a021303210429621a443a24281 box21991_10_gram17_run32_eq (run_from_eq row21991Orientation.signs 32 4 0xa083a382a342a042428182414031432132a0a2402130321084ba429621a4a06492a343a2428140314321b4a094a0a690b4909460a94021303210429621a492a3a27343a242814031 box21991_10_gram17_run64_eq (box21991_10_gram17_run96_eq)))

def box21991_10_gram17 : Tree 12 := .close 100 0xa083a382a342a042428182414031432132a0a2402130321084ba429621a4a06492a343a2428140314321b4a094a0a690b4909460a94021303210429621a492a3a27343a24281403194a02130321084ba429621a492a3a27343a242814031b4a094a0b4909460a94021303210429621a492a3a27343a24281403194a021303210429621a443a24281403192a032a0213042962184a27343a292a032a0429690a3a27394a092a032a0a130a3b8b387b087a087b37590a3a2734381428132a073808270946082308130
private theorem box21991_10_gram17_checked : box21991_10_gram17.checkToFrom row21991Orientation.signs (fun _ => false) box21991_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box21991_10_gram17_run (by decide +kernel)

def box21991_10_gram15 : Tree 12 := .split 19 0xa3b873b8b37590a3a273a3b873b8b387b37573b8b375b17586a4a640713073b8a087b3757320 0 8 (164364667928348) box21991_10_gram16 box21991_10_gram17
private theorem box21991_10_gram15_checked : box21991_10_gram15.checkToFrom row21991Orientation.signs (fun _ => false) box21991_10_gram13_right = true :=
  Tree.checkToFrom_split_eq box21991_10_gram15_run box21991_10_gram15_left_eq box21991_10_gram15_right_eq box21991_10_gram16_checked box21991_10_gram17_checked

def box21991_10_gram13 : Tree 12 := .split 8 0xb690908398409460b087b08390839840 0 7 (189596562309667) box21991_10_gram14 box21991_10_gram15
private theorem box21991_10_gram13_checked : box21991_10_gram13.checkToFrom row21991Orientation.signs (fun _ => false) box21991_10_gram12_left = true :=
  Tree.checkToFrom_split_eq box21991_10_gram13_run box21991_10_gram13_left_eq box21991_10_gram13_right_eq box21991_10_gram14_checked box21991_10_gram15_checked

private def box21991_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_10_gram12_right.bind (run row21991Orientation.signs 8 0xb690a28782a7a287b0872185b0838230))).map Grid.toRows)
private def box21991_10_gram18_run0 : Option (Grid 12) := box21991_10_gram18_run0Rows.map Grid.ofRows
private theorem box21991_10_gram18_run0_eq : (box21991_10_gram12_right.bind (run row21991Orientation.signs 8 0xb690a28782a7a287b0872185b0838230)) = box21991_10_gram18_run0 := by decide +kernel

private theorem box21991_10_gram18_run : box21991_10_gram12_right.bind (run row21991Orientation.signs 8 0xb690a28782a7a287b0872185b0838230) = box21991_10_gram18_run0 :=
  box21991_10_gram18_run0_eq

private def box21991_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_10_gram18_run0 0 0 0 7 (189596562309667) false).map Grid.toRows)
private def box21991_10_gram18_left : Option (Grid 12) := box21991_10_gram18_leftRows.map Grid.ofRows
private theorem box21991_10_gram18_left_eq : splitChild? row21991Orientation.signs box21991_10_gram18_run0 0 0 0 7 (189596562309667) false = box21991_10_gram18_left := by decide +kernel

private def box21991_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_10_gram18_run0 0 0 0 7 (189596562309667) true).map Grid.toRows)
private def box21991_10_gram18_right : Option (Grid 12) := box21991_10_gram18_rightRows.map Grid.ofRows
private theorem box21991_10_gram18_right_eq : splitChild? row21991Orientation.signs box21991_10_gram18_run0 0 0 0 7 (189596562309667) true = box21991_10_gram18_right := by decide +kernel

private def box21991_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_10_gram18_left.bind (run row21991Orientation.signs 32 0x974197b09460712074ba219661a4719492a390a3a382b490a190619094609160a940213074ba40b7b4a7a28761a4a094916490a3a38261729762827197b076b074b094a032a0b690a690b4909460a940213074ba40b7b4a7a287a18771b461a4a09492a390a3a382827174b094a032a0a690b490a940213074ba40b7b4a7a287a187b17571b4827174b094a032a0b490213074ba40b7b4a7b17571b4a09474b094a032a0b490a94074ba40b7b4a7b17571b474b094a0b49074baa09494a0b4909460b17590a3b4a094a0b4907130b087a087607276b07380))).map Grid.toRows)
private def box21991_10_gram19_run0 : Option (Grid 12) := box21991_10_gram19_run0Rows.map Grid.ofRows
private theorem box21991_10_gram19_run0_eq : (box21991_10_gram18_left.bind (run row21991Orientation.signs 32 0x974197b09460712074ba219661a4719492a390a3a382b490a190619094609160a940213074ba40b7b4a7a28761a4a094916490a3a38261729762827197b076b074b094a032a0b690a690b4909460a940213074ba40b7b4a7a287a18771b461a4a09492a390a3a382827174b094a032a0a690b490a940213074ba40b7b4a7a287a187b17571b4827174b094a032a0b490213074ba40b7b4a7b17571b4a09474b094a032a0b490a94074ba40b7b4a7b17571b474b094a0b49074baa09494a0b4909460b17590a3b4a094a0b4907130b087a087607276b07380)) = box21991_10_gram19_run0 := by decide +kernel

private def box21991_10_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_10_gram19_run0.bind (run row21991Orientation.signs 32 0x974197b09460712074ba219661a4719492a390a3a382b490a190619094609160a940213074ba40b7b4a7a28761a4a094916490a3a38261729762827197b076b074b094a032a0b690a690b4909460a940213074ba40b7b4a7a287a18771b461a4a09492a390a3a382827174b094a032a0a690b490a940213074ba40b7b4a7a287a187b17571b4827174b094a032a0b490213074ba40b7b4a7))).map Grid.toRows)
private def box21991_10_gram19_run32 : Option (Grid 12) := box21991_10_gram19_run32Rows.map Grid.ofRows
private theorem box21991_10_gram19_run32_eq : (box21991_10_gram19_run0.bind (run row21991Orientation.signs 32 0x974197b09460712074ba219661a4719492a390a3a382b490a190619094609160a940213074ba40b7b4a7a28761a4a094916490a3a38261729762827197b076b074b094a032a0b690a690b4909460a940213074ba40b7b4a7a287a18771b461a4a09492a390a3a382827174b094a032a0a690b490a940213074ba40b7b4a7a287a187b17571b4827174b094a032a0b490213074ba40b7b4a7)) = box21991_10_gram19_run32 := by decide +kernel

private def box21991_10_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_10_gram19_run32.bind (run row21991Orientation.signs 32 0x974197b09460712074ba219661a4719492a390a3a382b490a190619094609160a940213074ba40b7b4a7a28761a4a094916490a3a38261729762827197b076b074b094a032a0b690a690b4909460a940213074ba40b7b4a7))).map Grid.toRows)
private def box21991_10_gram19_run64 : Option (Grid 12) := box21991_10_gram19_run64Rows.map Grid.ofRows
private theorem box21991_10_gram19_run64_eq : (box21991_10_gram19_run32.bind (run row21991Orientation.signs 32 0x974197b09460712074ba219661a4719492a390a3a382b490a190619094609160a940213074ba40b7b4a7a28761a4a094916490a3a38261729762827197b076b074b094a032a0b690a690b4909460a940213074ba40b7b4a7)) = box21991_10_gram19_run64 := by decide +kernel

private def box21991_10_gram19_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_10_gram19_run64.bind (run row21991Orientation.signs 12 0x974197b09460712074ba219661a4719492a390a3a382b490))).map Grid.toRows)
private def box21991_10_gram19_run96 : Option (Grid 12) := box21991_10_gram19_run96Rows.map Grid.ofRows
private theorem box21991_10_gram19_run96_eq : (box21991_10_gram19_run64.bind (run row21991Orientation.signs 12 0x974197b09460712074ba219661a4719492a390a3a382b490)) = box21991_10_gram19_run96 := by decide +kernel

private theorem box21991_10_gram19_run : box21991_10_gram18_left.bind (run row21991Orientation.signs 108 0x974197b09460712074ba219661a4719492a390a3a382b490a190619094609160a940213074ba40b7b4a7a28761a4a094916490a3a38261729762827197b076b074b094a032a0b690a690b4909460a940213074ba40b7b4a7a287a18771b461a4a09492a390a3a382827174b094a032a0a690b490a940213074ba40b7b4a7a287a187b17571b4827174b094a032a0b490213074ba40b7b4a7b17571b4a09474b094a032a0b490a94074ba40b7b4a7b17571b474b094a0b49074baa09494a0b4909460b17590a3b4a094a0b4907130b087a087607276b07380) = box21991_10_gram19_run96 :=
  run_from_eq row21991Orientation.signs 32 76 0x974197b09460712074ba219661a4719492a390a3a382b490a190619094609160a940213074ba40b7b4a7a28761a4a094916490a3a38261729762827197b076b074b094a032a0b690a690b4909460a940213074ba40b7b4a7a287a18771b461a4a09492a390a3a382827174b094a032a0a690b490a940213074ba40b7b4a7a287a187b17571b4827174b094a032a0b490213074ba40b7b4a7b17571b4a09474b094a032a0b490a94074ba40b7b4a7b17571b474b094a0b49074baa09494a0b4909460b17590a3b4a094a0b4907130b087a087607276b07380 box21991_10_gram19_run0_eq (run_from_eq row21991Orientation.signs 32 44 0x974197b09460712074ba219661a4719492a390a3a382b490a190619094609160a940213074ba40b7b4a7a28761a4a094916490a3a38261729762827197b076b074b094a032a0b690a690b4909460a940213074ba40b7b4a7a287a18771b461a4a09492a390a3a382827174b094a032a0a690b490a940213074ba40b7b4a7a287a187b17571b4827174b094a032a0b490213074ba40b7b4a7 box21991_10_gram19_run32_eq (run_from_eq row21991Orientation.signs 32 12 0x974197b09460712074ba219661a4719492a390a3a382b490a190619094609160a940213074ba40b7b4a7a28761a4a094916490a3a38261729762827197b076b074b094a032a0b690a690b4909460a940213074ba40b7b4a7 box21991_10_gram19_run64_eq (box21991_10_gram19_run96_eq)))

def box21991_10_gram19 : Tree 12 := .close 108 0x974197b09460712074ba219661a4719492a390a3a382b490a190619094609160a940213074ba40b7b4a7a28761a4a094916490a3a38261729762827197b076b074b094a032a0b690a690b4909460a940213074ba40b7b4a7a287a18771b461a4a09492a390a3a382827174b094a032a0a690b490a940213074ba40b7b4a7a287a187b17571b4827174b094a032a0b490213074ba40b7b4a7b17571b4a09474b094a032a0b490a94074ba40b7b4a7b17571b474b094a0b49074baa09494a0b4909460b17590a3b4a094a0b4907130b087a087607276b07380
private theorem box21991_10_gram19_checked : box21991_10_gram19.checkToFrom row21991Orientation.signs (fun _ => false) box21991_10_gram18_left = true :=
  Tree.checkToFrom_close_eq box21991_10_gram19_run (by decide +kernel)

private def box21991_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_10_gram18_right.bind (run row21991Orientation.signs 8 0x213094a032a0a3b8b387a087b3757320))).map Grid.toRows)
private def box21991_10_gram20_run0 : Option (Grid 12) := box21991_10_gram20_run0Rows.map Grid.ofRows
private theorem box21991_10_gram20_run0_eq : (box21991_10_gram18_right.bind (run row21991Orientation.signs 8 0x213094a032a0a3b8b387a087b3757320)) = box21991_10_gram20_run0 := by decide +kernel

private theorem box21991_10_gram20_run : box21991_10_gram18_right.bind (run row21991Orientation.signs 8 0x213094a032a0a3b8b387a087b3757320) = box21991_10_gram20_run0 :=
  box21991_10_gram20_run0_eq

private def box21991_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_10_gram20_run0 0 0 0 8 (193602298657254) false).map Grid.toRows)
private def box21991_10_gram20_left : Option (Grid 12) := box21991_10_gram20_leftRows.map Grid.ofRows
private theorem box21991_10_gram20_left_eq : splitChild? row21991Orientation.signs box21991_10_gram20_run0 0 0 0 8 (193602298657254) false = box21991_10_gram20_left := by decide +kernel

private def box21991_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_10_gram20_run0 0 0 0 8 (193602298657254) true).map Grid.toRows)
private def box21991_10_gram20_right : Option (Grid 12) := box21991_10_gram20_rightRows.map Grid.ofRows
private theorem box21991_10_gram20_right_eq : splitChild? row21991Orientation.signs box21991_10_gram20_run0 0 0 0 8 (193602298657254) true = box21991_10_gram20_right := by decide +kernel

private def box21991_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_10_gram20_left.bind (run row21991Orientation.signs 32 0x824184ba429692a3b4a094a032a0b4909460403143212130a3b842962185b37592a390a343a2753294a032a0a3b8b387a287b087a0874296b37592a390a3a38275324281738082708130))).map Grid.toRows)
private def box21991_10_gram21_run0 : Option (Grid 12) := box21991_10_gram21_run0Rows.map Grid.ofRows
private theorem box21991_10_gram21_run0_eq : (box21991_10_gram20_left.bind (run row21991Orientation.signs 32 0x824184ba429692a3b4a094a032a0b4909460403143212130a3b842962185b37592a390a343a2753294a032a0a3b8b387a287b087a0874296b37592a390a3a38275324281738082708130)) = box21991_10_gram21_run0 := by decide +kernel

private def box21991_10_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_10_gram21_run0.bind (run row21991Orientation.signs 5 0x824184ba429692a3b4a0))).map Grid.toRows)
private def box21991_10_gram21_run32 : Option (Grid 12) := box21991_10_gram21_run32Rows.map Grid.ofRows
private theorem box21991_10_gram21_run32_eq : (box21991_10_gram21_run0.bind (run row21991Orientation.signs 5 0x824184ba429692a3b4a0)) = box21991_10_gram21_run32 := by decide +kernel

private theorem box21991_10_gram21_run : box21991_10_gram20_left.bind (run row21991Orientation.signs 37 0x824184ba429692a3b4a094a032a0b4909460403143212130a3b842962185b37592a390a343a2753294a032a0a3b8b387a287b087a0874296b37592a390a3a38275324281738082708130) = box21991_10_gram21_run32 :=
  run_from_eq row21991Orientation.signs 32 5 0x824184ba429692a3b4a094a032a0b4909460403143212130a3b842962185b37592a390a343a2753294a032a0a3b8b387a287b087a0874296b37592a390a3a38275324281738082708130 box21991_10_gram21_run0_eq (box21991_10_gram21_run32_eq)

def box21991_10_gram21 : Tree 12 := .close 37 0x824184ba429692a3b4a094a032a0b4909460403143212130a3b842962185b37592a390a343a2753294a032a0a3b8b387a287b087a0874296b37592a390a3a38275324281738082708130
private theorem box21991_10_gram21_checked : box21991_10_gram21.checkToFrom row21991Orientation.signs (fun _ => false) box21991_10_gram20_left = true :=
  Tree.checkToFrom_close_eq box21991_10_gram21_run (by decide +kernel)

private def box21991_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_10_gram20_right.bind (run row21991Orientation.signs 5 0x31203287218582308130))).map Grid.toRows)
private def box21991_10_gram22_run0 : Option (Grid 12) := box21991_10_gram22_run0Rows.map Grid.ofRows
private theorem box21991_10_gram22_run0_eq : (box21991_10_gram20_right.bind (run row21991Orientation.signs 5 0x31203287218582308130)) = box21991_10_gram22_run0 := by decide +kernel

private theorem box21991_10_gram22_run : box21991_10_gram20_right.bind (run row21991Orientation.signs 5 0x31203287218582308130) = box21991_10_gram22_run0 :=
  box21991_10_gram22_run0_eq

def box21991_10_gram22 : Tree 12 := .close 5 0x31203287218582308130
private theorem box21991_10_gram22_checked : box21991_10_gram22.checkToFrom row21991Orientation.signs (fun _ => false) box21991_10_gram20_right = true :=
  Tree.checkToFrom_close_eq box21991_10_gram22_run (by decide +kernel)

def box21991_10_gram20 : Tree 12 := .split 8 0x213094a032a0a3b8b387a087b3757320 0 8 (193602298657254) box21991_10_gram21 box21991_10_gram22
private theorem box21991_10_gram20_checked : box21991_10_gram20.checkToFrom row21991Orientation.signs (fun _ => false) box21991_10_gram18_right = true :=
  Tree.checkToFrom_split_eq box21991_10_gram20_run box21991_10_gram20_left_eq box21991_10_gram20_right_eq box21991_10_gram21_checked box21991_10_gram22_checked

def box21991_10_gram18 : Tree 12 := .split 8 0xb690a28782a7a287b0872185b0838230 0 7 (189596562309667) box21991_10_gram19 box21991_10_gram20
private theorem box21991_10_gram18_checked : box21991_10_gram18.checkToFrom row21991Orientation.signs (fun _ => false) box21991_10_gram12_right = true :=
  Tree.checkToFrom_split_eq box21991_10_gram18_run box21991_10_gram18_left_eq box21991_10_gram18_right_eq box21991_10_gram19_checked box21991_10_gram20_checked

def box21991_10_gram12 : Tree 12 := .split 5 0xb6a9a690a087b3757320 0 8 (178983483292801) box21991_10_gram13 box21991_10_gram18
private theorem box21991_10_gram12_checked : box21991_10_gram12.checkToFrom row21991Orientation.signs (fun _ => false) box21991_10_gram10_right = true :=
  Tree.checkToFrom_split_eq box21991_10_gram12_run box21991_10_gram12_left_eq box21991_10_gram12_right_eq box21991_10_gram13_checked box21991_10_gram18_checked

def box21991_10_gram10 : Tree 12 := .split 0 0x0 0 7 (170972010597627) box21991_10_gram11 box21991_10_gram12
private theorem box21991_10_gram10_checked : box21991_10_gram10.checkToFrom row21991Orientation.signs (fun _ => false) box21991_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box21991_10_gram10_run box21991_10_gram10_left_eq box21991_10_gram10_right_eq box21991_10_gram11_checked box21991_10_gram12_checked

def box21991_10_gram4 : Tree 12 := .split 5 0x50212130321082a7a253 0 8 (149745852563895) box21991_10_gram5 box21991_10_gram10
theorem box21991_10_gram4_checked : box21991_10_gram4.checkToFrom row21991Orientation.signs (fun _ => false) box21991_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box21991_10_gram4_run box21991_10_gram4_left_eq box21991_10_gram4_right_eq box21991_10_gram5_checked box21991_10_gram10_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
