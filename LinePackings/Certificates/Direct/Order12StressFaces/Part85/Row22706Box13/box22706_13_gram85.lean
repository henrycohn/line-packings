module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box13.Bounds

/-! # Gram checks for row 22706 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22706_13_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram84_left.bind (run row22706Orientation.signs 10 0xb460b083807370a4a754a154a054a74343514051))).map Grid.toRows)
private def box22706_13_gram85_run0 : Option (Grid 12) := box22706_13_gram85_run0Rows.map Grid.ofRows
private theorem box22706_13_gram85_run0_eq : (box22706_13_gram84_left.bind (run row22706Orientation.signs 10 0xb460b083807370a4a754a154a054a74343514051)) = box22706_13_gram85_run0 := by decide +kernel

private theorem box22706_13_gram85_run : box22706_13_gram84_left.bind (run row22706Orientation.signs 10 0xb460b083807370a4a754a154a054a74343514051) = box22706_13_gram85_run0 :=
  box22706_13_gram85_run0_eq

private def box22706_13_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram85_run0 0 0 0 5 (200919752232830) false).map Grid.toRows)
private def box22706_13_gram85_left : Option (Grid 12) := box22706_13_gram85_leftRows.map Grid.ofRows
private theorem box22706_13_gram85_left_eq : splitChild? row22706Orientation.signs box22706_13_gram85_run0 0 0 0 5 (200919752232830) false = box22706_13_gram85_left := by decide +kernel

private def box22706_13_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram85_run0 0 0 0 5 (200919752232830) true).map Grid.toRows)
private def box22706_13_gram85_right : Option (Grid 12) := box22706_13_gram85_rightRows.map Grid.ofRows
private theorem box22706_13_gram85_right_eq : splitChild? row22706Orientation.signs box22706_13_gram85_run0 0 0 0 5 (200919752232830) true = box22706_13_gram85_right := by decide +kernel

private def box22706_13_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram85_left.bind (run row22706Orientation.signs 32 0xb296b064b083b3a2b4a0b940b296b083b3a2b4a0b940b296b064b4a0b940b064b4a0b064b083b3a2b296b9a0b4a0b064b4a0b083b3a2b2a68053753292a06490a940a6403210a2536052a3517351a051405185313250215065405310))).map Grid.toRows)
private def box22706_13_gram86_run0 : Option (Grid 12) := box22706_13_gram86_run0Rows.map Grid.ofRows
private theorem box22706_13_gram86_run0_eq : (box22706_13_gram85_left.bind (run row22706Orientation.signs 32 0xb296b064b083b3a2b4a0b940b296b083b3a2b4a0b940b296b064b4a0b940b064b4a0b064b083b3a2b296b9a0b4a0b064b4a0b083b3a2b2a68053753292a06490a940a6403210a2536052a3517351a051405185313250215065405310)) = box22706_13_gram86_run0 := by decide +kernel

private def box22706_13_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram86_run0.bind (run row22706Orientation.signs 14 0xb296b064b083b3a2b4a0b940b296b083b3a2b4a0b940b296b064b4a0))).map Grid.toRows)
private def box22706_13_gram86_run32 : Option (Grid 12) := box22706_13_gram86_run32Rows.map Grid.ofRows
private theorem box22706_13_gram86_run32_eq : (box22706_13_gram86_run0.bind (run row22706Orientation.signs 14 0xb296b064b083b3a2b4a0b940b296b083b3a2b4a0b940b296b064b4a0)) = box22706_13_gram86_run32 := by decide +kernel

private theorem box22706_13_gram86_run : box22706_13_gram85_left.bind (run row22706Orientation.signs 46 0xb296b064b083b3a2b4a0b940b296b083b3a2b4a0b940b296b064b4a0b940b064b4a0b064b083b3a2b296b9a0b4a0b064b4a0b083b3a2b2a68053753292a06490a940a6403210a2536052a3517351a051405185313250215065405310) = box22706_13_gram86_run32 :=
  run_from_eq row22706Orientation.signs 32 14 0xb296b064b083b3a2b4a0b940b296b083b3a2b4a0b940b296b064b4a0b940b064b4a0b064b083b3a2b296b9a0b4a0b064b4a0b083b3a2b2a68053753292a06490a940a6403210a2536052a3517351a051405185313250215065405310 box22706_13_gram86_run0_eq (box22706_13_gram86_run32_eq)

private def box22706_13_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram86_run32 0 0 4 5 (117744795873805) false).map Grid.toRows)
private def box22706_13_gram86_left : Option (Grid 12) := box22706_13_gram86_leftRows.map Grid.ofRows
private theorem box22706_13_gram86_left_eq : splitChild? row22706Orientation.signs box22706_13_gram86_run32 0 0 4 5 (117744795873805) false = box22706_13_gram86_left := by decide +kernel

private def box22706_13_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram86_run32 0 0 4 5 (117744795873805) true).map Grid.toRows)
private def box22706_13_gram86_right : Option (Grid 12) := box22706_13_gram86_rightRows.map Grid.ofRows
private theorem box22706_13_gram86_right_eq : splitChild? row22706Orientation.signs box22706_13_gram86_run32 0 0 4 5 (117744795873805) true = box22706_13_gram86_right := by decide +kernel

private def box22706_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram86_left.bind (run row22706Orientation.signs 32 0x32b8b29682b1b940b296b1a5b083b3a2b1a2b072b781b9a0b4a092a0a940b540b29670a490a3b283b083a253b3a2b1a28271a351a051b4a092a0b940a940b29671a4b064a754a154a0544051b940))).map Grid.toRows)
private def box22706_13_gram87_run0 : Option (Grid 12) := box22706_13_gram87_run0Rows.map Grid.ofRows
private theorem box22706_13_gram87_run0_eq : (box22706_13_gram86_left.bind (run row22706Orientation.signs 32 0x32b8b29682b1b940b296b1a5b083b3a2b1a2b072b781b9a0b4a092a0a940b540b29670a490a3b283b083a253b3a2b1a28271a351a051b4a092a0b940a940b29671a4b064a754a154a0544051b940)) = box22706_13_gram87_run0 := by decide +kernel

private def box22706_13_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram87_run0.bind (run row22706Orientation.signs 7 0x32b8b29682b1b940b296b1a5b083))).map Grid.toRows)
private def box22706_13_gram87_run32 : Option (Grid 12) := box22706_13_gram87_run32Rows.map Grid.ofRows
private theorem box22706_13_gram87_run32_eq : (box22706_13_gram87_run0.bind (run row22706Orientation.signs 7 0x32b8b29682b1b940b296b1a5b083)) = box22706_13_gram87_run32 := by decide +kernel

private theorem box22706_13_gram87_run : box22706_13_gram86_left.bind (run row22706Orientation.signs 39 0x32b8b29682b1b940b296b1a5b083b3a2b1a2b072b781b9a0b4a092a0a940b540b29670a490a3b283b083a253b3a2b1a28271a351a051b4a092a0b940a940b29671a4b064a754a154a0544051b940) = box22706_13_gram87_run32 :=
  run_from_eq row22706Orientation.signs 32 7 0x32b8b29682b1b940b296b1a5b083b3a2b1a2b072b781b9a0b4a092a0a940b540b29670a490a3b283b083a253b3a2b1a28271a351a051b4a092a0b940a940b29671a4b064a754a154a0544051b940 box22706_13_gram87_run0_eq (box22706_13_gram87_run32_eq)

def box22706_13_gram87 : Tree 12 := .close 39 0x32b8b29682b1b940b296b1a5b083b3a2b1a2b072b781b9a0b4a092a0a940b540b29670a490a3b283b083a253b3a2b1a28271a351a051b4a092a0b940a940b29671a4b064a754a154a0544051b940
private theorem box22706_13_gram87_checked : box22706_13_gram87.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram86_left = true :=
  Tree.checkToFrom_close_eq box22706_13_gram87_run (by decide +kernel)

private def box22706_13_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram86_right.bind (run row22706Orientation.signs 32 0x312032b8b296b28382b1b940b340b296b083b3a2b1a2b072b132b781b9a0b4a092a0a940b29670a4b06490a3b283b083a253b3a2b1a28271a351a051b9a0b4a092a0a940b29671a4b064a754a154a054b0839043b3a243514051b4a0b940))).map Grid.toRows)
private def box22706_13_gram88_run0 : Option (Grid 12) := box22706_13_gram88_run0Rows.map Grid.ofRows
private theorem box22706_13_gram88_run0_eq : (box22706_13_gram86_right.bind (run row22706Orientation.signs 32 0x312032b8b296b28382b1b940b340b296b083b3a2b1a2b072b132b781b9a0b4a092a0a940b29670a4b06490a3b283b083a253b3a2b1a28271a351a051b9a0b4a092a0a940b29671a4b064a754a154a054b0839043b3a243514051b4a0b940)) = box22706_13_gram88_run0 := by decide +kernel

private def box22706_13_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram88_run0.bind (run row22706Orientation.signs 15 0x312032b8b296b28382b1b940b340b296b083b3a2b1a2b072b132b781b9a0))).map Grid.toRows)
private def box22706_13_gram88_run32 : Option (Grid 12) := box22706_13_gram88_run32Rows.map Grid.ofRows
private theorem box22706_13_gram88_run32_eq : (box22706_13_gram88_run0.bind (run row22706Orientation.signs 15 0x312032b8b296b28382b1b940b340b296b083b3a2b1a2b072b132b781b9a0)) = box22706_13_gram88_run32 := by decide +kernel

private theorem box22706_13_gram88_run : box22706_13_gram86_right.bind (run row22706Orientation.signs 47 0x312032b8b296b28382b1b940b340b296b083b3a2b1a2b072b132b781b9a0b4a092a0a940b29670a4b06490a3b283b083a253b3a2b1a28271a351a051b9a0b4a092a0a940b29671a4b064a754a154a054b0839043b3a243514051b4a0b940) = box22706_13_gram88_run32 :=
  run_from_eq row22706Orientation.signs 32 15 0x312032b8b296b28382b1b940b340b296b083b3a2b1a2b072b132b781b9a0b4a092a0a940b29670a4b06490a3b283b083a253b3a2b1a28271a351a051b9a0b4a092a0a940b29671a4b064a754a154a054b0839043b3a243514051b4a0b940 box22706_13_gram88_run0_eq (box22706_13_gram88_run32_eq)

def box22706_13_gram88 : Tree 12 := .close 47 0x312032b8b296b28382b1b940b340b296b083b3a2b1a2b072b132b781b9a0b4a092a0a940b29670a4b06490a3b283b083a253b3a2b1a28271a351a051b9a0b4a092a0a940b29671a4b064a754a154a054b0839043b3a243514051b4a0b940
private theorem box22706_13_gram88_checked : box22706_13_gram88.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram86_right = true :=
  Tree.checkToFrom_close_eq box22706_13_gram88_run (by decide +kernel)

def box22706_13_gram86 : Tree 12 := .split 46 0xb296b064b083b3a2b4a0b940b296b083b3a2b4a0b940b296b064b4a0b940b064b4a0b064b083b3a2b296b9a0b4a0b064b4a0b083b3a2b2a68053753292a06490a940a6403210a2536052a3517351a051405185313250215065405310 4 5 (117744795873805) box22706_13_gram87 box22706_13_gram88
private theorem box22706_13_gram86_checked : box22706_13_gram86.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram85_left = true :=
  Tree.checkToFrom_split_eq box22706_13_gram86_run box22706_13_gram86_left_eq box22706_13_gram86_right_eq box22706_13_gram87_checked box22706_13_gram88_checked

private def box22706_13_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram85_right.bind (run row22706Orientation.signs 17 0x75323210b2a62153a6403210215364903210a2539043a3514351a051405121505310))).map Grid.toRows)
private def box22706_13_gram89_run0 : Option (Grid 12) := box22706_13_gram89_run0Rows.map Grid.ofRows
private theorem box22706_13_gram89_run0_eq : (box22706_13_gram85_right.bind (run row22706Orientation.signs 17 0x75323210b2a62153a6403210215364903210a2539043a3514351a051405121505310)) = box22706_13_gram89_run0 := by decide +kernel

private theorem box22706_13_gram89_run : box22706_13_gram85_right.bind (run row22706Orientation.signs 17 0x75323210b2a62153a6403210215364903210a2539043a3514351a051405121505310) = box22706_13_gram89_run0 :=
  box22706_13_gram89_run0_eq

private def box22706_13_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram89_run0 0 0 4 5 (117744795873805) false).map Grid.toRows)
private def box22706_13_gram89_left : Option (Grid 12) := box22706_13_gram89_leftRows.map Grid.ofRows
private theorem box22706_13_gram89_left_eq : splitChild? row22706Orientation.signs box22706_13_gram89_run0 0 0 4 5 (117744795873805) false = box22706_13_gram89_left := by decide +kernel

private def box22706_13_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram89_run0 0 0 4 5 (117744795873805) true).map Grid.toRows)
private def box22706_13_gram89_right : Option (Grid 12) := box22706_13_gram89_rightRows.map Grid.ofRows
private theorem box22706_13_gram89_right_eq : splitChild? row22706Orientation.signs box22706_13_gram89_run0 0 0 4 5 (117744795873805) true = box22706_13_gram89_right := by decide +kernel

private def box22706_13_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram89_left.bind (run row22706Orientation.signs 32 0x432032b842b7b29682b1b781b721b4a0b940b296b1a5b083b573b3a2b172b072b781b4a0b940b296b083b3a2b1a2b072b781b9a0b4a0b296b283b083b3a2b1a2b0a2b9a0b296b083b3a2b0a2b9a0b296b064b083b3a2b9a0b4a0b296b083b3a2b0a2b9a092a0a940b2a670a490a3b083a2538053b3a285718271a351a0517321a64071a4a754a154a05443514051))).map Grid.toRows)
private def box22706_13_gram90_run0 : Option (Grid 12) := box22706_13_gram90_run0Rows.map Grid.ofRows
private theorem box22706_13_gram90_run0_eq : (box22706_13_gram89_left.bind (run row22706Orientation.signs 32 0x432032b842b7b29682b1b781b721b4a0b940b296b1a5b083b573b3a2b172b072b781b4a0b940b296b083b3a2b1a2b072b781b9a0b4a0b296b283b083b3a2b1a2b0a2b9a0b296b083b3a2b0a2b9a0b296b064b083b3a2b9a0b4a0b296b083b3a2b0a2b9a092a0a940b2a670a490a3b083a2538053b3a285718271a351a0517321a64071a4a754a154a05443514051)) = box22706_13_gram90_run0 := by decide +kernel

private def box22706_13_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram90_run0.bind (run row22706Orientation.signs 32 0x432032b842b7b29682b1b781b721b4a0b940b296b1a5b083b573b3a2b172b072b781b4a0b940b296b083b3a2b1a2b072b781b9a0b4a0b296b283b083b3a2b1a2b0a2b9a0b296b083b3a2b0a2b9a0))).map Grid.toRows)
private def box22706_13_gram90_run32 : Option (Grid 12) := box22706_13_gram90_run32Rows.map Grid.ofRows
private theorem box22706_13_gram90_run32_eq : (box22706_13_gram90_run0.bind (run row22706Orientation.signs 32 0x432032b842b7b29682b1b781b721b4a0b940b296b1a5b083b573b3a2b172b072b781b4a0b940b296b083b3a2b1a2b072b781b9a0b4a0b296b283b083b3a2b1a2b0a2b9a0b296b083b3a2b0a2b9a0)) = box22706_13_gram90_run32 := by decide +kernel

private def box22706_13_gram90_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram90_run32.bind (run row22706Orientation.signs 7 0x432032b842b7b29682b1b781b721))).map Grid.toRows)
private def box22706_13_gram90_run64 : Option (Grid 12) := box22706_13_gram90_run64Rows.map Grid.ofRows
private theorem box22706_13_gram90_run64_eq : (box22706_13_gram90_run32.bind (run row22706Orientation.signs 7 0x432032b842b7b29682b1b781b721)) = box22706_13_gram90_run64 := by decide +kernel

private theorem box22706_13_gram90_run : box22706_13_gram89_left.bind (run row22706Orientation.signs 71 0x432032b842b7b29682b1b781b721b4a0b940b296b1a5b083b573b3a2b172b072b781b4a0b940b296b083b3a2b1a2b072b781b9a0b4a0b296b283b083b3a2b1a2b0a2b9a0b296b083b3a2b0a2b9a0b296b064b083b3a2b9a0b4a0b296b083b3a2b0a2b9a092a0a940b2a670a490a3b083a2538053b3a285718271a351a0517321a64071a4a754a154a05443514051) = box22706_13_gram90_run64 :=
  run_from_eq row22706Orientation.signs 32 39 0x432032b842b7b29682b1b781b721b4a0b940b296b1a5b083b573b3a2b172b072b781b4a0b940b296b083b3a2b1a2b072b781b9a0b4a0b296b283b083b3a2b1a2b0a2b9a0b296b083b3a2b0a2b9a0b296b064b083b3a2b9a0b4a0b296b083b3a2b0a2b9a092a0a940b2a670a490a3b083a2538053b3a285718271a351a0517321a64071a4a754a154a05443514051 box22706_13_gram90_run0_eq (run_from_eq row22706Orientation.signs 32 7 0x432032b842b7b29682b1b781b721b4a0b940b296b1a5b083b573b3a2b172b072b781b4a0b940b296b083b3a2b1a2b072b781b9a0b4a0b296b283b083b3a2b1a2b0a2b9a0b296b083b3a2b0a2b9a0 box22706_13_gram90_run32_eq (box22706_13_gram90_run64_eq))

def box22706_13_gram90 : Tree 12 := .close 71 0x432032b842b7b29682b1b781b721b4a0b940b296b1a5b083b573b3a2b172b072b781b4a0b940b296b083b3a2b1a2b072b781b9a0b4a0b296b283b083b3a2b1a2b0a2b9a0b296b083b3a2b0a2b9a0b296b064b083b3a2b9a0b4a0b296b083b3a2b0a2b9a092a0a940b2a670a490a3b083a2538053b3a285718271a351a0517321a64071a4a754a154a05443514051
private theorem box22706_13_gram90_checked : box22706_13_gram90.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram89_left = true :=
  Tree.checkToFrom_close_eq box22706_13_gram90_run (by decide +kernel)

private def box22706_13_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram89_right.bind (run row22706Orientation.signs 32 0x321032b821b7b29671a4a754b17373b2753282b1b781b721b940324042b7b296b08373b2b3a2b172b072b132b781b271b721b4a0b940b296b083b3a2b1a2b072b132b781b4a0b940b296b283b083b3a2b1a2b072b781b9a0b4a0b296b083b3a2b1a2b0a2b9a0b296b083b3a2b0a2b9a0b296b064b083b3a2b9a0b4a0b296b064b083b3a2b9a0b4a092a0a94070a4b083a2538053b3a2853285718271a351a0517321649071a4a754a1544253904343514051))).map Grid.toRows)
private def box22706_13_gram91_run0 : Option (Grid 12) := box22706_13_gram91_run0Rows.map Grid.ofRows
private theorem box22706_13_gram91_run0_eq : (box22706_13_gram89_right.bind (run row22706Orientation.signs 32 0x321032b821b7b29671a4a754b17373b2753282b1b781b721b940324042b7b296b08373b2b3a2b172b072b132b781b271b721b4a0b940b296b083b3a2b1a2b072b132b781b4a0b940b296b283b083b3a2b1a2b072b781b9a0b4a0b296b083b3a2b1a2b0a2b9a0b296b083b3a2b0a2b9a0b296b064b083b3a2b9a0b4a0b296b064b083b3a2b9a0b4a092a0a94070a4b083a2538053b3a2853285718271a351a0517321649071a4a754a1544253904343514051)) = box22706_13_gram91_run0 := by decide +kernel

private def box22706_13_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram91_run0.bind (run row22706Orientation.signs 32 0x321032b821b7b29671a4a754b17373b2753282b1b781b721b940324042b7b296b08373b2b3a2b172b072b132b781b271b721b4a0b940b296b083b3a2b1a2b072b132b781b4a0b940b296b283b083b3a2b1a2b072b781b9a0b4a0b296b083b3a2b1a2b0a2b9a0b296b083b3a2b0a2b9a0b296))).map Grid.toRows)
private def box22706_13_gram91_run32 : Option (Grid 12) := box22706_13_gram91_run32Rows.map Grid.ofRows
private theorem box22706_13_gram91_run32_eq : (box22706_13_gram91_run0.bind (run row22706Orientation.signs 32 0x321032b821b7b29671a4a754b17373b2753282b1b781b721b940324042b7b296b08373b2b3a2b172b072b132b781b271b721b4a0b940b296b083b3a2b1a2b072b132b781b4a0b940b296b283b083b3a2b1a2b072b781b9a0b4a0b296b083b3a2b1a2b0a2b9a0b296b083b3a2b0a2b9a0b296)) = box22706_13_gram91_run32 := by decide +kernel

private def box22706_13_gram91_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram91_run32.bind (run row22706Orientation.signs 25 0x321032b821b7b29671a4a754b17373b2753282b1b781b721b940324042b7b296b08373b2b3a2b172b072b132b781b271b721))).map Grid.toRows)
private def box22706_13_gram91_run64 : Option (Grid 12) := box22706_13_gram91_run64Rows.map Grid.ofRows
private theorem box22706_13_gram91_run64_eq : (box22706_13_gram91_run32.bind (run row22706Orientation.signs 25 0x321032b821b7b29671a4a754b17373b2753282b1b781b721b940324042b7b296b08373b2b3a2b172b072b132b781b271b721)) = box22706_13_gram91_run64 := by decide +kernel

private theorem box22706_13_gram91_run : box22706_13_gram89_right.bind (run row22706Orientation.signs 89 0x321032b821b7b29671a4a754b17373b2753282b1b781b721b940324042b7b296b08373b2b3a2b172b072b132b781b271b721b4a0b940b296b083b3a2b1a2b072b132b781b4a0b940b296b283b083b3a2b1a2b072b781b9a0b4a0b296b083b3a2b1a2b0a2b9a0b296b083b3a2b0a2b9a0b296b064b083b3a2b9a0b4a0b296b064b083b3a2b9a0b4a092a0a94070a4b083a2538053b3a2853285718271a351a0517321649071a4a754a1544253904343514051) = box22706_13_gram91_run64 :=
  run_from_eq row22706Orientation.signs 32 57 0x321032b821b7b29671a4a754b17373b2753282b1b781b721b940324042b7b296b08373b2b3a2b172b072b132b781b271b721b4a0b940b296b083b3a2b1a2b072b132b781b4a0b940b296b283b083b3a2b1a2b072b781b9a0b4a0b296b083b3a2b1a2b0a2b9a0b296b083b3a2b0a2b9a0b296b064b083b3a2b9a0b4a0b296b064b083b3a2b9a0b4a092a0a94070a4b083a2538053b3a2853285718271a351a0517321649071a4a754a1544253904343514051 box22706_13_gram91_run0_eq (run_from_eq row22706Orientation.signs 32 25 0x321032b821b7b29671a4a754b17373b2753282b1b781b721b940324042b7b296b08373b2b3a2b172b072b132b781b271b721b4a0b940b296b083b3a2b1a2b072b132b781b4a0b940b296b283b083b3a2b1a2b072b781b9a0b4a0b296b083b3a2b1a2b0a2b9a0b296b083b3a2b0a2b9a0b296 box22706_13_gram91_run32_eq (box22706_13_gram91_run64_eq))

def box22706_13_gram91 : Tree 12 := .close 89 0x321032b821b7b29671a4a754b17373b2753282b1b781b721b940324042b7b296b08373b2b3a2b172b072b132b781b271b721b4a0b940b296b083b3a2b1a2b072b132b781b4a0b940b296b283b083b3a2b1a2b072b781b9a0b4a0b296b083b3a2b1a2b0a2b9a0b296b083b3a2b0a2b9a0b296b064b083b3a2b9a0b4a0b296b064b083b3a2b9a0b4a092a0a94070a4b083a2538053b3a2853285718271a351a0517321649071a4a754a1544253904343514051
private theorem box22706_13_gram91_checked : box22706_13_gram91.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram89_right = true :=
  Tree.checkToFrom_close_eq box22706_13_gram91_run (by decide +kernel)

def box22706_13_gram89 : Tree 12 := .split 17 0x75323210b2a62153a6403210215364903210a2539043a3514351a051405121505310 4 5 (117744795873805) box22706_13_gram90 box22706_13_gram91
private theorem box22706_13_gram89_checked : box22706_13_gram89.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram85_right = true :=
  Tree.checkToFrom_split_eq box22706_13_gram89_run box22706_13_gram89_left_eq box22706_13_gram89_right_eq box22706_13_gram90_checked box22706_13_gram91_checked

def box22706_13_gram85 : Tree 12 := .split 10 0xb460b083807370a4a754a154a054a74343514051 0 5 (200919752232830) box22706_13_gram86 box22706_13_gram89
theorem box22706_13_gram85_checked : box22706_13_gram85.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram84_left = true :=
  Tree.checkToFrom_split_eq box22706_13_gram85_run box22706_13_gram85_left_eq box22706_13_gram85_right_eq box22706_13_gram86_checked box22706_13_gram89_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
