module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box15.Bounds

/-! # Gram checks for row 23830 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23830_15_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram81_left.bind (run row23830Orientation.signs 2 0x80515310))).map Grid.toRows)
private def box23830_15_gram82_run0 : Option (Grid 12) := box23830_15_gram82_run0Rows.map Grid.ofRows
private theorem box23830_15_gram82_run0_eq : (box23830_15_gram81_left.bind (run row23830Orientation.signs 2 0x80515310)) = box23830_15_gram82_run0 := by decide +kernel

private theorem box23830_15_gram82_run : box23830_15_gram81_left.bind (run row23830Orientation.signs 2 0x80515310) = box23830_15_gram82_run0 :=
  box23830_15_gram82_run0_eq

private def box23830_15_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram82_run0 0 0 1 11 (103456097360774) false).map Grid.toRows)
private def box23830_15_gram82_left : Option (Grid 12) := box23830_15_gram82_leftRows.map Grid.ofRows
private theorem box23830_15_gram82_left_eq : splitChild? row23830Orientation.signs box23830_15_gram82_run0 0 0 1 11 (103456097360774) false = box23830_15_gram82_left := by decide +kernel

private def box23830_15_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram82_run0 0 0 1 11 (103456097360774) true).map Grid.toRows)
private def box23830_15_gram82_right : Option (Grid 12) := box23830_15_gram82_rightRows.map Grid.ofRows
private theorem box23830_15_gram82_right_eq : splitChild? row23830Orientation.signs box23830_15_gram82_run0 0 0 1 11 (103456097360774) true = box23830_15_gram82_right := by decide +kernel

private def box23830_15_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram82_left.bind (run row23830Orientation.signs 3 0x98b354b1b351))).map Grid.toRows)
private def box23830_15_gram83_run0 : Option (Grid 12) := box23830_15_gram83_run0Rows.map Grid.ofRows
private theorem box23830_15_gram83_run0_eq : (box23830_15_gram82_left.bind (run row23830Orientation.signs 3 0x98b354b1b351)) = box23830_15_gram83_run0 := by decide +kernel

private theorem box23830_15_gram83_run : box23830_15_gram82_left.bind (run row23830Orientation.signs 3 0x98b354b1b351) = box23830_15_gram83_run0 :=
  box23830_15_gram83_run0_eq

private def box23830_15_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram83_run0 0 0 0 5 (193583128298724) false).map Grid.toRows)
private def box23830_15_gram83_left : Option (Grid 12) := box23830_15_gram83_leftRows.map Grid.ofRows
private theorem box23830_15_gram83_left_eq : splitChild? row23830Orientation.signs box23830_15_gram83_run0 0 0 0 5 (193583128298724) false = box23830_15_gram83_left := by decide +kernel

private def box23830_15_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram83_run0 0 0 0 5 (193583128298724) true).map Grid.toRows)
private def box23830_15_gram83_right : Option (Grid 12) := box23830_15_gram83_rightRows.map Grid.ofRows
private theorem box23830_15_gram83_right_eq : splitChild? row23830Orientation.signs box23830_15_gram83_run0 0 0 0 5 (193583128298724) true = box23830_15_gram83_right := by decide +kernel

private def box23830_15_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram83_left.bind (run row23830Orientation.signs 22 0xa372a243a3727385a243a3727052753273857532703232107385a39490834253805343514051325021505310))).map Grid.toRows)
private def box23830_15_gram84_run0 : Option (Grid 12) := box23830_15_gram84_run0Rows.map Grid.ofRows
private theorem box23830_15_gram84_run0_eq : (box23830_15_gram83_left.bind (run row23830Orientation.signs 22 0xa372a243a3727385a243a3727052753273857532703232107385a39490834253805343514051325021505310)) = box23830_15_gram84_run0 := by decide +kernel

private theorem box23830_15_gram84_run : box23830_15_gram83_left.bind (run row23830Orientation.signs 22 0xa372a243a3727385a243a3727052753273857532703232107385a39490834253805343514051325021505310) = box23830_15_gram84_run0 :=
  box23830_15_gram84_run0_eq

private def box23830_15_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram84_run0 0 0 1 11 (98200402688833) false).map Grid.toRows)
private def box23830_15_gram84_left : Option (Grid 12) := box23830_15_gram84_leftRows.map Grid.ofRows
private theorem box23830_15_gram84_left_eq : splitChild? row23830Orientation.signs box23830_15_gram84_run0 0 0 1 11 (98200402688833) false = box23830_15_gram84_left := by decide +kernel

private def box23830_15_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram84_run0 0 0 1 11 (98200402688833) true).map Grid.toRows)
private def box23830_15_gram84_right : Option (Grid 12) := box23830_15_gram84_rightRows.map Grid.ofRows
private theorem box23830_15_gram84_right_eq : splitChild? row23830Orientation.signs box23830_15_gram84_run0 0 0 1 11 (98200402688833) true = box23830_15_gram84_right := by decide +kernel

private def box23830_15_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram84_left.bind (run row23830Orientation.signs 32 0xa096907697a476a460a4a094a9439043a372a0727642a2b194b064b0b690ba60a960ba40742097b873b864a774a6a296a1b4a0b4b7a476a4a394a0726072b76270527642753264b0b690ba60a960924064a774a6a296738576a4a194a0944253a2439043a372a0726072705276427532a09194b064b091b0b6906490a960924074a6a296738576a4a394a964a164a2439043a372a072705276427532743294b064b061b0b6906490924032407420a2964253a24392439043a3724351405194b04253a24354b142b1b351b251b051))).map Grid.toRows)
private def box23830_15_gram85_run0 : Option (Grid 12) := box23830_15_gram85_run0Rows.map Grid.ofRows
private theorem box23830_15_gram85_run0_eq : (box23830_15_gram84_left.bind (run row23830Orientation.signs 32 0xa096907697a476a460a4a094a9439043a372a0727642a2b194b064b0b690ba60a960ba40742097b873b864a774a6a296a1b4a0b4b7a476a4a394a0726072b76270527642753264b0b690ba60a960924064a774a6a296738576a4a194a0944253a2439043a372a0726072705276427532a09194b064b091b0b6906490a960924074a6a296738576a4a394a964a164a2439043a372a072705276427532743294b064b061b0b6906490924032407420a2964253a24392439043a3724351405194b04253a24354b142b1b351b251b051)) = box23830_15_gram85_run0 := by decide +kernel

private def box23830_15_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram85_run0.bind (run row23830Orientation.signs 32 0xa096907697a476a460a4a094a9439043a372a0727642a2b194b064b0b690ba60a960ba40742097b873b864a774a6a296a1b4a0b4b7a476a4a394a0726072b76270527642753264b0b690ba60a960924064a774a6a296738576a4a194a0944253a2439043a372a0726072705276427532a09194b064b091b0b6906490a960924074a6a296738576a4a394a964a164))).map Grid.toRows)
private def box23830_15_gram85_run32 : Option (Grid 12) := box23830_15_gram85_run32Rows.map Grid.ofRows
private theorem box23830_15_gram85_run32_eq : (box23830_15_gram85_run0.bind (run row23830Orientation.signs 32 0xa096907697a476a460a4a094a9439043a372a0727642a2b194b064b0b690ba60a960ba40742097b873b864a774a6a296a1b4a0b4b7a476a4a394a0726072b76270527642753264b0b690ba60a960924064a774a6a296738576a4a194a0944253a2439043a372a0726072705276427532a09194b064b091b0b6906490a960924074a6a296738576a4a394a964a164)) = box23830_15_gram85_run32 := by decide +kernel

private def box23830_15_gram85_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram85_run32.bind (run row23830Orientation.signs 32 0xa096907697a476a460a4a094a9439043a372a0727642a2b194b064b0b690ba60a960ba40742097b873b864a774a6a296a1b4a0b4b7a476a4a394a0726072b76270527642753264b0b690ba60a960))).map Grid.toRows)
private def box23830_15_gram85_run64 : Option (Grid 12) := box23830_15_gram85_run64Rows.map Grid.ofRows
private theorem box23830_15_gram85_run64_eq : (box23830_15_gram85_run32.bind (run row23830Orientation.signs 32 0xa096907697a476a460a4a094a9439043a372a0727642a2b194b064b0b690ba60a960ba40742097b873b864a774a6a296a1b4a0b4b7a476a4a394a0726072b76270527642753264b0b690ba60a960)) = box23830_15_gram85_run64 := by decide +kernel

private def box23830_15_gram85_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram85_run64.bind (run row23830Orientation.signs 7 0xa096907697a476a460a4a094a943))).map Grid.toRows)
private def box23830_15_gram85_run96 : Option (Grid 12) := box23830_15_gram85_run96Rows.map Grid.ofRows
private theorem box23830_15_gram85_run96_eq : (box23830_15_gram85_run64.bind (run row23830Orientation.signs 7 0xa096907697a476a460a4a094a943)) = box23830_15_gram85_run96 := by decide +kernel

private theorem box23830_15_gram85_run : box23830_15_gram84_left.bind (run row23830Orientation.signs 103 0xa096907697a476a460a4a094a9439043a372a0727642a2b194b064b0b690ba60a960ba40742097b873b864a774a6a296a1b4a0b4b7a476a4a394a0726072b76270527642753264b0b690ba60a960924064a774a6a296738576a4a194a0944253a2439043a372a0726072705276427532a09194b064b091b0b6906490a960924074a6a296738576a4a394a964a164a2439043a372a072705276427532743294b064b061b0b6906490924032407420a2964253a24392439043a3724351405194b04253a24354b142b1b351b251b051) = box23830_15_gram85_run96 :=
  run_from_eq row23830Orientation.signs 32 71 0xa096907697a476a460a4a094a9439043a372a0727642a2b194b064b0b690ba60a960ba40742097b873b864a774a6a296a1b4a0b4b7a476a4a394a0726072b76270527642753264b0b690ba60a960924064a774a6a296738576a4a194a0944253a2439043a372a0726072705276427532a09194b064b091b0b6906490a960924074a6a296738576a4a394a964a164a2439043a372a072705276427532743294b064b061b0b6906490924032407420a2964253a24392439043a3724351405194b04253a24354b142b1b351b251b051 box23830_15_gram85_run0_eq (run_from_eq row23830Orientation.signs 32 39 0xa096907697a476a460a4a094a9439043a372a0727642a2b194b064b0b690ba60a960ba40742097b873b864a774a6a296a1b4a0b4b7a476a4a394a0726072b76270527642753264b0b690ba60a960924064a774a6a296738576a4a194a0944253a2439043a372a0726072705276427532a09194b064b091b0b6906490a960924074a6a296738576a4a394a964a164 box23830_15_gram85_run32_eq (run_from_eq row23830Orientation.signs 32 7 0xa096907697a476a460a4a094a9439043a372a0727642a2b194b064b0b690ba60a960ba40742097b873b864a774a6a296a1b4a0b4b7a476a4a394a0726072b76270527642753264b0b690ba60a960 box23830_15_gram85_run64_eq (box23830_15_gram85_run96_eq)))

def box23830_15_gram85 : Tree 12 := .close 103 0xa096907697a476a460a4a094a9439043a372a0727642a2b194b064b0b690ba60a960ba40742097b873b864a774a6a296a1b4a0b4b7a476a4a394a0726072b76270527642753264b0b690ba60a960924064a774a6a296738576a4a194a0944253a2439043a372a0726072705276427532a09194b064b091b0b6906490a960924074a6a296738576a4a394a964a164a2439043a372a072705276427532743294b064b061b0b6906490924032407420a2964253a24392439043a3724351405194b04253a24354b142b1b351b251b051
private theorem box23830_15_gram85_checked : box23830_15_gram85.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram84_left = true :=
  Tree.checkToFrom_close_eq box23830_15_gram85_run (by decide +kernel)

private def box23830_15_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram84_right.bind (run row23830Orientation.signs 32 0x60a4a07264b0a240a296a0b4b690ba60a940a0949043a07294b0b690a9609240a296a964a2439043a372a07294b064b0b6909240a3944253a2439043a3724351405194b04253a24354b142b1b251b051))).map Grid.toRows)
private def box23830_15_gram86_run0 : Option (Grid 12) := box23830_15_gram86_run0Rows.map Grid.ofRows
private theorem box23830_15_gram86_run0_eq : (box23830_15_gram84_right.bind (run row23830Orientation.signs 32 0x60a4a07264b0a240a296a0b4b690ba60a940a0949043a07294b0b690a9609240a296a964a2439043a372a07294b064b0b6909240a3944253a2439043a3724351405194b04253a24354b142b1b251b051)) = box23830_15_gram86_run0 := by decide +kernel

private def box23830_15_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram86_run0.bind (run row23830Orientation.signs 8 0x60a4a07264b0a240a296a0b4b690ba60))).map Grid.toRows)
private def box23830_15_gram86_run32 : Option (Grid 12) := box23830_15_gram86_run32Rows.map Grid.ofRows
private theorem box23830_15_gram86_run32_eq : (box23830_15_gram86_run0.bind (run row23830Orientation.signs 8 0x60a4a07264b0a240a296a0b4b690ba60)) = box23830_15_gram86_run32 := by decide +kernel

private theorem box23830_15_gram86_run : box23830_15_gram84_right.bind (run row23830Orientation.signs 40 0x60a4a07264b0a240a296a0b4b690ba60a940a0949043a07294b0b690a9609240a296a964a2439043a372a07294b064b0b6909240a3944253a2439043a3724351405194b04253a24354b142b1b251b051) = box23830_15_gram86_run32 :=
  run_from_eq row23830Orientation.signs 32 8 0x60a4a07264b0a240a296a0b4b690ba60a940a0949043a07294b0b690a9609240a296a964a2439043a372a07294b064b0b6909240a3944253a2439043a3724351405194b04253a24354b142b1b251b051 box23830_15_gram86_run0_eq (box23830_15_gram86_run32_eq)

def box23830_15_gram86 : Tree 12 := .close 40 0x60a4a07264b0a240a296a0b4b690ba60a940a0949043a07294b0b690a9609240a296a964a2439043a372a07294b064b0b6909240a3944253a2439043a3724351405194b04253a24354b142b1b251b051
private theorem box23830_15_gram86_checked : box23830_15_gram86.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram84_right = true :=
  Tree.checkToFrom_close_eq box23830_15_gram86_run (by decide +kernel)

def box23830_15_gram84 : Tree 12 := .split 22 0xa372a243a3727385a243a3727052753273857532703232107385a39490834253805343514051325021505310 1 11 (98200402688833) box23830_15_gram85 box23830_15_gram86
private theorem box23830_15_gram84_checked : box23830_15_gram84.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram83_left = true :=
  Tree.checkToFrom_split_eq box23830_15_gram84_run box23830_15_gram84_left_eq box23830_15_gram84_right_eq box23830_15_gram85_checked box23830_15_gram86_checked

private def box23830_15_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram83_right.bind (run row23830Orientation.signs 18 0xa372a243a3727052753273857532703232107385a3949083425380534351405121505310))).map Grid.toRows)
private def box23830_15_gram87_run0 : Option (Grid 12) := box23830_15_gram87_run0Rows.map Grid.ofRows
private theorem box23830_15_gram87_run0_eq : (box23830_15_gram83_right.bind (run row23830Orientation.signs 18 0xa372a243a3727052753273857532703232107385a3949083425380534351405121505310)) = box23830_15_gram87_run0 := by decide +kernel

private theorem box23830_15_gram87_run : box23830_15_gram83_right.bind (run row23830Orientation.signs 18 0xa372a243a3727052753273857532703232107385a3949083425380534351405121505310) = box23830_15_gram87_run0 :=
  box23830_15_gram87_run0_eq

private def box23830_15_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram87_run0 0 0 1 11 (98200402688833) false).map Grid.toRows)
private def box23830_15_gram87_left : Option (Grid 12) := box23830_15_gram87_leftRows.map Grid.ofRows
private theorem box23830_15_gram87_left_eq : splitChild? row23830Orientation.signs box23830_15_gram87_run0 0 0 1 11 (98200402688833) false = box23830_15_gram87_left := by decide +kernel

private def box23830_15_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram87_run0 0 0 1 11 (98200402688833) true).map Grid.toRows)
private def box23830_15_gram87_right : Option (Grid 12) := box23830_15_gram87_rightRows.map Grid.ofRows
private theorem box23830_15_gram87_right_eq : splitChild? row23830Orientation.signs box23830_15_gram87_run0 0 0 1 11 (98200402688833) true = box23830_15_gram87_right := by decide +kernel

private def box23830_15_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram87_left.bind (run row23830Orientation.signs 32 0xa753a543a372753273b873a5a5b4b7a4a394a543a243a372a2b194b0ba60a960ba40742073b874a6a296a1b4a0b4b7a476a4a394a072b690ba60a960ba40924074a6a29676a4a094a9644253a2439043a372a072764294b064b0b6906490924032407420a2964253a2439043a37294b092403240a2967385ba94a3944253a2439243904374324351405194b0425354b1b351b251b051))).map Grid.toRows)
private def box23830_15_gram88_run0 : Option (Grid 12) := box23830_15_gram88_run0Rows.map Grid.ofRows
private theorem box23830_15_gram88_run0_eq : (box23830_15_gram87_left.bind (run row23830Orientation.signs 32 0xa753a543a372753273b873a5a5b4b7a4a394a543a243a372a2b194b0ba60a960ba40742073b874a6a296a1b4a0b4b7a476a4a394a072b690ba60a960ba40924074a6a29676a4a094a9644253a2439043a372a072764294b064b0b6906490924032407420a2964253a2439043a37294b092403240a2967385ba94a3944253a2439243904374324351405194b0425354b1b351b251b051)) = box23830_15_gram88_run0 := by decide +kernel

private def box23830_15_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram88_run0.bind (run row23830Orientation.signs 32 0xa753a543a372753273b873a5a5b4b7a4a394a543a243a372a2b194b0ba60a960ba40742073b874a6a296a1b4a0b4b7a476a4a394a072b690ba60a960ba40924074a6a29676a4a094a9644253a2439043a372a0727642))).map Grid.toRows)
private def box23830_15_gram88_run32 : Option (Grid 12) := box23830_15_gram88_run32Rows.map Grid.ofRows
private theorem box23830_15_gram88_run32_eq : (box23830_15_gram88_run0.bind (run row23830Orientation.signs 32 0xa753a543a372753273b873a5a5b4b7a4a394a543a243a372a2b194b0ba60a960ba40742073b874a6a296a1b4a0b4b7a476a4a394a072b690ba60a960ba40924074a6a29676a4a094a9644253a2439043a372a0727642)) = box23830_15_gram88_run32 := by decide +kernel

private def box23830_15_gram88_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram88_run32.bind (run row23830Orientation.signs 11 0xa753a543a372753273b873a5a5b4b7a4a394a543a243))).map Grid.toRows)
private def box23830_15_gram88_run64 : Option (Grid 12) := box23830_15_gram88_run64Rows.map Grid.ofRows
private theorem box23830_15_gram88_run64_eq : (box23830_15_gram88_run32.bind (run row23830Orientation.signs 11 0xa753a543a372753273b873a5a5b4b7a4a394a543a243)) = box23830_15_gram88_run64 := by decide +kernel

private theorem box23830_15_gram88_run : box23830_15_gram87_left.bind (run row23830Orientation.signs 75 0xa753a543a372753273b873a5a5b4b7a4a394a543a243a372a2b194b0ba60a960ba40742073b874a6a296a1b4a0b4b7a476a4a394a072b690ba60a960ba40924074a6a29676a4a094a9644253a2439043a372a072764294b064b0b6906490924032407420a2964253a2439043a37294b092403240a2967385ba94a3944253a2439243904374324351405194b0425354b1b351b251b051) = box23830_15_gram88_run64 :=
  run_from_eq row23830Orientation.signs 32 43 0xa753a543a372753273b873a5a5b4b7a4a394a543a243a372a2b194b0ba60a960ba40742073b874a6a296a1b4a0b4b7a476a4a394a072b690ba60a960ba40924074a6a29676a4a094a9644253a2439043a372a072764294b064b0b6906490924032407420a2964253a2439043a37294b092403240a2967385ba94a3944253a2439243904374324351405194b0425354b1b351b251b051 box23830_15_gram88_run0_eq (run_from_eq row23830Orientation.signs 32 11 0xa753a543a372753273b873a5a5b4b7a4a394a543a243a372a2b194b0ba60a960ba40742073b874a6a296a1b4a0b4b7a476a4a394a072b690ba60a960ba40924074a6a29676a4a094a9644253a2439043a372a0727642 box23830_15_gram88_run32_eq (box23830_15_gram88_run64_eq))

def box23830_15_gram88 : Tree 12 := .close 75 0xa753a543a372753273b873a5a5b4b7a4a394a543a243a372a2b194b0ba60a960ba40742073b874a6a296a1b4a0b4b7a476a4a394a072b690ba60a960ba40924074a6a29676a4a094a9644253a2439043a372a072764294b064b0b6906490924032407420a2964253a2439043a37294b092403240a2967385ba94a3944253a2439243904374324351405194b0425354b1b351b251b051
private theorem box23830_15_gram88_checked : box23830_15_gram88.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram87_left = true :=
  Tree.checkToFrom_close_eq box23830_15_gram88_run (by decide +kernel)

private def box23830_15_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram87_right.bind (run row23830Orientation.signs 32 0xa573a543a3727532a231a3b873b873a5a875a8b4a5b4a1b4b7a4a394ba60a960ba40a0b4a072b690ba60a296a094a2439043a372a07294b0b690a9609240a296a964a2439043a372a072743285b194b0649092408430742042538153a2439043a3724351405194b080b34253a24354b142b1b351b251b051))).map Grid.toRows)
private def box23830_15_gram89_run0 : Option (Grid 12) := box23830_15_gram89_run0Rows.map Grid.ofRows
private theorem box23830_15_gram89_run0_eq : (box23830_15_gram87_right.bind (run row23830Orientation.signs 32 0xa573a543a3727532a231a3b873b873a5a875a8b4a5b4a1b4b7a4a394ba60a960ba40a0b4a072b690ba60a296a094a2439043a372a07294b0b690a9609240a296a964a2439043a372a072743285b194b0649092408430742042538153a2439043a3724351405194b080b34253a24354b142b1b351b251b051)) = box23830_15_gram89_run0 := by decide +kernel

private def box23830_15_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram89_run0.bind (run row23830Orientation.signs 28 0xa573a543a3727532a231a3b873b873a5a875a8b4a5b4a1b4b7a4a394ba60a960ba40a0b4a072b690ba60a296a094a2439043a372a07294b0))).map Grid.toRows)
private def box23830_15_gram89_run32 : Option (Grid 12) := box23830_15_gram89_run32Rows.map Grid.ofRows
private theorem box23830_15_gram89_run32_eq : (box23830_15_gram89_run0.bind (run row23830Orientation.signs 28 0xa573a543a3727532a231a3b873b873a5a875a8b4a5b4a1b4b7a4a394ba60a960ba40a0b4a072b690ba60a296a094a2439043a372a07294b0)) = box23830_15_gram89_run32 := by decide +kernel

private theorem box23830_15_gram89_run : box23830_15_gram87_right.bind (run row23830Orientation.signs 60 0xa573a543a3727532a231a3b873b873a5a875a8b4a5b4a1b4b7a4a394ba60a960ba40a0b4a072b690ba60a296a094a2439043a372a07294b0b690a9609240a296a964a2439043a372a072743285b194b0649092408430742042538153a2439043a3724351405194b080b34253a24354b142b1b351b251b051) = box23830_15_gram89_run32 :=
  run_from_eq row23830Orientation.signs 32 28 0xa573a543a3727532a231a3b873b873a5a875a8b4a5b4a1b4b7a4a394ba60a960ba40a0b4a072b690ba60a296a094a2439043a372a07294b0b690a9609240a296a964a2439043a372a072743285b194b0649092408430742042538153a2439043a3724351405194b080b34253a24354b142b1b351b251b051 box23830_15_gram89_run0_eq (box23830_15_gram89_run32_eq)

def box23830_15_gram89 : Tree 12 := .close 60 0xa573a543a3727532a231a3b873b873a5a875a8b4a5b4a1b4b7a4a394ba60a960ba40a0b4a072b690ba60a296a094a2439043a372a07294b0b690a9609240a296a964a2439043a372a072743285b194b0649092408430742042538153a2439043a3724351405194b080b34253a24354b142b1b351b251b051
private theorem box23830_15_gram89_checked : box23830_15_gram89.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram87_right = true :=
  Tree.checkToFrom_close_eq box23830_15_gram89_run (by decide +kernel)

def box23830_15_gram87 : Tree 12 := .split 18 0xa372a243a3727052753273857532703232107385a3949083425380534351405121505310 1 11 (98200402688833) box23830_15_gram88 box23830_15_gram89
private theorem box23830_15_gram87_checked : box23830_15_gram87.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram83_right = true :=
  Tree.checkToFrom_split_eq box23830_15_gram87_run box23830_15_gram87_left_eq box23830_15_gram87_right_eq box23830_15_gram88_checked box23830_15_gram89_checked

def box23830_15_gram83 : Tree 12 := .split 3 0x98b354b1b351 0 5 (193583128298724) box23830_15_gram84 box23830_15_gram87
private theorem box23830_15_gram83_checked : box23830_15_gram83.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram82_left = true :=
  Tree.checkToFrom_split_eq box23830_15_gram83_run box23830_15_gram83_left_eq box23830_15_gram83_right_eq box23830_15_gram84_checked box23830_15_gram87_checked

private def box23830_15_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram82_right.bind (run row23830Orientation.signs 2 0x98b154b1))).map Grid.toRows)
private def box23830_15_gram90_run0 : Option (Grid 12) := box23830_15_gram90_run0Rows.map Grid.ofRows
private theorem box23830_15_gram90_run0_eq : (box23830_15_gram82_right.bind (run row23830Orientation.signs 2 0x98b154b1)) = box23830_15_gram90_run0 := by decide +kernel

private theorem box23830_15_gram90_run : box23830_15_gram82_right.bind (run row23830Orientation.signs 2 0x98b154b1) = box23830_15_gram90_run0 :=
  box23830_15_gram90_run0_eq

private def box23830_15_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram90_run0 0 0 0 5 (193583128298724) false).map Grid.toRows)
private def box23830_15_gram90_left : Option (Grid 12) := box23830_15_gram90_leftRows.map Grid.ofRows
private theorem box23830_15_gram90_left_eq : splitChild? row23830Orientation.signs box23830_15_gram90_run0 0 0 0 5 (193583128298724) false = box23830_15_gram90_left := by decide +kernel

private def box23830_15_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram90_run0 0 0 0 5 (193583128298724) true).map Grid.toRows)
private def box23830_15_gram90_right : Option (Grid 12) := box23830_15_gram90_rightRows.map Grid.ofRows
private theorem box23830_15_gram90_right_eq : splitChild? row23830Orientation.signs box23830_15_gram90_run0 0 0 0 5 (193583128298724) true = box23830_15_gram90_right := by decide +kernel

private def box23830_15_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram90_left.bind (run row23830Orientation.signs 30 0xa372a072a243a3727385a243a372705275327385a243a3727532a9644253703294b064b0b690649032107385a394908380534351b051405121505310))).map Grid.toRows)
private def box23830_15_gram91_run0 : Option (Grid 12) := box23830_15_gram91_run0Rows.map Grid.ofRows
private theorem box23830_15_gram91_run0_eq : (box23830_15_gram90_left.bind (run row23830Orientation.signs 30 0xa372a072a243a3727385a243a372705275327385a243a3727532a9644253703294b064b0b690649032107385a394908380534351b051405121505310)) = box23830_15_gram91_run0 := by decide +kernel

private theorem box23830_15_gram91_run : box23830_15_gram90_left.bind (run row23830Orientation.signs 30 0xa372a072a243a3727385a243a372705275327385a243a3727532a9644253703294b064b0b690649032107385a394908380534351b051405121505310) = box23830_15_gram91_run0 :=
  box23830_15_gram91_run0_eq

private def box23830_15_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram91_run0 0 0 1 11 (108711792032715) false).map Grid.toRows)
private def box23830_15_gram91_left : Option (Grid 12) := box23830_15_gram91_leftRows.map Grid.ofRows
private theorem box23830_15_gram91_left_eq : splitChild? row23830Orientation.signs box23830_15_gram91_run0 0 0 1 11 (108711792032715) false = box23830_15_gram91_left := by decide +kernel

private def box23830_15_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram91_run0 0 0 1 11 (108711792032715) true).map Grid.toRows)
private def box23830_15_gram91_right : Option (Grid 12) := box23830_15_gram91_rightRows.map Grid.ofRows
private theorem box23830_15_gram91_right_eq : splitChild? row23830Orientation.signs box23830_15_gram91_run0 0 0 1 11 (108711792032715) true = box23830_15_gram91_right := by decide +kernel

private def box23830_15_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram91_left.bind (run row23830Orientation.signs 30 0xa342a321a3b0a296a1b4a0b4ba60ba40a9409240a094904360b2a07294b0b690a960a9644253a243904360b24351405194b0425354b1b351b251b051))).map Grid.toRows)
private def box23830_15_gram92_run0 : Option (Grid 12) := box23830_15_gram92_run0Rows.map Grid.ofRows
private theorem box23830_15_gram92_run0_eq : (box23830_15_gram91_left.bind (run row23830Orientation.signs 30 0xa342a321a3b0a296a1b4a0b4ba60ba40a9409240a094904360b2a07294b0b690a960a9644253a243904360b24351405194b0425354b1b351b251b051)) = box23830_15_gram92_run0 := by decide +kernel

private theorem box23830_15_gram92_run : box23830_15_gram91_left.bind (run row23830Orientation.signs 30 0xa342a321a3b0a296a1b4a0b4ba60ba40a9409240a094904360b2a07294b0b690a960a9644253a243904360b24351405194b0425354b1b351b251b051) = box23830_15_gram92_run0 :=
  box23830_15_gram92_run0_eq

def box23830_15_gram92 : Tree 12 := .close 30 0xa342a321a3b0a296a1b4a0b4ba60ba40a9409240a094904360b2a07294b0b690a960a9644253a243904360b24351405194b0425354b1b351b251b051
private theorem box23830_15_gram92_checked : box23830_15_gram92.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram91_left = true :=
  Tree.checkToFrom_close_eq box23830_15_gram92_run (by decide +kernel)

private def box23830_15_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram91_right.bind (run row23830Orientation.signs 32 0xa064a0726042a2b164b064a0b690ba60ba40a296a1b4a0b460a4a072a9b064b0b690ba60ba409240a0944253a24360b2a372a0724351405194b0b690a9604253a24360b254b142b1b251b051))).map Grid.toRows)
private def box23830_15_gram93_run0 : Option (Grid 12) := box23830_15_gram93_run0Rows.map Grid.ofRows
private theorem box23830_15_gram93_run0_eq : (box23830_15_gram91_right.bind (run row23830Orientation.signs 32 0xa064a0726042a2b164b064a0b690ba60ba40a296a1b4a0b460a4a072a9b064b0b690ba60ba409240a0944253a24360b2a372a0724351405194b0b690a9604253a24360b254b142b1b251b051)) = box23830_15_gram93_run0 := by decide +kernel

private def box23830_15_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram93_run0.bind (run row23830Orientation.signs 6 0xa064a0726042a2b164b064a0))).map Grid.toRows)
private def box23830_15_gram93_run32 : Option (Grid 12) := box23830_15_gram93_run32Rows.map Grid.ofRows
private theorem box23830_15_gram93_run32_eq : (box23830_15_gram93_run0.bind (run row23830Orientation.signs 6 0xa064a0726042a2b164b064a0)) = box23830_15_gram93_run32 := by decide +kernel

private theorem box23830_15_gram93_run : box23830_15_gram91_right.bind (run row23830Orientation.signs 38 0xa064a0726042a2b164b064a0b690ba60ba40a296a1b4a0b460a4a072a9b064b0b690ba60ba409240a0944253a24360b2a372a0724351405194b0b690a9604253a24360b254b142b1b251b051) = box23830_15_gram93_run32 :=
  run_from_eq row23830Orientation.signs 32 6 0xa064a0726042a2b164b064a0b690ba60ba40a296a1b4a0b460a4a072a9b064b0b690ba60ba409240a0944253a24360b2a372a0724351405194b0b690a9604253a24360b254b142b1b251b051 box23830_15_gram93_run0_eq (box23830_15_gram93_run32_eq)

def box23830_15_gram93 : Tree 12 := .close 38 0xa064a0726042a2b164b064a0b690ba60ba40a296a1b4a0b460a4a072a9b064b0b690ba60ba409240a0944253a24360b2a372a0724351405194b0b690a9604253a24360b254b142b1b251b051
private theorem box23830_15_gram93_checked : box23830_15_gram93.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram91_right = true :=
  Tree.checkToFrom_close_eq box23830_15_gram93_run (by decide +kernel)

def box23830_15_gram91 : Tree 12 := .split 30 0xa372a072a243a3727385a243a372705275327385a243a3727532a9644253703294b064b0b690649032107385a394908380534351b051405121505310 1 11 (108711792032715) box23830_15_gram92 box23830_15_gram93
private theorem box23830_15_gram91_checked : box23830_15_gram91.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram90_left = true :=
  Tree.checkToFrom_split_eq box23830_15_gram91_run box23830_15_gram91_left_eq box23830_15_gram91_right_eq box23830_15_gram92_checked box23830_15_gram93_checked

private def box23830_15_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram90_right.bind (run row23830Orientation.signs 27 0xa072a243a372705275327385a243a372a9647532703294b064b0b690649032107385a3949083425380534351b0514051325021505310))).map Grid.toRows)
private def box23830_15_gram94_run0 : Option (Grid 12) := box23830_15_gram94_run0Rows.map Grid.ofRows
private theorem box23830_15_gram94_run0_eq : (box23830_15_gram90_right.bind (run row23830Orientation.signs 27 0xa072a243a372705275327385a243a372a9647532703294b064b0b690649032107385a3949083425380534351b0514051325021505310)) = box23830_15_gram94_run0 := by decide +kernel

private theorem box23830_15_gram94_run : box23830_15_gram90_right.bind (run row23830Orientation.signs 27 0xa072a243a372705275327385a243a372a9647532703294b064b0b690649032107385a3949083425380534351b0514051325021505310) = box23830_15_gram94_run0 :=
  box23830_15_gram94_run0_eq

private def box23830_15_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram94_run0 0 0 1 11 (108711792032715) false).map Grid.toRows)
private def box23830_15_gram94_left : Option (Grid 12) := box23830_15_gram94_leftRows.map Grid.ofRows
private theorem box23830_15_gram94_left_eq : splitChild? row23830Orientation.signs box23830_15_gram94_run0 0 0 1 11 (108711792032715) false = box23830_15_gram94_left := by decide +kernel

private def box23830_15_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram94_run0 0 0 1 11 (108711792032715) true).map Grid.toRows)
private def box23830_15_gram94_right : Option (Grid 12) := box23830_15_gram94_rightRows.map Grid.ofRows
private theorem box23830_15_gram94_right_eq : splitChild? row23830Orientation.signs box23830_15_gram94_run0 0 0 1 11 (108711792032715) true = box23830_15_gram94_right := by decide +kernel

private def box23830_15_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram94_left.bind (run row23830Orientation.signs 29 0x60a4a07264b0b690a240a296a0b4ba60a940a094904360b2a07294b0b690a9609240a243904360b24351405194b0b690425360b254b1b251b051))).map Grid.toRows)
private def box23830_15_gram95_run0 : Option (Grid 12) := box23830_15_gram95_run0Rows.map Grid.ofRows
private theorem box23830_15_gram95_run0_eq : (box23830_15_gram94_left.bind (run row23830Orientation.signs 29 0x60a4a07264b0b690a240a296a0b4ba60a940a094904360b2a07294b0b690a9609240a243904360b24351405194b0b690425360b254b1b251b051)) = box23830_15_gram95_run0 := by decide +kernel

private theorem box23830_15_gram95_run : box23830_15_gram94_left.bind (run row23830Orientation.signs 29 0x60a4a07264b0b690a240a296a0b4ba60a940a094904360b2a07294b0b690a9609240a243904360b24351405194b0b690425360b254b1b251b051) = box23830_15_gram95_run0 :=
  box23830_15_gram95_run0_eq

def box23830_15_gram95 : Tree 12 := .close 29 0x60a4a07264b0b690a240a296a0b4ba60a940a094904360b2a07294b0b690a9609240a243904360b24351405194b0b690425360b254b1b251b051
private theorem box23830_15_gram95_checked : box23830_15_gram95.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram94_left = true :=
  Tree.checkToFrom_close_eq box23830_15_gram95_run (by decide +kernel)

private def box23830_15_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram94_right.bind (run row23830Orientation.signs 32 0xa09660a4a094a964a072a2b164a0ba60ba40a940a1b4a0b4a07294b064b0ba60ba40a094a24360b2a372a0724351405194b0b690a9604253a24360b254b142b1b251b051))).map Grid.toRows)
private def box23830_15_gram96_run0 : Option (Grid 12) := box23830_15_gram96_run0Rows.map Grid.ofRows
private theorem box23830_15_gram96_run0_eq : (box23830_15_gram94_right.bind (run row23830Orientation.signs 32 0xa09660a4a094a964a072a2b164a0ba60ba40a940a1b4a0b4a07294b064b0ba60ba40a094a24360b2a372a0724351405194b0b690a9604253a24360b254b142b1b251b051)) = box23830_15_gram96_run0 := by decide +kernel

private def box23830_15_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram96_run0.bind (run row23830Orientation.signs 2 0xa09660a4))).map Grid.toRows)
private def box23830_15_gram96_run32 : Option (Grid 12) := box23830_15_gram96_run32Rows.map Grid.ofRows
private theorem box23830_15_gram96_run32_eq : (box23830_15_gram96_run0.bind (run row23830Orientation.signs 2 0xa09660a4)) = box23830_15_gram96_run32 := by decide +kernel

private theorem box23830_15_gram96_run : box23830_15_gram94_right.bind (run row23830Orientation.signs 34 0xa09660a4a094a964a072a2b164a0ba60ba40a940a1b4a0b4a07294b064b0ba60ba40a094a24360b2a372a0724351405194b0b690a9604253a24360b254b142b1b251b051) = box23830_15_gram96_run32 :=
  run_from_eq row23830Orientation.signs 32 2 0xa09660a4a094a964a072a2b164a0ba60ba40a940a1b4a0b4a07294b064b0ba60ba40a094a24360b2a372a0724351405194b0b690a9604253a24360b254b142b1b251b051 box23830_15_gram96_run0_eq (box23830_15_gram96_run32_eq)

def box23830_15_gram96 : Tree 12 := .close 34 0xa09660a4a094a964a072a2b164a0ba60ba40a940a1b4a0b4a07294b064b0ba60ba40a094a24360b2a372a0724351405194b0b690a9604253a24360b254b142b1b251b051
private theorem box23830_15_gram96_checked : box23830_15_gram96.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram94_right = true :=
  Tree.checkToFrom_close_eq box23830_15_gram96_run (by decide +kernel)

def box23830_15_gram94 : Tree 12 := .split 27 0xa072a243a372705275327385a243a372a9647532703294b064b0b690649032107385a3949083425380534351b0514051325021505310 1 11 (108711792032715) box23830_15_gram95 box23830_15_gram96
private theorem box23830_15_gram94_checked : box23830_15_gram94.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram90_right = true :=
  Tree.checkToFrom_split_eq box23830_15_gram94_run box23830_15_gram94_left_eq box23830_15_gram94_right_eq box23830_15_gram95_checked box23830_15_gram96_checked

def box23830_15_gram90 : Tree 12 := .split 2 0x98b154b1 0 5 (193583128298724) box23830_15_gram91 box23830_15_gram94
private theorem box23830_15_gram90_checked : box23830_15_gram90.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram82_right = true :=
  Tree.checkToFrom_split_eq box23830_15_gram90_run box23830_15_gram90_left_eq box23830_15_gram90_right_eq box23830_15_gram91_checked box23830_15_gram94_checked

def box23830_15_gram82 : Tree 12 := .split 2 0x80515310 1 11 (103456097360774) box23830_15_gram83 box23830_15_gram90
theorem box23830_15_gram82_checked : box23830_15_gram82.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram81_left = true :=
  Tree.checkToFrom_split_eq box23830_15_gram82_run box23830_15_gram82_left_eq box23830_15_gram82_right_eq box23830_15_gram83_checked box23830_15_gram90_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
