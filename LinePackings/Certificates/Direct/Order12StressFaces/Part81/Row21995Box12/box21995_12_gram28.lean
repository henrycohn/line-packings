module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.Bounds

/-! # Gram checks for row 21995 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_12_gram28_run : box21995_12_gram12_right.bind (run row21995Orientation.signs 0 0x0) = box21995_12_gram12_right :=
  run_from_zero row21995Orientation.signs 0 box21995_12_gram12_right

private def box21995_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram12_right 0 0 1 11 (59792940610039) false).map Grid.toRows)
private def box21995_12_gram28_left : Option (Grid 12) := box21995_12_gram28_leftRows.map Grid.ofRows
private theorem box21995_12_gram28_left_eq : splitChild? row21995Orientation.signs box21995_12_gram12_right 0 0 1 11 (59792940610039) false = box21995_12_gram28_left := by decide +kernel

private def box21995_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram12_right 0 0 1 11 (59792940610039) true).map Grid.toRows)
private def box21995_12_gram28_right : Option (Grid 12) := box21995_12_gram28_rightRows.map Grid.ofRows
private theorem box21995_12_gram28_right_eq : splitChild? row21995Orientation.signs box21995_12_gram12_right 0 0 1 11 (59792940610039) true = box21995_12_gram28_right := by decide +kernel

private def box21995_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram28_left.bind (run row21995Orientation.signs 5 0xb310a1b8a8b2b251b051))).map Grid.toRows)
private def box21995_12_gram29_run0 : Option (Grid 12) := box21995_12_gram29_run0Rows.map Grid.ofRows
private theorem box21995_12_gram29_run0_eq : (box21995_12_gram28_left.bind (run row21995Orientation.signs 5 0xb310a1b8a8b2b251b051)) = box21995_12_gram29_run0 := by decide +kernel

private theorem box21995_12_gram29_run : box21995_12_gram28_left.bind (run row21995Orientation.signs 5 0xb310a1b8a8b2b251b051) = box21995_12_gram29_run0 :=
  box21995_12_gram29_run0_eq

private def box21995_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram29_run0 0 0 0 5 (197849766060296) false).map Grid.toRows)
private def box21995_12_gram29_left : Option (Grid 12) := box21995_12_gram29_leftRows.map Grid.ofRows
private theorem box21995_12_gram29_left_eq : splitChild? row21995Orientation.signs box21995_12_gram29_run0 0 0 0 5 (197849766060296) false = box21995_12_gram29_left := by decide +kernel

private def box21995_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram29_run0 0 0 0 5 (197849766060296) true).map Grid.toRows)
private def box21995_12_gram29_right : Option (Grid 12) := box21995_12_gram29_rightRows.map Grid.ofRows
private theorem box21995_12_gram29_right_eq : splitChild? row21995Orientation.signs box21995_12_gram29_run0 0 0 0 5 (197849766060296) true = box21995_12_gram29_right := by decide +kernel

private def box21995_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram29_left.bind (run row21995Orientation.signs 32 0xa3b8a1b540b1b4a0b4909460a532a8b140b1b4a094a0b490946040b1b4a094a0b4909460a0b140b1b4a094a0b490946040b1b4a040b1a051b4a0a2b5a1b5a532a0b1b460b3103210a1b8a8b2a3b2a0b2a5b1b351b251b05121505310))).map Grid.toRows)
private def box21995_12_gram30_run0 : Option (Grid 12) := box21995_12_gram30_run0Rows.map Grid.ofRows
private theorem box21995_12_gram30_run0_eq : (box21995_12_gram29_left.bind (run row21995Orientation.signs 32 0xa3b8a1b540b1b4a0b4909460a532a8b140b1b4a094a0b490946040b1b4a094a0b4909460a0b140b1b4a094a0b490946040b1b4a040b1a051b4a0a2b5a1b5a532a0b1b460b3103210a1b8a8b2a3b2a0b2a5b1b351b251b05121505310)) = box21995_12_gram30_run0 := by decide +kernel

private def box21995_12_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram30_run0.bind (run row21995Orientation.signs 14 0xa3b8a1b540b1b4a0b4909460a532a8b140b1b4a094a0b490946040b1))).map Grid.toRows)
private def box21995_12_gram30_run32 : Option (Grid 12) := box21995_12_gram30_run32Rows.map Grid.ofRows
private theorem box21995_12_gram30_run32_eq : (box21995_12_gram30_run0.bind (run row21995Orientation.signs 14 0xa3b8a1b540b1b4a0b4909460a532a8b140b1b4a094a0b490946040b1)) = box21995_12_gram30_run32 := by decide +kernel

private theorem box21995_12_gram30_run : box21995_12_gram29_left.bind (run row21995Orientation.signs 46 0xa3b8a1b540b1b4a0b4909460a532a8b140b1b4a094a0b490946040b1b4a094a0b4909460a0b140b1b4a094a0b490946040b1b4a040b1a051b4a0a2b5a1b5a532a0b1b460b3103210a1b8a8b2a3b2a0b2a5b1b351b251b05121505310) = box21995_12_gram30_run32 :=
  run_from_eq row21995Orientation.signs 32 14 0xa3b8a1b540b1b4a0b4909460a532a8b140b1b4a094a0b490946040b1b4a094a0b4909460a0b140b1b4a094a0b490946040b1b4a040b1a051b4a0a2b5a1b5a532a0b1b460b3103210a1b8a8b2a3b2a0b2a5b1b351b251b05121505310 box21995_12_gram30_run0_eq (box21995_12_gram30_run32_eq)

private def box21995_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram30_run32 0 0 1 11 (54258810755775) false).map Grid.toRows)
private def box21995_12_gram30_left : Option (Grid 12) := box21995_12_gram30_leftRows.map Grid.ofRows
private theorem box21995_12_gram30_left_eq : splitChild? row21995Orientation.signs box21995_12_gram30_run32 0 0 1 11 (54258810755775) false = box21995_12_gram30_left := by decide +kernel

private def box21995_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram30_run32 0 0 1 11 (54258810755775) true).map Grid.toRows)
private def box21995_12_gram30_right : Option (Grid 12) := box21995_12_gram30_rightRows.map Grid.ofRows
private theorem box21995_12_gram30_right_eq : splitChild? row21995Orientation.signs box21995_12_gram30_run32 0 0 1 11 (54258810755775) true = box21995_12_gram30_right := by decide +kernel

private def box21995_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram30_left.bind (run row21995Orientation.signs 26 0x81baa164619363a2a63291b0a640321063b9a3b8a1b8a2b521b5b2a3a3b2a8b1a5b1a0b140b1b351b251b051b4a0b4909460b640))).map Grid.toRows)
private def box21995_12_gram31_run0 : Option (Grid 12) := box21995_12_gram31_run0Rows.map Grid.ofRows
private theorem box21995_12_gram31_run0_eq : (box21995_12_gram30_left.bind (run row21995Orientation.signs 26 0x81baa164619363a2a63291b0a640321063b9a3b8a1b8a2b521b5b2a3a3b2a8b1a5b1a0b140b1b351b251b051b4a0b4909460b640)) = box21995_12_gram31_run0 := by decide +kernel

private theorem box21995_12_gram31_run : box21995_12_gram30_left.bind (run row21995Orientation.signs 26 0x81baa164619363a2a63291b0a640321063b9a3b8a1b8a2b521b5b2a3a3b2a8b1a5b1a0b140b1b351b251b051b4a0b4909460b640) = box21995_12_gram31_run0 :=
  box21995_12_gram31_run0_eq

def box21995_12_gram31 : Tree 12 := .close 26 0x81baa164619363a2a63291b0a640321063b9a3b8a1b8a2b521b5b2a3a3b2a8b1a5b1a0b140b1b351b251b051b4a0b4909460b640
private theorem box21995_12_gram31_checked : box21995_12_gram31.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram30_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram31_run (by decide +kernel)

private def box21995_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram30_right.bind (run row21995Orientation.signs 32 0xa096a06490a3a04343a2a362a63240b1436161b0b4a0b460a64063b9a3b842b561a4a064b693a26363a2a362a63254b1a0b140b1b4a0b4909460b640a640b31063b9a3b8a1b8a2b5a3b2a8b1a5b1a0b140b1b351b251b051b4a0b4909460b640))).map Grid.toRows)
private def box21995_12_gram32_run0 : Option (Grid 12) := box21995_12_gram32_run0Rows.map Grid.ofRows
private theorem box21995_12_gram32_run0_eq : (box21995_12_gram30_right.bind (run row21995Orientation.signs 32 0xa096a06490a3a04343a2a362a63240b1436161b0b4a0b460a64063b9a3b842b561a4a064b693a26363a2a362a63254b1a0b140b1b4a0b4909460b640a640b31063b9a3b8a1b8a2b5a3b2a8b1a5b1a0b140b1b351b251b051b4a0b4909460b640)) = box21995_12_gram32_run0 := by decide +kernel

private def box21995_12_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram32_run0.bind (run row21995Orientation.signs 16 0xa096a06490a3a04343a2a362a63240b1436161b0b4a0b460a64063b9a3b842b5))).map Grid.toRows)
private def box21995_12_gram32_run32 : Option (Grid 12) := box21995_12_gram32_run32Rows.map Grid.ofRows
private theorem box21995_12_gram32_run32_eq : (box21995_12_gram32_run0.bind (run row21995Orientation.signs 16 0xa096a06490a3a04343a2a362a63240b1436161b0b4a0b460a64063b9a3b842b5)) = box21995_12_gram32_run32 := by decide +kernel

private theorem box21995_12_gram32_run : box21995_12_gram30_right.bind (run row21995Orientation.signs 48 0xa096a06490a3a04343a2a362a63240b1436161b0b4a0b460a64063b9a3b842b561a4a064b693a26363a2a362a63254b1a0b140b1b4a0b4909460b640a640b31063b9a3b8a1b8a2b5a3b2a8b1a5b1a0b140b1b351b251b051b4a0b4909460b640) = box21995_12_gram32_run32 :=
  run_from_eq row21995Orientation.signs 32 16 0xa096a06490a3a04343a2a362a63240b1436161b0b4a0b460a64063b9a3b842b561a4a064b693a26363a2a362a63254b1a0b140b1b4a0b4909460b640a640b31063b9a3b8a1b8a2b5a3b2a8b1a5b1a0b140b1b351b251b051b4a0b4909460b640 box21995_12_gram32_run0_eq (box21995_12_gram32_run32_eq)

def box21995_12_gram32 : Tree 12 := .close 48 0xa096a06490a3a04343a2a362a63240b1436161b0b4a0b460a64063b9a3b842b561a4a064b693a26363a2a362a63254b1a0b140b1b4a0b4909460b640a640b31063b9a3b8a1b8a2b5a3b2a8b1a5b1a0b140b1b351b251b051b4a0b4909460b640
private theorem box21995_12_gram32_checked : box21995_12_gram32.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram30_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram32_run (by decide +kernel)

def box21995_12_gram30 : Tree 12 := .split 46 0xa3b8a1b540b1b4a0b4909460a532a8b140b1b4a094a0b490946040b1b4a094a0b4909460a0b140b1b4a094a0b490946040b1b4a040b1a051b4a0a2b5a1b5a532a0b1b460b3103210a1b8a8b2a3b2a0b2a5b1b351b251b05121505310 1 11 (54258810755775) box21995_12_gram31 box21995_12_gram32
private theorem box21995_12_gram30_checked : box21995_12_gram30.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram29_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram30_run box21995_12_gram30_left_eq box21995_12_gram30_right_eq box21995_12_gram31_checked box21995_12_gram32_checked

private def box21995_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram29_right.bind (run row21995Orientation.signs 32 0x219691a461a492a3a693a243914363a243a2a342435191b061b09460a940b640a640a2403210a3b8a1b892a6429621b5a064b2a392a342a390a3b69363a243a2a342a632a8b154b160b140b1b4a1435194a0b46081ba63b9a3b84296a2b561a4a164a06492a342a3b69363a2a342a632a8b1a5b154b160b140b14351b25161b0b4a094a042a0b4609460b640a640321063b94296a2b521b561a4a164a064b2a392a3b69363a2a362a63254b140b1b25161b0b4a094a0b460b640a640321063b9a3b8a2b521b5b2a3b69363a2a8b1a5b1a0b140b1b251b4a0b640a640321063b9a3b8a2b5a1b521b5b2a3a532a8b1a5b140b1b251b4a0b6403210a2b5a1b521b5b2a3a3b2a53240b1b251b4a040b1b4a03210a3b8a2b5a3b2a8b1a5b1a0b140b1b4a1a1b521b5b2a3a532b3103210a3b8a1b8a2b52153a8b2a3b2a0b2a5b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_12_gram33_run0 : Option (Grid 12) := box21995_12_gram33_run0Rows.map Grid.ofRows
private theorem box21995_12_gram33_run0_eq : (box21995_12_gram29_right.bind (run row21995Orientation.signs 32 0x219691a461a492a3a693a243914363a243a2a342435191b061b09460a940b640a640a2403210a3b8a1b892a6429621b5a064b2a392a342a390a3b69363a243a2a342a632a8b154b160b140b1b4a1435194a0b46081ba63b9a3b84296a2b561a4a164a06492a342a3b69363a2a342a632a8b1a5b154b160b140b14351b25161b0b4a094a042a0b4609460b640a640321063b94296a2b521b561a4a164a064b2a392a3b69363a2a362a63254b140b1b25161b0b4a094a0b460b640a640321063b9a3b8a2b521b5b2a3b69363a2a8b1a5b1a0b140b1b251b4a0b640a640321063b9a3b8a2b5a1b521b5b2a3a532a8b1a5b140b1b251b4a0b6403210a2b5a1b521b5b2a3a3b2a53240b1b251b4a040b1b4a03210a3b8a2b5a3b2a8b1a5b1a0b140b1b4a1a1b521b5b2a3a532b3103210a3b8a1b8a2b52153a8b2a3b2a0b2a5b1b351b251b051325021505310)) = box21995_12_gram33_run0 := by decide +kernel

private def box21995_12_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram33_run0.bind (run row21995Orientation.signs 32 0x219691a461a492a3a693a243914363a243a2a342435191b061b09460a940b640a640a2403210a3b8a1b892a6429621b5a064b2a392a342a390a3b69363a243a2a342a632a8b154b160b140b1b4a1435194a0b46081ba63b9a3b84296a2b561a4a164a06492a342a3b69363a2a342a632a8b1a5b154b160b140b14351b25161b0b4a094a042a0b4609460b640a640321063b94296a2b521b561a4a164a064b2a392a3b69363a2a362a63254b140b1b25161b0b4a094a0b460b640a640321063b9a3b8a2b521b5b2a3b69363a2a8b1a5b1a0b140b1b251b4a0b640a640321063b9a3b8a2b5a1b521b5b2a3a532a8b1a5b140b1b251b4a0b6403210a2b5a1b521b5b2a3a3b2a53240b1b251))).map Grid.toRows)
private def box21995_12_gram33_run32 : Option (Grid 12) := box21995_12_gram33_run32Rows.map Grid.ofRows
private theorem box21995_12_gram33_run32_eq : (box21995_12_gram33_run0.bind (run row21995Orientation.signs 32 0x219691a461a492a3a693a243914363a243a2a342435191b061b09460a940b640a640a2403210a3b8a1b892a6429621b5a064b2a392a342a390a3b69363a243a2a342a632a8b154b160b140b1b4a1435194a0b46081ba63b9a3b84296a2b561a4a164a06492a342a3b69363a2a342a632a8b1a5b154b160b140b14351b25161b0b4a094a042a0b4609460b640a640321063b94296a2b521b561a4a164a064b2a392a3b69363a2a362a63254b140b1b25161b0b4a094a0b460b640a640321063b9a3b8a2b521b5b2a3b69363a2a8b1a5b1a0b140b1b251b4a0b640a640321063b9a3b8a2b5a1b521b5b2a3a532a8b1a5b140b1b251b4a0b6403210a2b5a1b521b5b2a3a3b2a53240b1b251)) = box21995_12_gram33_run32 := by decide +kernel

private def box21995_12_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram33_run32.bind (run row21995Orientation.signs 32 0x219691a461a492a3a693a243914363a243a2a342435191b061b09460a940b640a640a2403210a3b8a1b892a6429621b5a064b2a392a342a390a3b69363a243a2a342a632a8b154b160b140b1b4a1435194a0b46081ba63b9a3b84296a2b561a4a164a06492a342a3b69363a2a342a632a8b1a5b154b160b140b14351b25161b0b4a094a042a0b4609460b640a640321063b94296a2b521b561a4a164a064b2a392a3b69363a2a362a63254b140b1b25161b0b4a094a0b460b640a640321063b9a3b8a2b521b5b2a3b693))).map Grid.toRows)
private def box21995_12_gram33_run64 : Option (Grid 12) := box21995_12_gram33_run64Rows.map Grid.ofRows
private theorem box21995_12_gram33_run64_eq : (box21995_12_gram33_run32.bind (run row21995Orientation.signs 32 0x219691a461a492a3a693a243914363a243a2a342435191b061b09460a940b640a640a2403210a3b8a1b892a6429621b5a064b2a392a342a390a3b69363a243a2a342a632a8b154b160b140b1b4a1435194a0b46081ba63b9a3b84296a2b561a4a164a06492a342a3b69363a2a342a632a8b1a5b154b160b140b14351b25161b0b4a094a042a0b4609460b640a640321063b94296a2b521b561a4a164a064b2a392a3b69363a2a362a63254b140b1b25161b0b4a094a0b460b640a640321063b9a3b8a2b521b5b2a3b693)) = box21995_12_gram33_run64 := by decide +kernel

private def box21995_12_gram33_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram33_run64.bind (run row21995Orientation.signs 32 0x219691a461a492a3a693a243914363a243a2a342435191b061b09460a940b640a640a2403210a3b8a1b892a6429621b5a064b2a392a342a390a3b69363a243a2a342a632a8b154b160b140b1b4a1435194a0b46081ba63b9a3b84296a2b561a4a164a06492a342a3b69363a2a342a632a8b1a5b154b160b140b14351b25161b0b4a094a042a0b4609460))).map Grid.toRows)
private def box21995_12_gram33_run96 : Option (Grid 12) := box21995_12_gram33_run96Rows.map Grid.ofRows
private theorem box21995_12_gram33_run96_eq : (box21995_12_gram33_run64.bind (run row21995Orientation.signs 32 0x219691a461a492a3a693a243914363a243a2a342435191b061b09460a940b640a640a2403210a3b8a1b892a6429621b5a064b2a392a342a390a3b69363a243a2a342a632a8b154b160b140b1b4a1435194a0b46081ba63b9a3b84296a2b561a4a164a06492a342a3b69363a2a342a632a8b1a5b154b160b140b14351b25161b0b4a094a042a0b4609460)) = box21995_12_gram33_run96 := by decide +kernel

private def box21995_12_gram33_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram33_run96.bind (run row21995Orientation.signs 32 0x219691a461a492a3a693a243914363a243a2a342435191b061b09460a940b640a640a2403210a3b8a1b892a6429621b5a064b2a392a342a390a3b69363a243a2a342a632a8b154b160b1))).map Grid.toRows)
private def box21995_12_gram33_run128 : Option (Grid 12) := box21995_12_gram33_run128Rows.map Grid.ofRows
private theorem box21995_12_gram33_run128_eq : (box21995_12_gram33_run96.bind (run row21995Orientation.signs 32 0x219691a461a492a3a693a243914363a243a2a342435191b061b09460a940b640a640a2403210a3b8a1b892a6429621b5a064b2a392a342a390a3b69363a243a2a342a632a8b154b160b1)) = box21995_12_gram33_run128 := by decide +kernel

private def box21995_12_gram33_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram33_run128.bind (run row21995Orientation.signs 5 0x219691a461a492a3a693))).map Grid.toRows)
private def box21995_12_gram33_run160 : Option (Grid 12) := box21995_12_gram33_run160Rows.map Grid.ofRows
private theorem box21995_12_gram33_run160_eq : (box21995_12_gram33_run128.bind (run row21995Orientation.signs 5 0x219691a461a492a3a693)) = box21995_12_gram33_run160 := by decide +kernel

private theorem box21995_12_gram33_run : box21995_12_gram29_right.bind (run row21995Orientation.signs 165 0x219691a461a492a3a693a243914363a243a2a342435191b061b09460a940b640a640a2403210a3b8a1b892a6429621b5a064b2a392a342a390a3b69363a243a2a342a632a8b154b160b140b1b4a1435194a0b46081ba63b9a3b84296a2b561a4a164a06492a342a3b69363a2a342a632a8b1a5b154b160b140b14351b25161b0b4a094a042a0b4609460b640a640321063b94296a2b521b561a4a164a064b2a392a3b69363a2a362a63254b140b1b25161b0b4a094a0b460b640a640321063b9a3b8a2b521b5b2a3b69363a2a8b1a5b1a0b140b1b251b4a0b640a640321063b9a3b8a2b5a1b521b5b2a3a532a8b1a5b140b1b251b4a0b6403210a2b5a1b521b5b2a3a3b2a53240b1b251b4a040b1b4a03210a3b8a2b5a3b2a8b1a5b1a0b140b1b4a1a1b521b5b2a3a532b3103210a3b8a1b8a2b52153a8b2a3b2a0b2a5b1b351b251b051325021505310) = box21995_12_gram33_run160 :=
  run_from_eq row21995Orientation.signs 32 133 0x219691a461a492a3a693a243914363a243a2a342435191b061b09460a940b640a640a2403210a3b8a1b892a6429621b5a064b2a392a342a390a3b69363a243a2a342a632a8b154b160b140b1b4a1435194a0b46081ba63b9a3b84296a2b561a4a164a06492a342a3b69363a2a342a632a8b1a5b154b160b140b14351b25161b0b4a094a042a0b4609460b640a640321063b94296a2b521b561a4a164a064b2a392a3b69363a2a362a63254b140b1b25161b0b4a094a0b460b640a640321063b9a3b8a2b521b5b2a3b69363a2a8b1a5b1a0b140b1b251b4a0b640a640321063b9a3b8a2b5a1b521b5b2a3a532a8b1a5b140b1b251b4a0b6403210a2b5a1b521b5b2a3a3b2a53240b1b251b4a040b1b4a03210a3b8a2b5a3b2a8b1a5b1a0b140b1b4a1a1b521b5b2a3a532b3103210a3b8a1b8a2b52153a8b2a3b2a0b2a5b1b351b251b051325021505310 box21995_12_gram33_run0_eq (run_from_eq row21995Orientation.signs 32 101 0x219691a461a492a3a693a243914363a243a2a342435191b061b09460a940b640a640a2403210a3b8a1b892a6429621b5a064b2a392a342a390a3b69363a243a2a342a632a8b154b160b140b1b4a1435194a0b46081ba63b9a3b84296a2b561a4a164a06492a342a3b69363a2a342a632a8b1a5b154b160b140b14351b25161b0b4a094a042a0b4609460b640a640321063b94296a2b521b561a4a164a064b2a392a3b69363a2a362a63254b140b1b25161b0b4a094a0b460b640a640321063b9a3b8a2b521b5b2a3b69363a2a8b1a5b1a0b140b1b251b4a0b640a640321063b9a3b8a2b5a1b521b5b2a3a532a8b1a5b140b1b251b4a0b6403210a2b5a1b521b5b2a3a3b2a53240b1b251 box21995_12_gram33_run32_eq (run_from_eq row21995Orientation.signs 32 69 0x219691a461a492a3a693a243914363a243a2a342435191b061b09460a940b640a640a2403210a3b8a1b892a6429621b5a064b2a392a342a390a3b69363a243a2a342a632a8b154b160b140b1b4a1435194a0b46081ba63b9a3b84296a2b561a4a164a06492a342a3b69363a2a342a632a8b1a5b154b160b140b14351b25161b0b4a094a042a0b4609460b640a640321063b94296a2b521b561a4a164a064b2a392a3b69363a2a362a63254b140b1b25161b0b4a094a0b460b640a640321063b9a3b8a2b521b5b2a3b693 box21995_12_gram33_run64_eq (run_from_eq row21995Orientation.signs 32 37 0x219691a461a492a3a693a243914363a243a2a342435191b061b09460a940b640a640a2403210a3b8a1b892a6429621b5a064b2a392a342a390a3b69363a243a2a342a632a8b154b160b140b1b4a1435194a0b46081ba63b9a3b84296a2b561a4a164a06492a342a3b69363a2a342a632a8b1a5b154b160b140b14351b25161b0b4a094a042a0b4609460 box21995_12_gram33_run96_eq (run_from_eq row21995Orientation.signs 32 5 0x219691a461a492a3a693a243914363a243a2a342435191b061b09460a940b640a640a2403210a3b8a1b892a6429621b5a064b2a392a342a390a3b69363a243a2a342a632a8b154b160b1 box21995_12_gram33_run128_eq (box21995_12_gram33_run160_eq)))))

def box21995_12_gram33 : Tree 12 := .close 165 0x219691a461a492a3a693a243914363a243a2a342435191b061b09460a940b640a640a2403210a3b8a1b892a6429621b5a064b2a392a342a390a3b69363a243a2a342a632a8b154b160b140b1b4a1435194a0b46081ba63b9a3b84296a2b561a4a164a06492a342a3b69363a2a342a632a8b1a5b154b160b140b14351b25161b0b4a094a042a0b4609460b640a640321063b94296a2b521b561a4a164a064b2a392a3b69363a2a362a63254b140b1b25161b0b4a094a0b460b640a640321063b9a3b8a2b521b5b2a3b69363a2a8b1a5b1a0b140b1b251b4a0b640a640321063b9a3b8a2b5a1b521b5b2a3a532a8b1a5b140b1b251b4a0b6403210a2b5a1b521b5b2a3a3b2a53240b1b251b4a040b1b4a03210a3b8a2b5a3b2a8b1a5b1a0b140b1b4a1a1b521b5b2a3a532b3103210a3b8a1b8a2b52153a8b2a3b2a0b2a5b1b351b251b051325021505310
private theorem box21995_12_gram33_checked : box21995_12_gram33.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram29_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram33_run (by decide +kernel)

def box21995_12_gram29 : Tree 12 := .split 5 0xb310a1b8a8b2b251b051 0 5 (197849766060296) box21995_12_gram30 box21995_12_gram33
private theorem box21995_12_gram29_checked : box21995_12_gram29.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram28_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram29_run box21995_12_gram29_left_eq box21995_12_gram29_right_eq box21995_12_gram30_checked box21995_12_gram33_checked

private theorem box21995_12_gram34_run : box21995_12_gram28_right.bind (run row21995Orientation.signs 0 0x0) = box21995_12_gram28_right :=
  run_from_zero row21995Orientation.signs 0 box21995_12_gram28_right

private def box21995_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram28_right 0 0 0 5 (197849766060296) false).map Grid.toRows)
private def box21995_12_gram34_left : Option (Grid 12) := box21995_12_gram34_leftRows.map Grid.ofRows
private theorem box21995_12_gram34_left_eq : splitChild? row21995Orientation.signs box21995_12_gram28_right 0 0 0 5 (197849766060296) false = box21995_12_gram34_left := by decide +kernel

private def box21995_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram28_right 0 0 0 5 (197849766060296) true).map Grid.toRows)
private def box21995_12_gram34_right : Option (Grid 12) := box21995_12_gram34_rightRows.map Grid.ofRows
private theorem box21995_12_gram34_right_eq : splitChild? row21995Orientation.signs box21995_12_gram28_right 0 0 0 5 (197849766060296) true = box21995_12_gram34_right := by decide +kernel

private def box21995_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram34_left.bind (run row21995Orientation.signs 11 0xa3b8b3103210a1b88053a8b2a0b2b251b05121505310))).map Grid.toRows)
private def box21995_12_gram35_run0 : Option (Grid 12) := box21995_12_gram35_run0Rows.map Grid.ofRows
private theorem box21995_12_gram35_run0_eq : (box21995_12_gram34_left.bind (run row21995Orientation.signs 11 0xa3b8b3103210a1b88053a8b2a0b2b251b05121505310)) = box21995_12_gram35_run0 := by decide +kernel

private theorem box21995_12_gram35_run : box21995_12_gram34_left.bind (run row21995Orientation.signs 11 0xa3b8b3103210a1b88053a8b2a0b2b251b05121505310) = box21995_12_gram35_run0 :=
  box21995_12_gram35_run0_eq

private def box21995_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram35_run0 0 0 1 11 (65327070464303) false).map Grid.toRows)
private def box21995_12_gram35_left : Option (Grid 12) := box21995_12_gram35_leftRows.map Grid.ofRows
private theorem box21995_12_gram35_left_eq : splitChild? row21995Orientation.signs box21995_12_gram35_run0 0 0 1 11 (65327070464303) false = box21995_12_gram35_left := by decide +kernel

private def box21995_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram35_run0 0 0 1 11 (65327070464303) true).map Grid.toRows)
private def box21995_12_gram35_right : Option (Grid 12) := box21995_12_gram35_rightRows.map Grid.ofRows
private theorem box21995_12_gram35_right_eq : splitChild? row21995Orientation.signs box21995_12_gram35_run0 0 0 1 11 (65327070464303) true = box21995_12_gram35_right := by decide +kernel

private def box21995_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram35_left.bind (run row21995Orientation.signs 32 0x3160634063b961a4a632a2b1a341b64063b9a1b440b1435161b0b4a0b460b64054b140b1b4a0b690b460a3b8908398b1a0b140b191b0b4a0b690b460b310a1b8a1b598b3a8b2a532a0b1b351b251b051))).map Grid.toRows)
private def box21995_12_gram36_run0 : Option (Grid 12) := box21995_12_gram36_run0Rows.map Grid.ofRows
private theorem box21995_12_gram36_run0_eq : (box21995_12_gram35_left.bind (run row21995Orientation.signs 32 0x3160634063b961a4a632a2b1a341b64063b9a1b440b1435161b0b4a0b460b64054b140b1b4a0b690b460a3b8908398b1a0b140b191b0b4a0b690b460b310a1b8a1b598b3a8b2a532a0b1b351b251b051)) = box21995_12_gram36_run0 := by decide +kernel

private def box21995_12_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram36_run0.bind (run row21995Orientation.signs 8 0x3160634063b961a4a632a2b1a341b640))).map Grid.toRows)
private def box21995_12_gram36_run32 : Option (Grid 12) := box21995_12_gram36_run32Rows.map Grid.ofRows
private theorem box21995_12_gram36_run32_eq : (box21995_12_gram36_run0.bind (run row21995Orientation.signs 8 0x3160634063b961a4a632a2b1a341b640)) = box21995_12_gram36_run32 := by decide +kernel

private theorem box21995_12_gram36_run : box21995_12_gram35_left.bind (run row21995Orientation.signs 40 0x3160634063b961a4a632a2b1a341b64063b9a1b440b1435161b0b4a0b460b64054b140b1b4a0b690b460a3b8908398b1a0b140b191b0b4a0b690b460b310a1b8a1b598b3a8b2a532a0b1b351b251b051) = box21995_12_gram36_run32 :=
  run_from_eq row21995Orientation.signs 32 8 0x3160634063b961a4a632a2b1a341b64063b9a1b440b1435161b0b4a0b460b64054b140b1b4a0b690b460a3b8908398b1a0b140b191b0b4a0b690b460b310a1b8a1b598b3a8b2a532a0b1b351b251b051 box21995_12_gram36_run0_eq (box21995_12_gram36_run32_eq)

def box21995_12_gram36 : Tree 12 := .close 40 0x3160634063b961a4a632a2b1a341b64063b9a1b440b1435161b0b4a0b460b64054b140b1b4a0b690b460a3b8908398b1a0b140b191b0b4a0b690b460b310a1b8a1b598b3a8b2a532a0b1b351b251b051
private theorem box21995_12_gram36_checked : box21995_12_gram36.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram35_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram36_run (by decide +kernel)

private def box21995_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram35_right.bind (run row21995Orientation.signs 32 0x80434362435163414231803161b0b69084ba81ba63b943b84296a1b492a3908384b154b1a2b1b481a34194b0b4a0b4609840b64084ba43b8a1b480b4a0b140b1b4814351b460946084baa3b8a1b8a8b184b154b140b18451b4a0b690b4909460a1b584939083a53254b1a2b140b1435194b043b0b4a0b46098b3a3b254b1a0b140b1b4a0b690b460b310a1b8a8b2a0b1b251b051))).map Grid.toRows)
private def box21995_12_gram37_run0 : Option (Grid 12) := box21995_12_gram37_run0Rows.map Grid.ofRows
private theorem box21995_12_gram37_run0_eq : (box21995_12_gram35_right.bind (run row21995Orientation.signs 32 0x80434362435163414231803161b0b69084ba81ba63b943b84296a1b492a3908384b154b1a2b1b481a34194b0b4a0b4609840b64084ba43b8a1b480b4a0b140b1b4814351b460946084baa3b8a1b8a8b184b154b140b18451b4a0b690b4909460a1b584939083a53254b1a2b140b1435194b043b0b4a0b46098b3a3b254b1a0b140b1b4a0b690b460b310a1b8a8b2a0b1b251b051)) = box21995_12_gram37_run0 := by decide +kernel

private def box21995_12_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram37_run0.bind (run row21995Orientation.signs 32 0x80434362435163414231803161b0b69084ba81ba63b943b84296a1b492a3908384b154b1a2b1b481a34194b0b4a0b4609840b64084ba43b8a1b480b4a0b140b1b4814351b460946084baa3b8a1b8a8b184b154b1))).map Grid.toRows)
private def box21995_12_gram37_run32 : Option (Grid 12) := box21995_12_gram37_run32Rows.map Grid.ofRows
private theorem box21995_12_gram37_run32_eq : (box21995_12_gram37_run0.bind (run row21995Orientation.signs 32 0x80434362435163414231803161b0b69084ba81ba63b943b84296a1b492a3908384b154b1a2b1b481a34194b0b4a0b4609840b64084ba43b8a1b480b4a0b140b1b4814351b460946084baa3b8a1b8a8b184b154b1)) = box21995_12_gram37_run32 := by decide +kernel

private def box21995_12_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram37_run32.bind (run row21995Orientation.signs 10 0x80434362435163414231803161b0b69084ba81ba))).map Grid.toRows)
private def box21995_12_gram37_run64 : Option (Grid 12) := box21995_12_gram37_run64Rows.map Grid.ofRows
private theorem box21995_12_gram37_run64_eq : (box21995_12_gram37_run32.bind (run row21995Orientation.signs 10 0x80434362435163414231803161b0b69084ba81ba)) = box21995_12_gram37_run64 := by decide +kernel

private theorem box21995_12_gram37_run : box21995_12_gram35_right.bind (run row21995Orientation.signs 74 0x80434362435163414231803161b0b69084ba81ba63b943b84296a1b492a3908384b154b1a2b1b481a34194b0b4a0b4609840b64084ba43b8a1b480b4a0b140b1b4814351b460946084baa3b8a1b8a8b184b154b140b18451b4a0b690b4909460a1b584939083a53254b1a2b140b1435194b043b0b4a0b46098b3a3b254b1a0b140b1b4a0b690b460b310a1b8a8b2a0b1b251b051) = box21995_12_gram37_run64 :=
  run_from_eq row21995Orientation.signs 32 42 0x80434362435163414231803161b0b69084ba81ba63b943b84296a1b492a3908384b154b1a2b1b481a34194b0b4a0b4609840b64084ba43b8a1b480b4a0b140b1b4814351b460946084baa3b8a1b8a8b184b154b140b18451b4a0b690b4909460a1b584939083a53254b1a2b140b1435194b043b0b4a0b46098b3a3b254b1a0b140b1b4a0b690b460b310a1b8a8b2a0b1b251b051 box21995_12_gram37_run0_eq (run_from_eq row21995Orientation.signs 32 10 0x80434362435163414231803161b0b69084ba81ba63b943b84296a1b492a3908384b154b1a2b1b481a34194b0b4a0b4609840b64084ba43b8a1b480b4a0b140b1b4814351b460946084baa3b8a1b8a8b184b154b1 box21995_12_gram37_run32_eq (box21995_12_gram37_run64_eq))

def box21995_12_gram37 : Tree 12 := .close 74 0x80434362435163414231803161b0b69084ba81ba63b943b84296a1b492a3908384b154b1a2b1b481a34194b0b4a0b4609840b64084ba43b8a1b480b4a0b140b1b4814351b460946084baa3b8a1b8a8b184b154b140b18451b4a0b690b4909460a1b584939083a53254b1a2b140b1435194b043b0b4a0b46098b3a3b254b1a0b140b1b4a0b690b460b310a1b8a8b2a0b1b251b051
private theorem box21995_12_gram37_checked : box21995_12_gram37.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram35_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram37_run (by decide +kernel)

def box21995_12_gram35 : Tree 12 := .split 11 0xa3b8b3103210a1b88053a8b2a0b2b251b05121505310 1 11 (65327070464303) box21995_12_gram36 box21995_12_gram37
private theorem box21995_12_gram35_checked : box21995_12_gram35.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram34_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram35_run box21995_12_gram35_left_eq box21995_12_gram35_right_eq box21995_12_gram36_checked box21995_12_gram37_checked

private def box21995_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram34_right.bind (run row21995Orientation.signs 32 0xa1b58430849340b1435143b0b4a0946040b1b4a0a53254b140b1b4a0a0b13210a1b52153a0b2a532a2b1b4603210a1b898b3b2a3b690a3b821538053a8b2a3b2b351b251b051325021505310))).map Grid.toRows)
private def box21995_12_gram38_run0 : Option (Grid 12) := box21995_12_gram38_run0Rows.map Grid.ofRows
private theorem box21995_12_gram38_run0_eq : (box21995_12_gram34_right.bind (run row21995Orientation.signs 32 0xa1b58430849340b1435143b0b4a0946040b1b4a0a53254b140b1b4a0a0b13210a1b52153a0b2a532a2b1b4603210a1b898b3b2a3b690a3b821538053a8b2a3b2b351b251b051325021505310)) = box21995_12_gram38_run0 := by decide +kernel

private def box21995_12_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram38_run0.bind (run row21995Orientation.signs 6 0xa1b58430849340b1435143b0))).map Grid.toRows)
private def box21995_12_gram38_run32 : Option (Grid 12) := box21995_12_gram38_run32Rows.map Grid.ofRows
private theorem box21995_12_gram38_run32_eq : (box21995_12_gram38_run0.bind (run row21995Orientation.signs 6 0xa1b58430849340b1435143b0)) = box21995_12_gram38_run32 := by decide +kernel

private theorem box21995_12_gram38_run : box21995_12_gram34_right.bind (run row21995Orientation.signs 38 0xa1b58430849340b1435143b0b4a0946040b1b4a0a53254b140b1b4a0a0b13210a1b52153a0b2a532a2b1b4603210a1b898b3b2a3b690a3b821538053a8b2a3b2b351b251b051325021505310) = box21995_12_gram38_run32 :=
  run_from_eq row21995Orientation.signs 32 6 0xa1b58430849340b1435143b0b4a0946040b1b4a0a53254b140b1b4a0a0b13210a1b52153a0b2a532a2b1b4603210a1b898b3b2a3b690a3b821538053a8b2a3b2b351b251b051325021505310 box21995_12_gram38_run0_eq (box21995_12_gram38_run32_eq)

private def box21995_12_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram38_run32 0 0 1 11 (65327070464303) false).map Grid.toRows)
private def box21995_12_gram38_left : Option (Grid 12) := box21995_12_gram38_leftRows.map Grid.ofRows
private theorem box21995_12_gram38_left_eq : splitChild? row21995Orientation.signs box21995_12_gram38_run32 0 0 1 11 (65327070464303) false = box21995_12_gram38_left := by decide +kernel

private def box21995_12_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram38_run32 0 0 1 11 (65327070464303) true).map Grid.toRows)
private def box21995_12_gram38_right : Option (Grid 12) := box21995_12_gram38_rightRows.map Grid.ofRows
private theorem box21995_12_gram38_right_eq : splitChild? row21995Orientation.signs box21995_12_gram38_run32 0 0 1 11 (65327070464303) true = box21995_12_gram38_right := by decide +kernel

private def box21995_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram38_left.bind (run row21995Orientation.signs 32 0xa26363a2a640321063b9a2b521b5b2a3a5b140b1b4a0a690b4909460b640a3b89083a3b2a0b140b1b4a0b4909460b310a1b8a1b598b3a0b140b1b351b251b051b4a0))).map Grid.toRows)
private def box21995_12_gram39_run0 : Option (Grid 12) := box21995_12_gram39_run0Rows.map Grid.ofRows
private theorem box21995_12_gram39_run0_eq : (box21995_12_gram38_left.bind (run row21995Orientation.signs 32 0xa26363a2a640321063b9a2b521b5b2a3a5b140b1b4a0a690b4909460b640a3b89083a3b2a0b140b1b4a0b4909460b310a1b8a1b598b3a0b140b1b351b251b051b4a0)) = box21995_12_gram39_run0 := by decide +kernel

private def box21995_12_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram39_run0.bind (run row21995Orientation.signs 1 0xa263))).map Grid.toRows)
private def box21995_12_gram39_run32 : Option (Grid 12) := box21995_12_gram39_run32Rows.map Grid.ofRows
private theorem box21995_12_gram39_run32_eq : (box21995_12_gram39_run0.bind (run row21995Orientation.signs 1 0xa263)) = box21995_12_gram39_run32 := by decide +kernel

private theorem box21995_12_gram39_run : box21995_12_gram38_left.bind (run row21995Orientation.signs 33 0xa26363a2a640321063b9a2b521b5b2a3a5b140b1b4a0a690b4909460b640a3b89083a3b2a0b140b1b4a0b4909460b310a1b8a1b598b3a0b140b1b351b251b051b4a0) = box21995_12_gram39_run32 :=
  run_from_eq row21995Orientation.signs 32 1 0xa26363a2a640321063b9a2b521b5b2a3a5b140b1b4a0a690b4909460b640a3b89083a3b2a0b140b1b4a0b4909460b310a1b8a1b598b3a0b140b1b351b251b051b4a0 box21995_12_gram39_run0_eq (box21995_12_gram39_run32_eq)

def box21995_12_gram39 : Tree 12 := .close 33 0xa26363a2a640321063b9a2b521b5b2a3a5b140b1b4a0a690b4909460b640a3b89083a3b2a0b140b1b4a0b4909460b310a1b8a1b598b3a0b140b1b351b251b051b4a0
private theorem box21995_12_gram39_checked : box21995_12_gram39.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram38_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram39_run (by decide +kernel)

private def box21995_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram38_right.bind (run row21995Orientation.signs 32 0xb8a4a8b184b1b481b490946084ba81baa1b4908384b140b194b0b4a0b490946098b39083a0b140b1b4a094a0b4909460b310a1b898b3908398b1a0b180b140b1b351b05191b0))).map Grid.toRows)
private def box21995_12_gram40_run0 : Option (Grid 12) := box21995_12_gram40_run0Rows.map Grid.ofRows
private theorem box21995_12_gram40_run0_eq : (box21995_12_gram38_right.bind (run row21995Orientation.signs 32 0xb8a4a8b184b1b481b490946084ba81baa1b4908384b140b194b0b4a0b490946098b39083a0b140b1b4a094a0b4909460b310a1b898b3908398b1a0b180b140b1b351b05191b0)) = box21995_12_gram40_run0 := by decide +kernel

private def box21995_12_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram40_run0.bind (run row21995Orientation.signs 3 0xb8a4a8b184b1))).map Grid.toRows)
private def box21995_12_gram40_run32 : Option (Grid 12) := box21995_12_gram40_run32Rows.map Grid.ofRows
private theorem box21995_12_gram40_run32_eq : (box21995_12_gram40_run0.bind (run row21995Orientation.signs 3 0xb8a4a8b184b1)) = box21995_12_gram40_run32 := by decide +kernel

private theorem box21995_12_gram40_run : box21995_12_gram38_right.bind (run row21995Orientation.signs 35 0xb8a4a8b184b1b481b490946084ba81baa1b4908384b140b194b0b4a0b490946098b39083a0b140b1b4a094a0b4909460b310a1b898b3908398b1a0b180b140b1b351b05191b0) = box21995_12_gram40_run32 :=
  run_from_eq row21995Orientation.signs 32 3 0xb8a4a8b184b1b481b490946084ba81baa1b4908384b140b194b0b4a0b490946098b39083a0b140b1b4a094a0b4909460b310a1b898b3908398b1a0b180b140b1b351b05191b0 box21995_12_gram40_run0_eq (box21995_12_gram40_run32_eq)

def box21995_12_gram40 : Tree 12 := .close 35 0xb8a4a8b184b1b481b490946084ba81baa1b4908384b140b194b0b4a0b490946098b39083a0b140b1b4a094a0b4909460b310a1b898b3908398b1a0b180b140b1b351b05191b0
private theorem box21995_12_gram40_checked : box21995_12_gram40.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram38_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram40_run (by decide +kernel)

def box21995_12_gram38 : Tree 12 := .split 38 0xa1b58430849340b1435143b0b4a0946040b1b4a0a53254b140b1b4a0a0b13210a1b52153a0b2a532a2b1b4603210a1b898b3b2a3b690a3b821538053a8b2a3b2b351b251b051325021505310 1 11 (65327070464303) box21995_12_gram39 box21995_12_gram40
private theorem box21995_12_gram38_checked : box21995_12_gram38.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram34_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram38_run box21995_12_gram38_left_eq box21995_12_gram38_right_eq box21995_12_gram39_checked box21995_12_gram40_checked

def box21995_12_gram34 : Tree 12 := .split 0 0x0 0 5 (197849766060296) box21995_12_gram35 box21995_12_gram38
private theorem box21995_12_gram34_checked : box21995_12_gram34.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram28_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram34_run box21995_12_gram34_left_eq box21995_12_gram34_right_eq box21995_12_gram35_checked box21995_12_gram38_checked

def box21995_12_gram28 : Tree 12 := .split 0 0x0 1 11 (59792940610039) box21995_12_gram29 box21995_12_gram34
theorem box21995_12_gram28_checked : box21995_12_gram28.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram12_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram28_run box21995_12_gram28_left_eq box21995_12_gram28_right_eq box21995_12_gram29_checked box21995_12_gram34_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
