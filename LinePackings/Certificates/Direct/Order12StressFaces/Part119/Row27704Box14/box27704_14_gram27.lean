module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box14.Bounds

/-! # Gram checks for row 27704 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27704_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram26_left.bind (run row27704Orientation.signs 1 0xb263))).map Grid.toRows)
private def box27704_14_gram27_run0 : Option (Grid 12) := box27704_14_gram27_run0Rows.map Grid.ofRows
private theorem box27704_14_gram27_run0_eq : (box27704_14_gram26_left.bind (run row27704Orientation.signs 1 0xb263)) = box27704_14_gram27_run0 := by decide +kernel

private theorem box27704_14_gram27_run : box27704_14_gram26_left.bind (run row27704Orientation.signs 1 0xb263) = box27704_14_gram27_run0 :=
  box27704_14_gram27_run0_eq

private def box27704_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram27_run0 0 0 0 8 (98946982422611) false).map Grid.toRows)
private def box27704_14_gram27_left : Option (Grid 12) := box27704_14_gram27_leftRows.map Grid.ofRows
private theorem box27704_14_gram27_left_eq : splitChild? row27704Orientation.signs box27704_14_gram27_run0 0 0 0 8 (98946982422611) false = box27704_14_gram27_left := by decide +kernel

private def box27704_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram27_run0 0 0 0 8 (98946982422611) true).map Grid.toRows)
private def box27704_14_gram27_right : Option (Grid 12) := box27704_14_gram27_rightRows.map Grid.ofRows
private theorem box27704_14_gram27_right_eq : splitChild? row27704Orientation.signs box27704_14_gram27_run0 0 0 0 8 (98946982422611) true = box27704_14_gram27_right := by decide +kernel

private def box27704_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram27_left.bind (run row27704Orientation.signs 14 0x849040818490408184904081849040818490a2879083874182308130))).map Grid.toRows)
private def box27704_14_gram28_run0 : Option (Grid 12) := box27704_14_gram28_run0Rows.map Grid.ofRows
private theorem box27704_14_gram28_run0_eq : (box27704_14_gram27_left.bind (run row27704Orientation.signs 14 0x849040818490408184904081849040818490a2879083874182308130)) = box27704_14_gram28_run0 := by decide +kernel

private theorem box27704_14_gram28_run : box27704_14_gram27_left.bind (run row27704Orientation.signs 14 0x849040818490408184904081849040818490a2879083874182308130) = box27704_14_gram28_run0 :=
  box27704_14_gram28_run0_eq

private def box27704_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram28_run0 0 0 2 3 (44692479982037) false).map Grid.toRows)
private def box27704_14_gram28_left : Option (Grid 12) := box27704_14_gram28_leftRows.map Grid.ofRows
private theorem box27704_14_gram28_left_eq : splitChild? row27704Orientation.signs box27704_14_gram28_run0 0 0 2 3 (44692479982037) false = box27704_14_gram28_left := by decide +kernel

private def box27704_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram28_run0 0 0 2 3 (44692479982037) true).map Grid.toRows)
private def box27704_14_gram28_right : Option (Grid 12) := box27704_14_gram28_rightRows.map Grid.ofRows
private theorem box27704_14_gram28_right_eq : splitChild? row27704Orientation.signs box27704_14_gram28_run0 0 0 2 3 (44692479982037) true = box27704_14_gram28_right := by decide +kernel

private def box27704_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram28_left.bind (run row27704Orientation.signs 27 0xa2b8a1b5ba3254a1a481a381a2b8a1b5ba32a381a2b8a1b5ba32a381a1b5ba32b132b032a032b481a381a287a1b5b263b13282302130))).map Grid.toRows)
private def box27704_14_gram29_run0 : Option (Grid 12) := box27704_14_gram29_run0Rows.map Grid.ofRows
private theorem box27704_14_gram29_run0_eq : (box27704_14_gram28_left.bind (run row27704Orientation.signs 27 0xa2b8a1b5ba3254a1a481a381a2b8a1b5ba32a381a2b8a1b5ba32a381a1b5ba32b132b032a032b481a381a287a1b5b263b13282302130)) = box27704_14_gram29_run0 := by decide +kernel

private theorem box27704_14_gram29_run : box27704_14_gram28_left.bind (run row27704Orientation.signs 27 0xa2b8a1b5ba3254a1a481a381a2b8a1b5ba32a381a2b8a1b5ba32a381a1b5ba32b132b032a032b481a381a287a1b5b263b13282302130) = box27704_14_gram29_run0 :=
  box27704_14_gram29_run0_eq

private def box27704_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram29_run0 0 0 0 8 (87908738490621) false).map Grid.toRows)
private def box27704_14_gram29_left : Option (Grid 12) := box27704_14_gram29_leftRows.map Grid.ofRows
private theorem box27704_14_gram29_left_eq : splitChild? row27704Orientation.signs box27704_14_gram29_run0 0 0 0 8 (87908738490621) false = box27704_14_gram29_left := by decide +kernel

private def box27704_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram29_run0 0 0 0 8 (87908738490621) true).map Grid.toRows)
private def box27704_14_gram29_right : Option (Grid 12) := box27704_14_gram29_rightRows.map Grid.ofRows
private theorem box27704_14_gram29_right_eq : splitChild? row27704Orientation.signs box27704_14_gram29_run0 0 0 0 8 (87908738490621) true = box27704_14_gram29_right := by decide +kernel

private def box27704_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram29_left.bind (run row27704Orientation.signs 23 0x85b285325281854154b0849050a852b3b482a0814081b45152b0b0a850a8a1b5ba32a3814281a081854182308130))).map Grid.toRows)
private def box27704_14_gram30_run0 : Option (Grid 12) := box27704_14_gram30_run0Rows.map Grid.ofRows
private theorem box27704_14_gram30_run0_eq : (box27704_14_gram29_left.bind (run row27704Orientation.signs 23 0x85b285325281854154b0849050a852b3b482a0814081b45152b0b0a850a8a1b5ba32a3814281a081854182308130)) = box27704_14_gram30_run0 := by decide +kernel

private theorem box27704_14_gram30_run : box27704_14_gram29_left.bind (run row27704Orientation.signs 23 0x85b285325281854154b0849050a852b3b482a0814081b45152b0b0a850a8a1b5ba32a3814281a081854182308130) = box27704_14_gram30_run0 :=
  box27704_14_gram30_run0_eq

def box27704_14_gram30 : Tree 12 := .close 23 0x85b285325281854154b0849050a852b3b482a0814081b45152b0b0a850a8a1b5ba32a3814281a081854182308130
private theorem box27704_14_gram30_checked : box27704_14_gram30.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram29_left = true :=
  Tree.checkToFrom_close_eq box27704_14_gram30_run (by decide +kernel)

private def box27704_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram29_right.bind (run row27704Orientation.signs 32 0xb4a5ba855493958385b2b4828532a4815281954185415341952154b0a49084904380b0a850a842a7a1b552b3b482ba32a481a3814281a0814081b451854152b08490a380a2b8b0a850a8a287a1b592839083ba3254a1a481a381a0814081874185418490918082308130))).map Grid.toRows)
private def box27704_14_gram31_run0 : Option (Grid 12) := box27704_14_gram31_run0Rows.map Grid.ofRows
private theorem box27704_14_gram31_run0_eq : (box27704_14_gram29_right.bind (run row27704Orientation.signs 32 0xb4a5ba855493958385b2b4828532a4815281954185415341952154b0a49084904380b0a850a842a7a1b552b3b482ba32a481a3814281a0814081b451854152b08490a380a2b8b0a850a8a287a1b592839083ba3254a1a481a381a0814081874185418490918082308130)) = box27704_14_gram31_run0 := by decide +kernel

private def box27704_14_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram31_run0.bind (run row27704Orientation.signs 21 0xb4a5ba855493958385b2b4828532a4815281954185415341952154b0a49084904380b0a850a842a7a1b5))).map Grid.toRows)
private def box27704_14_gram31_run32 : Option (Grid 12) := box27704_14_gram31_run32Rows.map Grid.ofRows
private theorem box27704_14_gram31_run32_eq : (box27704_14_gram31_run0.bind (run row27704Orientation.signs 21 0xb4a5ba855493958385b2b4828532a4815281954185415341952154b0a49084904380b0a850a842a7a1b5)) = box27704_14_gram31_run32 := by decide +kernel

private theorem box27704_14_gram31_run : box27704_14_gram29_right.bind (run row27704Orientation.signs 53 0xb4a5ba855493958385b2b4828532a4815281954185415341952154b0a49084904380b0a850a842a7a1b552b3b482ba32a481a3814281a0814081b451854152b08490a380a2b8b0a850a8a287a1b592839083ba3254a1a481a381a0814081874185418490918082308130) = box27704_14_gram31_run32 :=
  run_from_eq row27704Orientation.signs 32 21 0xb4a5ba855493958385b2b4828532a4815281954185415341952154b0a49084904380b0a850a842a7a1b552b3b482ba32a481a3814281a0814081b451854152b08490a380a2b8b0a850a8a287a1b592839083ba3254a1a481a381a0814081874185418490918082308130 box27704_14_gram31_run0_eq (box27704_14_gram31_run32_eq)

def box27704_14_gram31 : Tree 12 := .close 53 0xb4a5ba855493958385b2b4828532a4815281954185415341952154b0a49084904380b0a850a842a7a1b552b3b482ba32a481a3814281a0814081b451854152b08490a380a2b8b0a850a8a287a1b592839083ba3254a1a481a381a0814081874185418490918082308130
private theorem box27704_14_gram31_checked : box27704_14_gram31.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram29_right = true :=
  Tree.checkToFrom_close_eq box27704_14_gram31_run (by decide +kernel)

def box27704_14_gram29 : Tree 12 := .split 27 0xa2b8a1b5ba3254a1a481a381a2b8a1b5ba32a381a2b8a1b5ba32a381a1b5ba32b132b032a032b481a381a287a1b5b263b13282302130 0 8 (87908738490621) box27704_14_gram30 box27704_14_gram31
private theorem box27704_14_gram29_checked : box27704_14_gram29.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram28_left = true :=
  Tree.checkToFrom_split_eq box27704_14_gram29_run box27704_14_gram29_left_eq box27704_14_gram29_right_eq box27704_14_gram30_checked box27704_14_gram31_checked

private def box27704_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram28_right.bind (run row27704Orientation.signs 32 0x8421824042a7a481a281a1b5ba21a1b5a274a472a481a281ba21a1b5a274a472ba21a274a47242a7a274a472a481a28142a7a1b5a274a472ba81a481a281a1b5b132ba81b263b132428182302130))).map Grid.toRows)
private def box27704_14_gram32_run0 : Option (Grid 12) := box27704_14_gram32_run0Rows.map Grid.ofRows
private theorem box27704_14_gram32_run0_eq : (box27704_14_gram28_right.bind (run row27704Orientation.signs 32 0x8421824042a7a481a281a1b5ba21a1b5a274a472a481a281ba21a1b5a274a472ba21a274a47242a7a274a472a481a28142a7a1b5a274a472ba81a481a281a1b5b132ba81b263b132428182302130)) = box27704_14_gram32_run0 := by decide +kernel

private def box27704_14_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram32_run0.bind (run row27704Orientation.signs 7 0x8421824042a7a481a281a1b5ba21))).map Grid.toRows)
private def box27704_14_gram32_run32 : Option (Grid 12) := box27704_14_gram32_run32Rows.map Grid.ofRows
private theorem box27704_14_gram32_run32_eq : (box27704_14_gram32_run0.bind (run row27704Orientation.signs 7 0x8421824042a7a481a281a1b5ba21)) = box27704_14_gram32_run32 := by decide +kernel

private theorem box27704_14_gram32_run : box27704_14_gram28_right.bind (run row27704Orientation.signs 39 0x8421824042a7a481a281a1b5ba21a1b5a274a472a481a281ba21a1b5a274a472ba21a274a47242a7a274a472a481a28142a7a1b5a274a472ba81a481a281a1b5b132ba81b263b132428182302130) = box27704_14_gram32_run32 :=
  run_from_eq row27704Orientation.signs 32 7 0x8421824042a7a481a281a1b5ba21a1b5a274a472a481a281ba21a1b5a274a472ba21a274a47242a7a274a472a481a28142a7a1b5a274a472ba81a481a281a1b5b132ba81b263b132428182302130 box27704_14_gram32_run0_eq (box27704_14_gram32_run32_eq)

def box27704_14_gram32 : Tree 12 := .close 39 0x8421824042a7a481a281a1b5ba21a1b5a274a472a481a281ba21a1b5a274a472ba21a274a47242a7a274a472a481a28142a7a1b5a274a472ba81a481a281a1b5b132ba81b263b132428182302130
private theorem box27704_14_gram32_checked : box27704_14_gram32.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram28_right = true :=
  Tree.checkToFrom_close_eq box27704_14_gram32_run (by decide +kernel)

def box27704_14_gram28 : Tree 12 := .split 14 0x849040818490408184904081849040818490a2879083874182308130 2 3 (44692479982037) box27704_14_gram29 box27704_14_gram32
private theorem box27704_14_gram28_checked : box27704_14_gram28.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram27_left = true :=
  Tree.checkToFrom_split_eq box27704_14_gram28_run box27704_14_gram28_left_eq box27704_14_gram28_right_eq box27704_14_gram29_checked box27704_14_gram32_checked

private def box27704_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram27_right.bind (run row27704Orientation.signs 2 0x90838130))).map Grid.toRows)
private def box27704_14_gram33_run0 : Option (Grid 12) := box27704_14_gram33_run0Rows.map Grid.ofRows
private theorem box27704_14_gram33_run0_eq : (box27704_14_gram27_right.bind (run row27704Orientation.signs 2 0x90838130)) = box27704_14_gram33_run0 := by decide +kernel

private theorem box27704_14_gram33_run : box27704_14_gram27_right.bind (run row27704Orientation.signs 2 0x90838130) = box27704_14_gram33_run0 :=
  box27704_14_gram33_run0_eq

private def box27704_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram33_run0 0 0 2 3 (44692479982037) false).map Grid.toRows)
private def box27704_14_gram33_left : Option (Grid 12) := box27704_14_gram33_leftRows.map Grid.ofRows
private theorem box27704_14_gram33_left_eq : splitChild? row27704Orientation.signs box27704_14_gram33_run0 0 0 2 3 (44692479982037) false = box27704_14_gram33_left := by decide +kernel

private def box27704_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram33_run0 0 0 2 3 (44692479982037) true).map Grid.toRows)
private def box27704_14_gram33_right : Option (Grid 12) := box27704_14_gram33_rightRows.map Grid.ofRows
private theorem box27704_14_gram33_right_eq : splitChild? row27704Orientation.signs box27704_14_gram33_run0 0 0 2 3 (44692479982037) true = box27704_14_gram33_right := by decide +kernel

private def box27704_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram33_left.bind (run row27704Orientation.signs 6 0xa1b5ba81b263b13252302130))).map Grid.toRows)
private def box27704_14_gram34_run0 : Option (Grid 12) := box27704_14_gram34_run0Rows.map Grid.ofRows
private theorem box27704_14_gram34_run0_eq : (box27704_14_gram33_left.bind (run row27704Orientation.signs 6 0xa1b5ba81b263b13252302130)) = box27704_14_gram34_run0 := by decide +kernel

private theorem box27704_14_gram34_run : box27704_14_gram33_left.bind (run row27704Orientation.signs 6 0xa1b5ba81b263b13252302130) = box27704_14_gram34_run0 :=
  box27704_14_gram34_run0_eq

private def box27704_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram34_run0 0 0 0 8 (109985226354600) false).map Grid.toRows)
private def box27704_14_gram34_left : Option (Grid 12) := box27704_14_gram34_leftRows.map Grid.ofRows
private theorem box27704_14_gram34_left_eq : splitChild? row27704Orientation.signs box27704_14_gram34_run0 0 0 0 8 (109985226354600) false = box27704_14_gram34_left := by decide +kernel

private def box27704_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram34_run0 0 0 0 8 (109985226354600) true).map Grid.toRows)
private def box27704_14_gram34_right : Option (Grid 12) := box27704_14_gram34_rightRows.map Grid.ofRows
private theorem box27704_14_gram34_right_eq : splitChild? row27704Orientation.signs box27704_14_gram34_run0 0 0 0 8 (109985226354600) true = box27704_14_gram34_right := by decide +kernel

private def box27704_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram34_left.bind (run row27704Orientation.signs 32 0x21a7a2b5a1b5ba85b185718452b385b287a18541534184905490431052a7a287a1b57184ba327532503287a175a14081954195218490a380a287a1b571a452b3ba32a481a081408152b087a0a4908490a3804380732050a9b0a8a1b570949784ba3295a154a1a981a481a381a08140818490a2b8a287a1b5ba32a3814081874184909230a2b8a287a1b590837382b18271827082a0914081874195318490918082308130))).map Grid.toRows)
private def box27704_14_gram35_run0 : Option (Grid 12) := box27704_14_gram35_run0Rows.map Grid.ofRows
private theorem box27704_14_gram35_run0_eq : (box27704_14_gram34_left.bind (run row27704Orientation.signs 32 0x21a7a2b5a1b5ba85b185718452b385b287a18541534184905490431052a7a287a1b57184ba327532503287a175a14081954195218490a380a287a1b571a452b3ba32a481a081408152b087a0a4908490a3804380732050a9b0a8a1b570949784ba3295a154a1a981a481a381a08140818490a2b8a287a1b5ba32a3814081874184909230a2b8a287a1b590837382b18271827082a0914081874195318490918082308130)) = box27704_14_gram35_run0 := by decide +kernel

private def box27704_14_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram35_run0.bind (run row27704Orientation.signs 32 0x21a7a2b5a1b5ba85b185718452b385b287a18541534184905490431052a7a287a1b57184ba327532503287a175a14081954195218490a380a287a1b571a452b3ba32a481a081408152b087a0a4908490a3804380732050a9b0a8a1b570949784ba3295a1))).map Grid.toRows)
private def box27704_14_gram35_run32 : Option (Grid 12) := box27704_14_gram35_run32Rows.map Grid.ofRows
private theorem box27704_14_gram35_run32_eq : (box27704_14_gram35_run0.bind (run row27704Orientation.signs 32 0x21a7a2b5a1b5ba85b185718452b385b287a18541534184905490431052a7a287a1b57184ba327532503287a175a14081954195218490a380a287a1b571a452b3ba32a481a081408152b087a0a4908490a3804380732050a9b0a8a1b570949784ba3295a1)) = box27704_14_gram35_run32 := by decide +kernel

private def box27704_14_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram35_run32.bind (run row27704Orientation.signs 18 0x21a7a2b5a1b5ba85b185718452b385b287a18541534184905490431052a7a287a1b57184))).map Grid.toRows)
private def box27704_14_gram35_run64 : Option (Grid 12) := box27704_14_gram35_run64Rows.map Grid.ofRows
private theorem box27704_14_gram35_run64_eq : (box27704_14_gram35_run32.bind (run row27704Orientation.signs 18 0x21a7a2b5a1b5ba85b185718452b385b287a18541534184905490431052a7a287a1b57184)) = box27704_14_gram35_run64 := by decide +kernel

private theorem box27704_14_gram35_run : box27704_14_gram34_left.bind (run row27704Orientation.signs 82 0x21a7a2b5a1b5ba85b185718452b385b287a18541534184905490431052a7a287a1b57184ba327532503287a175a14081954195218490a380a287a1b571a452b3ba32a481a081408152b087a0a4908490a3804380732050a9b0a8a1b570949784ba3295a154a1a981a481a381a08140818490a2b8a287a1b5ba32a3814081874184909230a2b8a287a1b590837382b18271827082a0914081874195318490918082308130) = box27704_14_gram35_run64 :=
  run_from_eq row27704Orientation.signs 32 50 0x21a7a2b5a1b5ba85b185718452b385b287a18541534184905490431052a7a287a1b57184ba327532503287a175a14081954195218490a380a287a1b571a452b3ba32a481a081408152b087a0a4908490a3804380732050a9b0a8a1b570949784ba3295a154a1a981a481a381a08140818490a2b8a287a1b5ba32a3814081874184909230a2b8a287a1b590837382b18271827082a0914081874195318490918082308130 box27704_14_gram35_run0_eq (run_from_eq row27704Orientation.signs 32 18 0x21a7a2b5a1b5ba85b185718452b385b287a18541534184905490431052a7a287a1b57184ba327532503287a175a14081954195218490a380a287a1b571a452b3ba32a481a081408152b087a0a4908490a3804380732050a9b0a8a1b570949784ba3295a1 box27704_14_gram35_run32_eq (box27704_14_gram35_run64_eq))

def box27704_14_gram35 : Tree 12 := .close 82 0x21a7a2b5a1b5ba85b185718452b385b287a18541534184905490431052a7a287a1b57184ba327532503287a175a14081954195218490a380a287a1b571a452b3ba32a481a081408152b087a0a4908490a3804380732050a9b0a8a1b570949784ba3295a154a1a981a481a381a08140818490a2b8a287a1b5ba32a3814081874184909230a2b8a287a1b590837382b18271827082a0914081874195318490918082308130
private theorem box27704_14_gram35_checked : box27704_14_gram35.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram34_left = true :=
  Tree.checkToFrom_close_eq box27704_14_gram35_run (by decide +kernel)

private def box27704_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram34_right.bind (run row27704Orientation.signs 32 0xa1b5ba32a081a380a2b8a1b5ba32a081a380a2b8a1b5ba32a081a380a2b8a1b5ba32a081a380a2b8a287a1b5ba32a08187418490a380a2b8a287a1b57094ba32a081408187418490a380a2b8a1b5ba32a081a2b8a287a1b5ba32408187418490a380a2b8a287a081408187418490a1b59083b1827182a09140818490918082308130))).map Grid.toRows)
private def box27704_14_gram36_run0 : Option (Grid 12) := box27704_14_gram36_run0Rows.map Grid.ofRows
private theorem box27704_14_gram36_run0_eq : (box27704_14_gram34_right.bind (run row27704Orientation.signs 32 0xa1b5ba32a081a380a2b8a1b5ba32a081a380a2b8a1b5ba32a081a380a2b8a1b5ba32a081a380a2b8a287a1b5ba32a08187418490a380a2b8a287a1b57094ba32a081408187418490a380a2b8a1b5ba32a081a2b8a287a1b5ba32408187418490a380a2b8a287a081408187418490a1b59083b1827182a09140818490918082308130)) = box27704_14_gram36_run0 := by decide +kernel

private def box27704_14_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram36_run0.bind (run row27704Orientation.signs 32 0xa1b5ba32a081a380a2b8a1b5ba32a081a380a2b8a1b5ba32a081a380a2b8a1b5ba32a081a380a2b8a287a1b5ba32a08187418490a380a2b8a287a1b57094ba32a081))).map Grid.toRows)
private def box27704_14_gram36_run32 : Option (Grid 12) := box27704_14_gram36_run32Rows.map Grid.ofRows
private theorem box27704_14_gram36_run32_eq : (box27704_14_gram36_run0.bind (run row27704Orientation.signs 32 0xa1b5ba32a081a380a2b8a1b5ba32a081a380a2b8a1b5ba32a081a380a2b8a1b5ba32a081a380a2b8a287a1b5ba32a08187418490a380a2b8a287a1b57094ba32a081)) = box27704_14_gram36_run32 := by decide +kernel

private def box27704_14_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram36_run32.bind (run row27704Orientation.signs 1 0xa1b5))).map Grid.toRows)
private def box27704_14_gram36_run64 : Option (Grid 12) := box27704_14_gram36_run64Rows.map Grid.ofRows
private theorem box27704_14_gram36_run64_eq : (box27704_14_gram36_run32.bind (run row27704Orientation.signs 1 0xa1b5)) = box27704_14_gram36_run64 := by decide +kernel

private theorem box27704_14_gram36_run : box27704_14_gram34_right.bind (run row27704Orientation.signs 65 0xa1b5ba32a081a380a2b8a1b5ba32a081a380a2b8a1b5ba32a081a380a2b8a1b5ba32a081a380a2b8a287a1b5ba32a08187418490a380a2b8a287a1b57094ba32a081408187418490a380a2b8a1b5ba32a081a2b8a287a1b5ba32408187418490a380a2b8a287a081408187418490a1b59083b1827182a09140818490918082308130) = box27704_14_gram36_run64 :=
  run_from_eq row27704Orientation.signs 32 33 0xa1b5ba32a081a380a2b8a1b5ba32a081a380a2b8a1b5ba32a081a380a2b8a1b5ba32a081a380a2b8a287a1b5ba32a08187418490a380a2b8a287a1b57094ba32a081408187418490a380a2b8a1b5ba32a081a2b8a287a1b5ba32408187418490a380a2b8a287a081408187418490a1b59083b1827182a09140818490918082308130 box27704_14_gram36_run0_eq (run_from_eq row27704Orientation.signs 32 1 0xa1b5ba32a081a380a2b8a1b5ba32a081a380a2b8a1b5ba32a081a380a2b8a1b5ba32a081a380a2b8a287a1b5ba32a08187418490a380a2b8a287a1b57094ba32a081 box27704_14_gram36_run32_eq (box27704_14_gram36_run64_eq))

private def box27704_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram36_run64 0 0 2 3 (36735421120373) false).map Grid.toRows)
private def box27704_14_gram36_left : Option (Grid 12) := box27704_14_gram36_leftRows.map Grid.ofRows
private theorem box27704_14_gram36_left_eq : splitChild? row27704Orientation.signs box27704_14_gram36_run64 0 0 2 3 (36735421120373) false = box27704_14_gram36_left := by decide +kernel

private def box27704_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram36_run64 0 0 2 3 (36735421120373) true).map Grid.toRows)
private def box27704_14_gram36_right : Option (Grid 12) := box27704_14_gram36_rightRows.map Grid.ofRows
private theorem box27704_14_gram36_right_eq : splitChild? row27704Orientation.signs box27704_14_gram36_run64 0 0 2 3 (36735421120373) true = box27704_14_gram36_right := by decide +kernel

private def box27704_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram36_left.bind (run row27704Orientation.signs 18 0x52a7a287a2b552b37563b382ba32763252b665b3b2637692b38273829230823052307320))).map Grid.toRows)
private def box27704_14_gram37_run0 : Option (Grid 12) := box27704_14_gram37_run0Rows.map Grid.ofRows
private theorem box27704_14_gram37_run0_eq : (box27704_14_gram36_left.bind (run row27704Orientation.signs 18 0x52a7a287a2b552b37563b382ba32763252b665b3b2637692b38273829230823052307320)) = box27704_14_gram37_run0 := by decide +kernel

private theorem box27704_14_gram37_run : box27704_14_gram36_left.bind (run row27704Orientation.signs 18 0x52a7a287a2b552b37563b382ba32763252b665b3b2637692b38273829230823052307320) = box27704_14_gram37_run0 :=
  box27704_14_gram37_run0_eq

def box27704_14_gram37 : Tree 12 := .close 18 0x52a7a287a2b552b37563b382ba32763252b665b3b2637692b38273829230823052307320
private theorem box27704_14_gram37_checked : box27704_14_gram37.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram36_left = true :=
  Tree.checkToFrom_close_eq box27704_14_gram37_run (by decide +kernel)

private def box27704_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram36_right.bind (run row27704Orientation.signs 19 0xa742a481a28142818241824042a7a1b5a274b182a472ba32b132a481a2814281a38082302130))).map Grid.toRows)
private def box27704_14_gram38_run0 : Option (Grid 12) := box27704_14_gram38_run0Rows.map Grid.ofRows
private theorem box27704_14_gram38_run0_eq : (box27704_14_gram36_right.bind (run row27704Orientation.signs 19 0xa742a481a28142818241824042a7a1b5a274b182a472ba32b132a481a2814281a38082302130)) = box27704_14_gram38_run0 := by decide +kernel

private theorem box27704_14_gram38_run : box27704_14_gram36_right.bind (run row27704Orientation.signs 19 0xa742a481a28142818241824042a7a1b5a274b182a472ba32b132a481a2814281a38082302130) = box27704_14_gram38_run0 :=
  box27704_14_gram38_run0_eq

def box27704_14_gram38 : Tree 12 := .close 19 0xa742a481a28142818241824042a7a1b5a274b182a472ba32b132a481a2814281a38082302130
private theorem box27704_14_gram38_checked : box27704_14_gram38.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram36_right = true :=
  Tree.checkToFrom_close_eq box27704_14_gram38_run (by decide +kernel)

def box27704_14_gram36 : Tree 12 := .split 65 0xa1b5ba32a081a380a2b8a1b5ba32a081a380a2b8a1b5ba32a081a380a2b8a1b5ba32a081a380a2b8a287a1b5ba32a08187418490a380a2b8a287a1b57094ba32a081408187418490a380a2b8a1b5ba32a081a2b8a287a1b5ba32408187418490a380a2b8a287a081408187418490a1b59083b1827182a09140818490918082308130 2 3 (36735421120373) box27704_14_gram37 box27704_14_gram38
private theorem box27704_14_gram36_checked : box27704_14_gram36.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram34_right = true :=
  Tree.checkToFrom_split_eq box27704_14_gram36_run box27704_14_gram36_left_eq box27704_14_gram36_right_eq box27704_14_gram37_checked box27704_14_gram38_checked

def box27704_14_gram34 : Tree 12 := .split 6 0xa1b5ba81b263b13252302130 0 8 (109985226354600) box27704_14_gram35 box27704_14_gram36
private theorem box27704_14_gram34_checked : box27704_14_gram34.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram33_left = true :=
  Tree.checkToFrom_split_eq box27704_14_gram34_run box27704_14_gram34_left_eq box27704_14_gram34_right_eq box27704_14_gram35_checked box27704_14_gram36_checked

private def box27704_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram33_right.bind (run row27704Orientation.signs 32 0x42a7a481a281a1b5ba32a274a382a472a481a28142a7a1b5a274a472ba32a481a281a1b5a382ba32a274a382a472a274a472a274a47242a7a274a472a481a28142a7a1b5ba81a481a281a1b5b132ba81b263b132428182302130))).map Grid.toRows)
private def box27704_14_gram39_run0 : Option (Grid 12) := box27704_14_gram39_run0Rows.map Grid.ofRows
private theorem box27704_14_gram39_run0_eq : (box27704_14_gram33_right.bind (run row27704Orientation.signs 32 0x42a7a481a281a1b5ba32a274a382a472a481a28142a7a1b5a274a472ba32a481a281a1b5a382ba32a274a382a472a274a472a274a47242a7a274a472a481a28142a7a1b5ba81a481a281a1b5b132ba81b263b132428182302130)) = box27704_14_gram39_run0 := by decide +kernel

private def box27704_14_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram39_run0.bind (run row27704Orientation.signs 13 0x42a7a481a281a1b5ba32a274a382a472a481a28142a7a1b5a274))).map Grid.toRows)
private def box27704_14_gram39_run32 : Option (Grid 12) := box27704_14_gram39_run32Rows.map Grid.ofRows
private theorem box27704_14_gram39_run32_eq : (box27704_14_gram39_run0.bind (run row27704Orientation.signs 13 0x42a7a481a281a1b5ba32a274a382a472a481a28142a7a1b5a274)) = box27704_14_gram39_run32 := by decide +kernel

private theorem box27704_14_gram39_run : box27704_14_gram33_right.bind (run row27704Orientation.signs 45 0x42a7a481a281a1b5ba32a274a382a472a481a28142a7a1b5a274a472ba32a481a281a1b5a382ba32a274a382a472a274a472a274a47242a7a274a472a481a28142a7a1b5ba81a481a281a1b5b132ba81b263b132428182302130) = box27704_14_gram39_run32 :=
  run_from_eq row27704Orientation.signs 32 13 0x42a7a481a281a1b5ba32a274a382a472a481a28142a7a1b5a274a472ba32a481a281a1b5a382ba32a274a382a472a274a472a274a47242a7a274a472a481a28142a7a1b5ba81a481a281a1b5b132ba81b263b132428182302130 box27704_14_gram39_run0_eq (box27704_14_gram39_run32_eq)

private def box27704_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram39_run32 0 0 0 8 (109985226354600) false).map Grid.toRows)
private def box27704_14_gram39_left : Option (Grid 12) := box27704_14_gram39_leftRows.map Grid.ofRows
private theorem box27704_14_gram39_left_eq : splitChild? row27704Orientation.signs box27704_14_gram39_run32 0 0 0 8 (109985226354600) false = box27704_14_gram39_left := by decide +kernel

private def box27704_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram39_run32 0 0 0 8 (109985226354600) true).map Grid.toRows)
private def box27704_14_gram39_right : Option (Grid 12) := box27704_14_gram39_rightRows.map Grid.ofRows
private theorem box27704_14_gram39_right_eq : splitChild? row27704Orientation.signs box27704_14_gram39_run32 0 0 0 8 (109985226354600) true = box27704_14_gram39_right := by decide +kernel

private def box27704_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram39_left.bind (run row27704Orientation.signs 2 0x84218240))).map Grid.toRows)
private def box27704_14_gram40_run0 : Option (Grid 12) := box27704_14_gram40_run0Rows.map Grid.ofRows
private theorem box27704_14_gram40_run0_eq : (box27704_14_gram39_left.bind (run row27704Orientation.signs 2 0x84218240)) = box27704_14_gram40_run0 := by decide +kernel

private theorem box27704_14_gram40_run : box27704_14_gram39_left.bind (run row27704Orientation.signs 2 0x84218240) = box27704_14_gram40_run0 :=
  box27704_14_gram40_run0_eq

def box27704_14_gram40 : Tree 12 := .close 2 0x84218240
private theorem box27704_14_gram40_checked : box27704_14_gram40.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram39_left = true :=
  Tree.checkToFrom_close_eq box27704_14_gram40_run (by decide +kernel)

private def box27704_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram39_right.bind (run row27704Orientation.signs 2 0x84218240))).map Grid.toRows)
private def box27704_14_gram41_run0 : Option (Grid 12) := box27704_14_gram41_run0Rows.map Grid.ofRows
private theorem box27704_14_gram41_run0_eq : (box27704_14_gram39_right.bind (run row27704Orientation.signs 2 0x84218240)) = box27704_14_gram41_run0 := by decide +kernel

private theorem box27704_14_gram41_run : box27704_14_gram39_right.bind (run row27704Orientation.signs 2 0x84218240) = box27704_14_gram41_run0 :=
  box27704_14_gram41_run0_eq

def box27704_14_gram41 : Tree 12 := .close 2 0x84218240
private theorem box27704_14_gram41_checked : box27704_14_gram41.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram39_right = true :=
  Tree.checkToFrom_close_eq box27704_14_gram41_run (by decide +kernel)

def box27704_14_gram39 : Tree 12 := .split 45 0x42a7a481a281a1b5ba32a274a382a472a481a28142a7a1b5a274a472ba32a481a281a1b5a382ba32a274a382a472a274a472a274a47242a7a274a472a481a28142a7a1b5ba81a481a281a1b5b132ba81b263b132428182302130 0 8 (109985226354600) box27704_14_gram40 box27704_14_gram41
private theorem box27704_14_gram39_checked : box27704_14_gram39.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram33_right = true :=
  Tree.checkToFrom_split_eq box27704_14_gram39_run box27704_14_gram39_left_eq box27704_14_gram39_right_eq box27704_14_gram40_checked box27704_14_gram41_checked

def box27704_14_gram33 : Tree 12 := .split 2 0x90838130 2 3 (44692479982037) box27704_14_gram34 box27704_14_gram39
private theorem box27704_14_gram33_checked : box27704_14_gram33.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram27_right = true :=
  Tree.checkToFrom_split_eq box27704_14_gram33_run box27704_14_gram33_left_eq box27704_14_gram33_right_eq box27704_14_gram34_checked box27704_14_gram39_checked

def box27704_14_gram27 : Tree 12 := .split 1 0xb263 0 8 (98946982422611) box27704_14_gram28 box27704_14_gram33
theorem box27704_14_gram27_checked : box27704_14_gram27.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram26_left = true :=
  Tree.checkToFrom_split_eq box27704_14_gram27_run box27704_14_gram27_left_eq box27704_14_gram27_right_eq box27704_14_gram28_checked box27704_14_gram33_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
