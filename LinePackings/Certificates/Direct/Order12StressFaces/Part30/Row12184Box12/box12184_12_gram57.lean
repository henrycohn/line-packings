module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box12.Bounds

/-! # Gram checks for row 12184 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12184_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram43_right.bind (run row12184Orientation.signs 1 0x6075))).map Grid.toRows)
private def box12184_12_gram57_run0 : Option (Grid 12) := box12184_12_gram57_run0Rows.map Grid.ofRows
private theorem box12184_12_gram57_run0_eq : (box12184_12_gram43_right.bind (run row12184Orientation.signs 1 0x6075)) = box12184_12_gram57_run0 := by decide +kernel

private theorem box12184_12_gram57_run : box12184_12_gram43_right.bind (run row12184Orientation.signs 1 0x6075) = box12184_12_gram57_run0 :=
  box12184_12_gram57_run0_eq

private def box12184_12_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram57_run0 0 0 0 5 (140339654262071) false).map Grid.toRows)
private def box12184_12_gram57_left : Option (Grid 12) := box12184_12_gram57_leftRows.map Grid.ofRows
private theorem box12184_12_gram57_left_eq : splitChild? row12184Orientation.signs box12184_12_gram57_run0 0 0 0 5 (140339654262071) false = box12184_12_gram57_left := by decide +kernel

private def box12184_12_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram57_run0 0 0 0 5 (140339654262071) true).map Grid.toRows)
private def box12184_12_gram57_right : Option (Grid 12) := box12184_12_gram57_rightRows.map Grid.ofRows
private theorem box12184_12_gram57_right_eq : splitChild? row12184Orientation.signs box12184_12_gram57_run0 0 0 0 5 (140339654262071) true = box12184_12_gram57_right := by decide +kernel

private def box12184_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram57_left.bind (run row12184Orientation.signs 20 0xa25332a0532053b7b3a56375a25332a05320a25365b232a05320a25332a0a253532032a0a250a075))).map Grid.toRows)
private def box12184_12_gram58_run0 : Option (Grid 12) := box12184_12_gram58_run0Rows.map Grid.ofRows
private theorem box12184_12_gram58_run0_eq : (box12184_12_gram57_left.bind (run row12184Orientation.signs 20 0xa25332a0532053b7b3a56375a25332a05320a25365b232a05320a25332a0a253532032a0a250a075)) = box12184_12_gram58_run0 := by decide +kernel

private theorem box12184_12_gram58_run : box12184_12_gram57_left.bind (run row12184Orientation.signs 20 0xa25332a0532053b7b3a56375a25332a05320a25365b232a05320a25332a0a253532032a0a250a075) = box12184_12_gram58_run0 :=
  box12184_12_gram58_run0_eq

private def box12184_12_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram58_run0 0 0 0 7 (186348308375781) false).map Grid.toRows)
private def box12184_12_gram58_left : Option (Grid 12) := box12184_12_gram58_leftRows.map Grid.ofRows
private theorem box12184_12_gram58_left_eq : splitChild? row12184Orientation.signs box12184_12_gram58_run0 0 0 0 7 (186348308375781) false = box12184_12_gram58_left := by decide +kernel

private def box12184_12_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram58_run0 0 0 0 7 (186348308375781) true).map Grid.toRows)
private def box12184_12_gram58_right : Option (Grid 12) := box12184_12_gram58_rightRows.map Grid.ofRows
private theorem box12184_12_gram58_right_eq : splitChild? row12184Orientation.signs box12184_12_gram58_run0 0 0 0 7 (186348308375781) true = box12184_12_gram58_right := by decide +kernel

private def box12184_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram58_left.bind (run row12184Orientation.signs 32 0x54304310409890b6b986b0756075507360539062653240b186b0b4a084a054a043a032a086b9b6a792b6b986a6756375a075607580a3b173b073a253a0536053653240b140a1a8b086b032a05370b17086b9a3b7b9a7b6a797a6a675b3756375b175b075607580a3b173b0735073a653a253a0536053653232a0537051305120a3b7b0a5b3756375a0755073a253653232a063705370517071302130))).map Grid.toRows)
private def box12184_12_gram59_run0 : Option (Grid 12) := box12184_12_gram59_run0Rows.map Grid.ofRows
private theorem box12184_12_gram59_run0_eq : (box12184_12_gram58_left.bind (run row12184Orientation.signs 32 0x54304310409890b6b986b0756075507360539062653240b186b0b4a084a054a043a032a086b9b6a792b6b986a6756375a075607580a3b173b073a253a0536053653240b140a1a8b086b032a05370b17086b9a3b7b9a7b6a797a6a675b3756375b175b075607580a3b173b0735073a653a253a0536053653232a0537051305120a3b7b0a5b3756375a0755073a253653232a063705370517071302130)) = box12184_12_gram59_run0 := by decide +kernel

private def box12184_12_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram59_run0.bind (run row12184Orientation.signs 32 0x54304310409890b6b986b0756075507360539062653240b186b0b4a084a054a043a032a086b9b6a792b6b986a6756375a075607580a3b173b073a253a0536053653240b140a1a8b086b032a05370b17086b9a3b7b9a7b6a797a6a675))).map Grid.toRows)
private def box12184_12_gram59_run32 : Option (Grid 12) := box12184_12_gram59_run32Rows.map Grid.ofRows
private theorem box12184_12_gram59_run32_eq : (box12184_12_gram59_run0.bind (run row12184Orientation.signs 32 0x54304310409890b6b986b0756075507360539062653240b186b0b4a084a054a043a032a086b9b6a792b6b986a6756375a075607580a3b173b073a253a0536053653240b140a1a8b086b032a05370b17086b9a3b7b9a7b6a797a6a675)) = box12184_12_gram59_run32 := by decide +kernel

private def box12184_12_gram59_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram59_run32.bind (run row12184Orientation.signs 14 0x54304310409890b6b986b0756075507360539062653240b186b0b4a0))).map Grid.toRows)
private def box12184_12_gram59_run64 : Option (Grid 12) := box12184_12_gram59_run64Rows.map Grid.ofRows
private theorem box12184_12_gram59_run64_eq : (box12184_12_gram59_run32.bind (run row12184Orientation.signs 14 0x54304310409890b6b986b0756075507360539062653240b186b0b4a0)) = box12184_12_gram59_run64 := by decide +kernel

private theorem box12184_12_gram59_run : box12184_12_gram58_left.bind (run row12184Orientation.signs 78 0x54304310409890b6b986b0756075507360539062653240b186b0b4a084a054a043a032a086b9b6a792b6b986a6756375a075607580a3b173b073a253a0536053653240b140a1a8b086b032a05370b17086b9a3b7b9a7b6a797a6a675b3756375b175b075607580a3b173b0735073a653a253a0536053653232a0537051305120a3b7b0a5b3756375a0755073a253653232a063705370517071302130) = box12184_12_gram59_run64 :=
  run_from_eq row12184Orientation.signs 32 46 0x54304310409890b6b986b0756075507360539062653240b186b0b4a084a054a043a032a086b9b6a792b6b986a6756375a075607580a3b173b073a253a0536053653240b140a1a8b086b032a05370b17086b9a3b7b9a7b6a797a6a675b3756375b175b075607580a3b173b0735073a653a253a0536053653232a0537051305120a3b7b0a5b3756375a0755073a253653232a063705370517071302130 box12184_12_gram59_run0_eq (run_from_eq row12184Orientation.signs 32 14 0x54304310409890b6b986b0756075507360539062653240b186b0b4a084a054a043a032a086b9b6a792b6b986a6756375a075607580a3b173b073a253a0536053653240b140a1a8b086b032a05370b17086b9a3b7b9a7b6a797a6a675 box12184_12_gram59_run32_eq (box12184_12_gram59_run64_eq))

def box12184_12_gram59 : Tree 12 := .close 78 0x54304310409890b6b986b0756075507360539062653240b186b0b4a084a054a043a032a086b9b6a792b6b986a6756375a075607580a3b173b073a253a0536053653240b140a1a8b086b032a05370b17086b9a3b7b9a7b6a797a6a675b3756375b175b075607580a3b173b0735073a653a253a0536053653232a0537051305120a3b7b0a5b3756375a0755073a253653232a063705370517071302130
private theorem box12184_12_gram59_checked : box12184_12_gram59.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram58_left = true :=
  Tree.checkToFrom_close_eq box12184_12_gram59_run (by decide +kernel)

private def box12184_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram58_right.bind (run row12184Orientation.signs 32 0x86b92130a3b7b6a7b986a675b375637580a3b073a253653286b032a05320a3b7b6a7a675b3756375a253653232a05320b173b073a25332a05320a3b7b3756375b17580a3a253653232a063505320a253a632653240a132a063705130a3b7b375a0756075a253517071305320))).map Grid.toRows)
private def box12184_12_gram60_run0 : Option (Grid 12) := box12184_12_gram60_run0Rows.map Grid.ofRows
private theorem box12184_12_gram60_run0_eq : (box12184_12_gram58_right.bind (run row12184Orientation.signs 32 0x86b92130a3b7b6a7b986a675b375637580a3b073a253653286b032a05320a3b7b6a7a675b3756375a253653232a05320b173b073a25332a05320a3b7b3756375b17580a3a253653232a063505320a253a632653240a132a063705130a3b7b375a0756075a253517071305320)) = box12184_12_gram60_run0 := by decide +kernel

private def box12184_12_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram60_run0.bind (run row12184Orientation.signs 22 0x86b92130a3b7b6a7b986a675b375637580a3b073a253653286b032a05320a3b7b6a7a675b3756375a2536532))).map Grid.toRows)
private def box12184_12_gram60_run32 : Option (Grid 12) := box12184_12_gram60_run32Rows.map Grid.ofRows
private theorem box12184_12_gram60_run32_eq : (box12184_12_gram60_run0.bind (run row12184Orientation.signs 22 0x86b92130a3b7b6a7b986a675b375637580a3b073a253653286b032a05320a3b7b6a7a675b3756375a2536532)) = box12184_12_gram60_run32 := by decide +kernel

private theorem box12184_12_gram60_run : box12184_12_gram58_right.bind (run row12184Orientation.signs 54 0x86b92130a3b7b6a7b986a675b375637580a3b073a253653286b032a05320a3b7b6a7a675b3756375a253653232a05320b173b073a25332a05320a3b7b3756375b17580a3a253653232a063505320a253a632653240a132a063705130a3b7b375a0756075a253517071305320) = box12184_12_gram60_run32 :=
  run_from_eq row12184Orientation.signs 32 22 0x86b92130a3b7b6a7b986a675b375637580a3b073a253653286b032a05320a3b7b6a7a675b3756375a253653232a05320b173b073a25332a05320a3b7b3756375b17580a3a253653232a063505320a253a632653240a132a063705130a3b7b375a0756075a253517071305320 box12184_12_gram60_run0_eq (box12184_12_gram60_run32_eq)

private def box12184_12_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram60_run32 0 0 0 5 (128964504984310) false).map Grid.toRows)
private def box12184_12_gram60_left : Option (Grid 12) := box12184_12_gram60_leftRows.map Grid.ofRows
private theorem box12184_12_gram60_left_eq : splitChild? row12184Orientation.signs box12184_12_gram60_run32 0 0 0 5 (128964504984310) false = box12184_12_gram60_left := by decide +kernel

private def box12184_12_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram60_run32 0 0 0 5 (128964504984310) true).map Grid.toRows)
private def box12184_12_gram60_right : Option (Grid 12) := box12184_12_gram60_rightRows.map Grid.ofRows
private theorem box12184_12_gram60_right_eq : splitChild? row12184Orientation.signs box12184_12_gram60_run32 0 0 0 5 (128964504984310) true = box12184_12_gram60_right := by decide +kernel

private def box12184_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram60_left.bind (run row12184Orientation.signs 32 0x43104398409890b6b0a5936580a3b073a053405184a054a0b980a3b7b6a795b654b690b6a675b375637590a480a34051a8b054a0b980a980532051203210649880a3b0736053906265324051a8b086b084a054a0213053205120321086b992b8a3b7b6a754b6b986b2a5a675b375637582a380a3b073a2536053653264b140b1a8b086b02130532061203210a3b7b0a5b3756375b1756175a0752150513053205120))).map Grid.toRows)
private def box12184_12_gram61_run0 : Option (Grid 12) := box12184_12_gram61_run0Rows.map Grid.ofRows
private theorem box12184_12_gram61_run0_eq : (box12184_12_gram60_left.bind (run row12184Orientation.signs 32 0x43104398409890b6b0a5936580a3b073a053405184a054a0b980a3b7b6a795b654b690b6a675b375637590a480a34051a8b054a0b980a980532051203210649880a3b0736053906265324051a8b086b084a054a0213053205120321086b992b8a3b7b6a754b6b986b2a5a675b375637582a380a3b073a2536053653264b140b1a8b086b02130532061203210a3b7b0a5b3756375b1756175a0752150513053205120)) = box12184_12_gram61_run0 := by decide +kernel

private def box12184_12_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram61_run0.bind (run row12184Orientation.signs 32 0x43104398409890b6b0a5936580a3b073a053405184a054a0b980a3b7b6a795b654b690b6a675b375637590a480a34051a8b054a0b980a980532051203210649880a3b0736053906265324051a8b086b084a054a0213053205120321086b992b8a3b7))).map Grid.toRows)
private def box12184_12_gram61_run32 : Option (Grid 12) := box12184_12_gram61_run32Rows.map Grid.ofRows
private theorem box12184_12_gram61_run32_eq : (box12184_12_gram61_run0.bind (run row12184Orientation.signs 32 0x43104398409890b6b0a5936580a3b073a053405184a054a0b980a3b7b6a795b654b690b6a675b375637590a480a34051a8b054a0b980a980532051203210649880a3b0736053906265324051a8b086b084a054a0213053205120321086b992b8a3b7)) = box12184_12_gram61_run32 := by decide +kernel

private def box12184_12_gram61_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram61_run32.bind (run row12184Orientation.signs 17 0x43104398409890b6b0a5936580a3b073a053405184a054a0b980a3b7b6a795b654b6))).map Grid.toRows)
private def box12184_12_gram61_run64 : Option (Grid 12) := box12184_12_gram61_run64Rows.map Grid.ofRows
private theorem box12184_12_gram61_run64_eq : (box12184_12_gram61_run32.bind (run row12184Orientation.signs 17 0x43104398409890b6b0a5936580a3b073a053405184a054a0b980a3b7b6a795b654b6)) = box12184_12_gram61_run64 := by decide +kernel

private theorem box12184_12_gram61_run : box12184_12_gram60_left.bind (run row12184Orientation.signs 81 0x43104398409890b6b0a5936580a3b073a053405184a054a0b980a3b7b6a795b654b690b6a675b375637590a480a34051a8b054a0b980a980532051203210649880a3b0736053906265324051a8b086b084a054a0213053205120321086b992b8a3b7b6a754b6b986b2a5a675b375637582a380a3b073a2536053653264b140b1a8b086b02130532061203210a3b7b0a5b3756375b1756175a0752150513053205120) = box12184_12_gram61_run64 :=
  run_from_eq row12184Orientation.signs 32 49 0x43104398409890b6b0a5936580a3b073a053405184a054a0b980a3b7b6a795b654b690b6a675b375637590a480a34051a8b054a0b980a980532051203210649880a3b0736053906265324051a8b086b084a054a0213053205120321086b992b8a3b7b6a754b6b986b2a5a675b375637582a380a3b073a2536053653264b140b1a8b086b02130532061203210a3b7b0a5b3756375b1756175a0752150513053205120 box12184_12_gram61_run0_eq (run_from_eq row12184Orientation.signs 32 17 0x43104398409890b6b0a5936580a3b073a053405184a054a0b980a3b7b6a795b654b690b6a675b375637590a480a34051a8b054a0b980a980532051203210649880a3b0736053906265324051a8b086b084a054a0213053205120321086b992b8a3b7 box12184_12_gram61_run32_eq (box12184_12_gram61_run64_eq))

def box12184_12_gram61 : Tree 12 := .close 81 0x43104398409890b6b0a5936580a3b073a053405184a054a0b980a3b7b6a795b654b690b6a675b375637590a480a34051a8b054a0b980a980532051203210649880a3b0736053906265324051a8b086b084a054a0213053205120321086b992b8a3b7b6a754b6b986b2a5a675b375637582a380a3b073a2536053653264b140b1a8b086b02130532061203210a3b7b0a5b3756375b1756175a0752150513053205120
private theorem box12184_12_gram61_checked : box12184_12_gram61.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram60_left = true :=
  Tree.checkToFrom_close_eq box12184_12_gram61_run (by decide +kernel)

private def box12184_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram60_right.bind (run row12184Orientation.signs 32 0x4210409821b690b6b196b986b2a5b16591a461a48694a25364b186b0b4a084a042a0a9806150a13051206498a3b7b6a790b68496b986a675b37561a480a39062653264b14031a8b086b0b4a084a053a043a032a06150a13021305120431086b992b8a3b7b6a7b986b2a5a675b375637582a380a3a253653240b1a8b086b053a032a06130213086b9a3b7b6a7b986b0a5a675b3756375b1756175b075a075607580a3a253a0526052653286b032a0513053205120))).map Grid.toRows)
private def box12184_12_gram62_run0 : Option (Grid 12) := box12184_12_gram62_run0Rows.map Grid.ofRows
private theorem box12184_12_gram62_run0_eq : (box12184_12_gram60_right.bind (run row12184Orientation.signs 32 0x4210409821b690b6b196b986b2a5b16591a461a48694a25364b186b0b4a084a042a0a9806150a13051206498a3b7b6a790b68496b986a675b37561a480a39062653264b14031a8b086b0b4a084a053a043a032a06150a13021305120431086b992b8a3b7b6a7b986b2a5a675b375637582a380a3a253653240b1a8b086b053a032a06130213086b9a3b7b6a7b986b0a5a675b3756375b1756175b075a075607580a3a253a0526052653286b032a0513053205120)) = box12184_12_gram62_run0 := by decide +kernel

private def box12184_12_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram62_run0.bind (run row12184Orientation.signs 32 0x4210409821b690b6b196b986b2a5b16591a461a48694a25364b186b0b4a084a042a0a9806150a13051206498a3b7b6a790b68496b986a675b37561a480a39062653264b14031a8b086b0b4a084a053a043a032a06150a13021305120431086b992b8a3b7b6a7b986b2a5a675b375637582a380a3))).map Grid.toRows)
private def box12184_12_gram62_run32 : Option (Grid 12) := box12184_12_gram62_run32Rows.map Grid.ofRows
private theorem box12184_12_gram62_run32_eq : (box12184_12_gram62_run0.bind (run row12184Orientation.signs 32 0x4210409821b690b6b196b986b2a5b16591a461a48694a25364b186b0b4a084a042a0a9806150a13051206498a3b7b6a790b68496b986a675b37561a480a39062653264b14031a8b086b0b4a084a053a043a032a06150a13021305120431086b992b8a3b7b6a7b986b2a5a675b375637582a380a3)) = box12184_12_gram62_run32 := by decide +kernel

private def box12184_12_gram62_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram62_run32.bind (run row12184Orientation.signs 26 0x4210409821b690b6b196b986b2a5b16591a461a48694a25364b186b0b4a084a042a0a9806150a13051206498a3b7b6a790b68496))).map Grid.toRows)
private def box12184_12_gram62_run64 : Option (Grid 12) := box12184_12_gram62_run64Rows.map Grid.ofRows
private theorem box12184_12_gram62_run64_eq : (box12184_12_gram62_run32.bind (run row12184Orientation.signs 26 0x4210409821b690b6b196b986b2a5b16591a461a48694a25364b186b0b4a084a042a0a9806150a13051206498a3b7b6a790b68496)) = box12184_12_gram62_run64 := by decide +kernel

private theorem box12184_12_gram62_run : box12184_12_gram60_right.bind (run row12184Orientation.signs 90 0x4210409821b690b6b196b986b2a5b16591a461a48694a25364b186b0b4a084a042a0a9806150a13051206498a3b7b6a790b68496b986a675b37561a480a39062653264b14031a8b086b0b4a084a053a043a032a06150a13021305120431086b992b8a3b7b6a7b986b2a5a675b375637582a380a3a253653240b1a8b086b053a032a06130213086b9a3b7b6a7b986b0a5a675b3756375b1756175b075a075607580a3a253a0526052653286b032a0513053205120) = box12184_12_gram62_run64 :=
  run_from_eq row12184Orientation.signs 32 58 0x4210409821b690b6b196b986b2a5b16591a461a48694a25364b186b0b4a084a042a0a9806150a13051206498a3b7b6a790b68496b986a675b37561a480a39062653264b14031a8b086b0b4a084a053a043a032a06150a13021305120431086b992b8a3b7b6a7b986b2a5a675b375637582a380a3a253653240b1a8b086b053a032a06130213086b9a3b7b6a7b986b0a5a675b3756375b1756175b075a075607580a3a253a0526052653286b032a0513053205120 box12184_12_gram62_run0_eq (run_from_eq row12184Orientation.signs 32 26 0x4210409821b690b6b196b986b2a5b16591a461a48694a25364b186b0b4a084a042a0a9806150a13051206498a3b7b6a790b68496b986a675b37561a480a39062653264b14031a8b086b0b4a084a053a043a032a06150a13021305120431086b992b8a3b7b6a7b986b2a5a675b375637582a380a3 box12184_12_gram62_run32_eq (box12184_12_gram62_run64_eq))

def box12184_12_gram62 : Tree 12 := .close 90 0x4210409821b690b6b196b986b2a5b16591a461a48694a25364b186b0b4a084a042a0a9806150a13051206498a3b7b6a790b68496b986a675b37561a480a39062653264b14031a8b086b0b4a084a053a043a032a06150a13021305120431086b992b8a3b7b6a7b986b2a5a675b375637582a380a3a253653240b1a8b086b053a032a06130213086b9a3b7b6a7b986b0a5a675b3756375b1756175b075a075607580a3a253a0526052653286b032a0513053205120
private theorem box12184_12_gram62_checked : box12184_12_gram62.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram60_right = true :=
  Tree.checkToFrom_close_eq box12184_12_gram62_run (by decide +kernel)

def box12184_12_gram60 : Tree 12 := .split 54 0x86b92130a3b7b6a7b986a675b375637580a3b073a253653286b032a05320a3b7b6a7a675b3756375a253653232a05320b173b073a25332a05320a3b7b3756375b17580a3a253653232a063505320a253a632653240a132a063705130a3b7b375a0756075a253517071305320 0 5 (128964504984310) box12184_12_gram61 box12184_12_gram62
private theorem box12184_12_gram60_checked : box12184_12_gram60.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram58_right = true :=
  Tree.checkToFrom_split_eq box12184_12_gram60_run box12184_12_gram60_left_eq box12184_12_gram60_right_eq box12184_12_gram61_checked box12184_12_gram62_checked

def box12184_12_gram58 : Tree 12 := .split 20 0xa25332a0532053b7b3a56375a25332a05320a25365b232a05320a25332a0a253532032a0a250a075 0 7 (186348308375781) box12184_12_gram59 box12184_12_gram60
private theorem box12184_12_gram58_checked : box12184_12_gram58.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram57_left = true :=
  Tree.checkToFrom_split_eq box12184_12_gram58_run box12184_12_gram58_left_eq box12184_12_gram58_right_eq box12184_12_gram59_checked box12184_12_gram60_checked

private def box12184_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram57_right.bind (run row12184Orientation.signs 13 0x53b7b3a2b2a5a25353a032a0a2505310a0756075a05260525170))).map Grid.toRows)
private def box12184_12_gram63_run0 : Option (Grid 12) := box12184_12_gram63_run0Rows.map Grid.ofRows
private theorem box12184_12_gram63_run0_eq : (box12184_12_gram57_right.bind (run row12184Orientation.signs 13 0x53b7b3a2b2a5a25353a032a0a2505310a0756075a05260525170)) = box12184_12_gram63_run0 := by decide +kernel

private theorem box12184_12_gram63_run : box12184_12_gram57_right.bind (run row12184Orientation.signs 13 0x53b7b3a2b2a5a25353a032a0a2505310a0756075a05260525170) = box12184_12_gram63_run0 :=
  box12184_12_gram63_run0_eq

private def box12184_12_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram63_run0 0 0 0 7 (186348308375781) false).map Grid.toRows)
private def box12184_12_gram63_left : Option (Grid 12) := box12184_12_gram63_leftRows.map Grid.ofRows
private theorem box12184_12_gram63_left_eq : splitChild? row12184Orientation.signs box12184_12_gram63_run0 0 0 0 7 (186348308375781) false = box12184_12_gram63_left := by decide +kernel

private def box12184_12_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram63_run0 0 0 0 7 (186348308375781) true).map Grid.toRows)
private def box12184_12_gram63_right : Option (Grid 12) := box12184_12_gram63_rightRows.map Grid.ofRows
private theorem box12184_12_gram63_right_eq : splitChild? row12184Orientation.signs box12184_12_gram63_run0 0 0 0 7 (186348308375781) true = box12184_12_gram63_right := by decide +kernel

private def box12184_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram63_left.bind (run row12184Orientation.signs 5 0xa6b56532637051707130))).map Grid.toRows)
private def box12184_12_gram64_run0 : Option (Grid 12) := box12184_12_gram64_run0Rows.map Grid.ofRows
private theorem box12184_12_gram64_run0_eq : (box12184_12_gram63_left.bind (run row12184Orientation.signs 5 0xa6b56532637051707130)) = box12184_12_gram64_run0 := by decide +kernel

private theorem box12184_12_gram64_run : box12184_12_gram63_left.bind (run row12184Orientation.signs 5 0xa6b56532637051707130) = box12184_12_gram64_run0 :=
  box12184_12_gram64_run0_eq

private def box12184_12_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram64_run0 0 0 0 5 (151714803539832) false).map Grid.toRows)
private def box12184_12_gram64_left : Option (Grid 12) := box12184_12_gram64_leftRows.map Grid.ofRows
private theorem box12184_12_gram64_left_eq : splitChild? row12184Orientation.signs box12184_12_gram64_run0 0 0 0 5 (151714803539832) false = box12184_12_gram64_left := by decide +kernel

private def box12184_12_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram64_run0 0 0 0 5 (151714803539832) true).map Grid.toRows)
private def box12184_12_gram64_right : Option (Grid 12) := box12184_12_gram64_rightRows.map Grid.ofRows
private theorem box12184_12_gram64_right_eq : splitChild? row12184Orientation.signs box12184_12_gram64_run0 0 0 0 5 (151714803539832) true = box12184_12_gram64_right := by decide +kernel

private def box12184_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram64_left.bind (run row12184Orientation.signs 27 0x40b140a16375b17580a3b173b073a253b37553a0a1302130a3b7b6a7a675b375653253a032a0a2505130a3b753b7b0a5b375a07553a0))).map Grid.toRows)
private def box12184_12_gram65_run0 : Option (Grid 12) := box12184_12_gram65_run0Rows.map Grid.ofRows
private theorem box12184_12_gram65_run0_eq : (box12184_12_gram64_left.bind (run row12184Orientation.signs 27 0x40b140a16375b17580a3b173b073a253b37553a0a1302130a3b7b6a7a675b375653253a032a0a2505130a3b753b7b0a5b375a07553a0)) = box12184_12_gram65_run0 := by decide +kernel

private theorem box12184_12_gram65_run : box12184_12_gram64_left.bind (run row12184Orientation.signs 27 0x40b140a16375b17580a3b173b073a253b37553a0a1302130a3b7b6a7a675b375653253a032a0a2505130a3b753b7b0a5b375a07553a0) = box12184_12_gram65_run0 :=
  box12184_12_gram65_run0_eq

private def box12184_12_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram65_run0 0 0 0 7 (175227187599351) false).map Grid.toRows)
private def box12184_12_gram65_left : Option (Grid 12) := box12184_12_gram65_leftRows.map Grid.ofRows
private theorem box12184_12_gram65_left_eq : splitChild? row12184Orientation.signs box12184_12_gram65_run0 0 0 0 7 (175227187599351) false = box12184_12_gram65_left := by decide +kernel

private def box12184_12_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram65_run0 0 0 0 7 (175227187599351) true).map Grid.toRows)
private def box12184_12_gram65_right : Option (Grid 12) := box12184_12_gram65_rightRows.map Grid.ofRows
private theorem box12184_12_gram65_right_eq : splitChild? row12184Orientation.signs box12184_12_gram65_run0 0 0 0 7 (175227187599351) true = box12184_12_gram65_right := by decide +kernel

private def box12184_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram65_left.bind (run row12184Orientation.signs 32 0xa164615464b061b0b4a054a06498a1b7b6a754b68496a6756075b173b073653264b140b186b084a032a086b9b6a7b986a675b3756375b1756175b075a075b073a25365324051a8b086b054a032a053705170713061305120))).map Grid.toRows)
private def box12184_12_gram66_run0 : Option (Grid 12) := box12184_12_gram66_run0Rows.map Grid.ofRows
private theorem box12184_12_gram66_run0_eq : (box12184_12_gram65_left.bind (run row12184Orientation.signs 32 0xa164615464b061b0b4a054a06498a1b7b6a754b68496a6756075b173b073653264b140b186b084a032a086b9b6a7b986a675b3756375b1756175b075a075b073a25365324051a8b086b054a032a053705170713061305120)) = box12184_12_gram66_run0 := by decide +kernel

private def box12184_12_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram66_run0.bind (run row12184Orientation.signs 12 0xa164615464b061b0b4a054a06498a1b7b6a754b68496a675))).map Grid.toRows)
private def box12184_12_gram66_run32 : Option (Grid 12) := box12184_12_gram66_run32Rows.map Grid.ofRows
private theorem box12184_12_gram66_run32_eq : (box12184_12_gram66_run0.bind (run row12184Orientation.signs 12 0xa164615464b061b0b4a054a06498a1b7b6a754b68496a675)) = box12184_12_gram66_run32 := by decide +kernel

private theorem box12184_12_gram66_run : box12184_12_gram65_left.bind (run row12184Orientation.signs 44 0xa164615464b061b0b4a054a06498a1b7b6a754b68496a6756075b173b073653264b140b186b084a032a086b9b6a7b986a675b3756375b1756175b075a075b073a25365324051a8b086b054a032a053705170713061305120) = box12184_12_gram66_run32 :=
  run_from_eq row12184Orientation.signs 32 12 0xa164615464b061b0b4a054a06498a1b7b6a754b68496a6756075b173b073653264b140b186b084a032a086b9b6a7b986a675b3756375b1756175b075a075b073a25365324051a8b086b054a032a053705170713061305120 box12184_12_gram66_run0_eq (box12184_12_gram66_run32_eq)

def box12184_12_gram66 : Tree 12 := .close 44 0xa164615464b061b0b4a054a06498a1b7b6a754b68496a6756075b173b073653264b140b186b084a032a086b9b6a7b986a675b3756375b1756175b075a075b073a25365324051a8b086b054a032a053705170713061305120
private theorem box12184_12_gram66_checked : box12184_12_gram66.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram65_left = true :=
  Tree.checkToFrom_close_eq box12184_12_gram66_run (by decide +kernel)

private def box12184_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram65_right.bind (run row12184Orientation.signs 32 0xa980a94090b6b98690a440b1a8b086b0b4a0a980b17086b9b6a7b986a675b07580a3b173b0739062653240a1a8b086b032a06370a250a13086b9a3b7b6a792b6b986b0a5a675b375a0756075653286b0b2a032a0637053707130))).map Grid.toRows)
private def box12184_12_gram67_run0 : Option (Grid 12) := box12184_12_gram67_run0Rows.map Grid.ofRows
private theorem box12184_12_gram67_run0_eq : (box12184_12_gram65_right.bind (run row12184Orientation.signs 32 0xa980a94090b6b98690a440b1a8b086b0b4a0a980b17086b9b6a7b986a675b07580a3b173b0739062653240a1a8b086b032a06370a250a13086b9a3b7b6a792b6b986b0a5a675b375a0756075653286b0b2a032a0637053707130)) = box12184_12_gram67_run0 := by decide +kernel

private def box12184_12_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram67_run0.bind (run row12184Orientation.signs 13 0xa980a94090b6b98690a440b1a8b086b0b4a0a980b17086b9b6a7))).map Grid.toRows)
private def box12184_12_gram67_run32 : Option (Grid 12) := box12184_12_gram67_run32Rows.map Grid.ofRows
private theorem box12184_12_gram67_run32_eq : (box12184_12_gram67_run0.bind (run row12184Orientation.signs 13 0xa980a94090b6b98690a440b1a8b086b0b4a0a980b17086b9b6a7)) = box12184_12_gram67_run32 := by decide +kernel

private theorem box12184_12_gram67_run : box12184_12_gram65_right.bind (run row12184Orientation.signs 45 0xa980a94090b6b98690a440b1a8b086b0b4a0a980b17086b9b6a7b986a675b07580a3b173b0739062653240a1a8b086b032a06370a250a13086b9a3b7b6a792b6b986b0a5a675b375a0756075653286b0b2a032a0637053707130) = box12184_12_gram67_run32 :=
  run_from_eq row12184Orientation.signs 32 13 0xa980a94090b6b98690a440b1a8b086b0b4a0a980b17086b9b6a7b986a675b07580a3b173b0739062653240a1a8b086b032a06370a250a13086b9a3b7b6a792b6b986b0a5a675b375a0756075653286b0b2a032a0637053707130 box12184_12_gram67_run0_eq (box12184_12_gram67_run32_eq)

def box12184_12_gram67 : Tree 12 := .close 45 0xa980a94090b6b98690a440b1a8b086b0b4a0a980b17086b9b6a7b986a675b07580a3b173b0739062653240a1a8b086b032a06370a250a13086b9a3b7b6a792b6b986b0a5a675b375a0756075653286b0b2a032a0637053707130
private theorem box12184_12_gram67_checked : box12184_12_gram67.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram65_right = true :=
  Tree.checkToFrom_close_eq box12184_12_gram67_run (by decide +kernel)

def box12184_12_gram65 : Tree 12 := .split 27 0x40b140a16375b17580a3b173b073a253b37553a0a1302130a3b7b6a7a675b375653253a032a0a2505130a3b753b7b0a5b375a07553a0 0 7 (175227187599351) box12184_12_gram66 box12184_12_gram67
private theorem box12184_12_gram65_checked : box12184_12_gram65.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram64_left = true :=
  Tree.checkToFrom_split_eq box12184_12_gram65_run box12184_12_gram65_left_eq box12184_12_gram65_right_eq box12184_12_gram66_checked box12184_12_gram67_checked

private def box12184_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram64_right.bind (run row12184Orientation.signs 32 0xb19691a461a4b173b980a98090b6a675b37590a4653240a153a0b980a980a130613090b6b98680a39062a8b086b092b8a3b7b6a7b986b2a5a675b375637582a380a36532a8b086b053a0b2a032a0b1a06370a250a130b0a5b075a0756075a0526052))).map Grid.toRows)
private def box12184_12_gram68_run0 : Option (Grid 12) := box12184_12_gram68_run0Rows.map Grid.ofRows
private theorem box12184_12_gram68_run0_eq : (box12184_12_gram64_right.bind (run row12184Orientation.signs 32 0xb19691a461a4b173b980a98090b6a675b37590a4653240a153a0b980a980a130613090b6b98680a39062a8b086b092b8a3b7b6a7b986b2a5a675b375637582a380a36532a8b086b053a0b2a032a0b1a06370a250a130b0a5b075a0756075a0526052)) = box12184_12_gram68_run0 := by decide +kernel

private def box12184_12_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram68_run0.bind (run row12184Orientation.signs 17 0xb19691a461a4b173b980a98090b6a675b37590a4653240a153a0b980a980a1306130))).map Grid.toRows)
private def box12184_12_gram68_run32 : Option (Grid 12) := box12184_12_gram68_run32Rows.map Grid.ofRows
private theorem box12184_12_gram68_run32_eq : (box12184_12_gram68_run0.bind (run row12184Orientation.signs 17 0xb19691a461a4b173b980a98090b6a675b37590a4653240a153a0b980a980a1306130)) = box12184_12_gram68_run32 := by decide +kernel

private theorem box12184_12_gram68_run : box12184_12_gram64_right.bind (run row12184Orientation.signs 49 0xb19691a461a4b173b980a98090b6a675b37590a4653240a153a0b980a980a130613090b6b98680a39062a8b086b092b8a3b7b6a7b986b2a5a675b375637582a380a36532a8b086b053a0b2a032a0b1a06370a250a130b0a5b075a0756075a0526052) = box12184_12_gram68_run32 :=
  run_from_eq row12184Orientation.signs 32 17 0xb19691a461a4b173b980a98090b6a675b37590a4653240a153a0b980a980a130613090b6b98680a39062a8b086b092b8a3b7b6a7b986b2a5a675b375637582a380a36532a8b086b053a0b2a032a0b1a06370a250a130b0a5b075a0756075a0526052 box12184_12_gram68_run0_eq (box12184_12_gram68_run32_eq)

def box12184_12_gram68 : Tree 12 := .close 49 0xb19691a461a4b173b980a98090b6a675b37590a4653240a153a0b980a980a130613090b6b98680a39062a8b086b092b8a3b7b6a7b986b2a5a675b375637582a380a36532a8b086b053a0b2a032a0b1a06370a250a130b0a5b075a0756075a0526052
private theorem box12184_12_gram68_checked : box12184_12_gram68.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram64_right = true :=
  Tree.checkToFrom_close_eq box12184_12_gram68_run (by decide +kernel)

def box12184_12_gram64 : Tree 12 := .split 5 0xa6b56532637051707130 0 5 (151714803539832) box12184_12_gram65 box12184_12_gram68
private theorem box12184_12_gram64_checked : box12184_12_gram64.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram63_left = true :=
  Tree.checkToFrom_split_eq box12184_12_gram64_run box12184_12_gram64_left_eq box12184_12_gram64_right_eq box12184_12_gram65_checked box12184_12_gram68_checked

private def box12184_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram63_right.bind (run row12184Orientation.signs 32 0xa4304310409890b6b986b0a5a07580a350a2906240a1a8b086b084a043a0a250a13086b9a3b7b6a7b0a792b6b986b0a5b675a675b375a07580a350a2536240a1a8b0a6b086b032a0a250a1306520b0a7b6756375b075a075607580a3a073653232a06370))).map Grid.toRows)
private def box12184_12_gram69_run0 : Option (Grid 12) := box12184_12_gram69_run0Rows.map Grid.ofRows
private theorem box12184_12_gram69_run0_eq : (box12184_12_gram63_right.bind (run row12184Orientation.signs 32 0xa4304310409890b6b986b0a5a07580a350a2906240a1a8b086b084a043a0a250a13086b9a3b7b6a7b0a792b6b986b0a5b675a675b375a07580a350a2536240a1a8b0a6b086b032a0a250a1306520b0a7b6756375b075a075607580a3a073653232a06370)) = box12184_12_gram69_run0 := by decide +kernel

private def box12184_12_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram69_run0.bind (run row12184Orientation.signs 18 0xa4304310409890b6b986b0a5a07580a350a2906240a1a8b086b084a043a0a250a13086b9))).map Grid.toRows)
private def box12184_12_gram69_run32 : Option (Grid 12) := box12184_12_gram69_run32Rows.map Grid.ofRows
private theorem box12184_12_gram69_run32_eq : (box12184_12_gram69_run0.bind (run row12184Orientation.signs 18 0xa4304310409890b6b986b0a5a07580a350a2906240a1a8b086b084a043a0a250a13086b9)) = box12184_12_gram69_run32 := by decide +kernel

private theorem box12184_12_gram69_run : box12184_12_gram63_right.bind (run row12184Orientation.signs 50 0xa4304310409890b6b986b0a5a07580a350a2906240a1a8b086b084a043a0a250a13086b9a3b7b6a7b0a792b6b986b0a5b675a675b375a07580a350a2536240a1a8b0a6b086b032a0a250a1306520b0a7b6756375b075a075607580a3a073653232a06370) = box12184_12_gram69_run32 :=
  run_from_eq row12184Orientation.signs 32 18 0xa4304310409890b6b986b0a5a07580a350a2906240a1a8b086b084a043a0a250a13086b9a3b7b6a7b0a792b6b986b0a5b675a675b375a07580a350a2536240a1a8b0a6b086b032a0a250a1306520b0a7b6756375b075a075607580a3a073653232a06370 box12184_12_gram69_run0_eq (box12184_12_gram69_run32_eq)

def box12184_12_gram69 : Tree 12 := .close 50 0xa4304310409890b6b986b0a5a07580a350a2906240a1a8b086b084a043a0a250a13086b9a3b7b6a7b0a792b6b986b0a5b675a675b375a07580a350a2536240a1a8b0a6b086b032a0a250a1306520b0a7b6756375b075a075607580a3a073653232a06370
private theorem box12184_12_gram69_checked : box12184_12_gram69.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram63_right = true :=
  Tree.checkToFrom_close_eq box12184_12_gram69_run (by decide +kernel)

def box12184_12_gram63 : Tree 12 := .split 13 0x53b7b3a2b2a5a25353a032a0a2505310a0756075a05260525170 0 7 (186348308375781) box12184_12_gram64 box12184_12_gram69
private theorem box12184_12_gram63_checked : box12184_12_gram63.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram57_right = true :=
  Tree.checkToFrom_split_eq box12184_12_gram63_run box12184_12_gram63_left_eq box12184_12_gram63_right_eq box12184_12_gram64_checked box12184_12_gram69_checked

def box12184_12_gram57 : Tree 12 := .split 1 0x6075 0 5 (140339654262071) box12184_12_gram58 box12184_12_gram63
theorem box12184_12_gram57_checked : box12184_12_gram57.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram43_right = true :=
  Tree.checkToFrom_split_eq box12184_12_gram57_run box12184_12_gram57_left_eq box12184_12_gram57_right_eq box12184_12_gram58_checked box12184_12_gram63_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
