module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.Bounds

/-! # Gram checks for row 21995 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_13_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram391_right.bind (run row21995Orientation.signs 1 0x7385))).map Grid.toRows)
private def box21995_13_gram415_run0 : Option (Grid 12) := box21995_13_gram415_run0Rows.map Grid.ofRows
private theorem box21995_13_gram415_run0_eq : (box21995_13_gram391_right.bind (run row21995Orientation.signs 1 0x7385)) = box21995_13_gram415_run0 := by decide +kernel

private theorem box21995_13_gram415_run : box21995_13_gram391_right.bind (run row21995Orientation.signs 1 0x7385) = box21995_13_gram415_run0 :=
  box21995_13_gram415_run0_eq

private def box21995_13_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram415_run0 0 0 1 11 (120680676879537) false).map Grid.toRows)
private def box21995_13_gram415_left : Option (Grid 12) := box21995_13_gram415_leftRows.map Grid.ofRows
private theorem box21995_13_gram415_left_eq : splitChild? row21995Orientation.signs box21995_13_gram415_run0 0 0 1 11 (120680676879537) false = box21995_13_gram415_left := by decide +kernel

private def box21995_13_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram415_run0 0 0 1 11 (120680676879537) true).map Grid.toRows)
private def box21995_13_gram415_right : Option (Grid 12) := box21995_13_gram415_rightRows.map Grid.ofRows
private theorem box21995_13_gram415_right_eq : splitChild? row21995Orientation.signs box21995_13_gram415_run0 0 0 1 11 (120680676879537) true = box21995_13_gram415_right := by decide +kernel

private def box21995_13_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram415_left.bind (run row21995Orientation.signs 2 0x98b3b351))).map Grid.toRows)
private def box21995_13_gram416_run0 : Option (Grid 12) := box21995_13_gram416_run0Rows.map Grid.ofRows
private theorem box21995_13_gram416_run0_eq : (box21995_13_gram415_left.bind (run row21995Orientation.signs 2 0x98b3b351)) = box21995_13_gram416_run0 := by decide +kernel

private theorem box21995_13_gram416_run : box21995_13_gram415_left.bind (run row21995Orientation.signs 2 0x98b3b351) = box21995_13_gram416_run0 :=
  box21995_13_gram416_run0_eq

private def box21995_13_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram416_run0 0 0 0 5 (203589593897830) false).map Grid.toRows)
private def box21995_13_gram416_left : Option (Grid 12) := box21995_13_gram416_leftRows.map Grid.ofRows
private theorem box21995_13_gram416_left_eq : splitChild? row21995Orientation.signs box21995_13_gram416_run0 0 0 0 5 (203589593897830) false = box21995_13_gram416_left := by decide +kernel

private def box21995_13_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram416_run0 0 0 0 5 (203589593897830) true).map Grid.toRows)
private def box21995_13_gram416_right : Option (Grid 12) := box21995_13_gram416_rightRows.map Grid.ofRows
private theorem box21995_13_gram416_right_eq : splitChild? row21995Orientation.signs box21995_13_gram416_run0 0 0 0 5 (203589593897830) true = box21995_13_gram416_right := by decide +kernel

private def box21995_13_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram416_left.bind (run row21995Orientation.signs 19 0x84934351753254b1b4609460b69060b2b690738598b390838053b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram417_run0 : Option (Grid 12) := box21995_13_gram417_run0Rows.map Grid.ofRows
private theorem box21995_13_gram417_run0_eq : (box21995_13_gram416_left.bind (run row21995Orientation.signs 19 0x84934351753254b1b4609460b69060b2b690738598b390838053b351b251b051325021505310)) = box21995_13_gram417_run0 := by decide +kernel

private theorem box21995_13_gram417_run : box21995_13_gram416_left.bind (run row21995Orientation.signs 19 0x84934351753254b1b4609460b69060b2b690738598b390838053b351b251b051325021505310) = box21995_13_gram417_run0 :=
  box21995_13_gram417_run0_eq

private def box21995_13_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram417_run0 0 0 1 11 (117945430268443) false).map Grid.toRows)
private def box21995_13_gram417_left : Option (Grid 12) := box21995_13_gram417_leftRows.map Grid.ofRows
private theorem box21995_13_gram417_left_eq : splitChild? row21995Orientation.signs box21995_13_gram417_run0 0 0 1 11 (117945430268443) false = box21995_13_gram417_left := by decide +kernel

private def box21995_13_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram417_run0 0 0 1 11 (117945430268443) true).map Grid.toRows)
private def box21995_13_gram417_right : Option (Grid 12) := box21995_13_gram417_rightRows.map Grid.ofRows
private theorem box21995_13_gram417_right_eq : splitChild? row21995Orientation.signs box21995_13_gram417_run0 0 0 1 11 (117945430268443) true = box21995_13_gram417_right := by decide +kernel

private def box21995_13_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram417_left.bind (run row21995Orientation.signs 24 0x40b1b46040b1b46040b1b690b46060b240b1b690b460a3b8738585b360b240b191b0b690b460b310a8b260b2b251b051))).map Grid.toRows)
private def box21995_13_gram418_run0 : Option (Grid 12) := box21995_13_gram418_run0Rows.map Grid.ofRows
private theorem box21995_13_gram418_run0_eq : (box21995_13_gram417_left.bind (run row21995Orientation.signs 24 0x40b1b46040b1b46040b1b690b46060b240b1b690b460a3b8738585b360b240b191b0b690b460b310a8b260b2b251b051)) = box21995_13_gram418_run0 := by decide +kernel

private theorem box21995_13_gram418_run : box21995_13_gram417_left.bind (run row21995Orientation.signs 24 0x40b1b46040b1b46040b1b690b46060b240b1b690b460a3b8738585b360b240b191b0b690b460b310a8b260b2b251b051) = box21995_13_gram418_run0 :=
  box21995_13_gram418_run0_eq

private def box21995_13_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram418_run0 0 0 0 5 (200904397928958) false).map Grid.toRows)
private def box21995_13_gram418_left : Option (Grid 12) := box21995_13_gram418_leftRows.map Grid.ofRows
private theorem box21995_13_gram418_left_eq : splitChild? row21995Orientation.signs box21995_13_gram418_run0 0 0 0 5 (200904397928958) false = box21995_13_gram418_left := by decide +kernel

private def box21995_13_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram418_run0 0 0 0 5 (200904397928958) true).map Grid.toRows)
private def box21995_13_gram418_right : Option (Grid 12) := box21995_13_gram418_rightRows.map Grid.ofRows
private theorem box21995_13_gram418_right_eq : splitChild? row21995Orientation.signs box21995_13_gram418_run0 0 0 0 5 (200904397928958) true = box21995_13_gram418_right := by decide +kernel

private def box21995_13_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram418_left.bind (run row21995Orientation.signs 31 0x71baa1b5a194a164a5b361b2b7627652b732a6b091b0b69094607120a3b8a087738585b390838053a8b265b260b275327032b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram419_run0 : Option (Grid 12) := box21995_13_gram419_run0Rows.map Grid.ofRows
private theorem box21995_13_gram419_run0_eq : (box21995_13_gram418_left.bind (run row21995Orientation.signs 31 0x71baa1b5a194a164a5b361b2b7627652b732a6b091b0b69094607120a3b8a087738585b390838053a8b265b260b275327032b351b251b051325021505310)) = box21995_13_gram419_run0 := by decide +kernel

private theorem box21995_13_gram419_run : box21995_13_gram418_left.bind (run row21995Orientation.signs 31 0x71baa1b5a194a164a5b361b2b7627652b732a6b091b0b69094607120a3b8a087738585b390838053a8b265b260b275327032b351b251b051325021505310) = box21995_13_gram419_run0 :=
  box21995_13_gram419_run0_eq

def box21995_13_gram419 : Tree 12 := .close 31 0x71baa1b5a194a164a5b361b2b7627652b732a6b091b0b69094607120a3b8a087738585b390838053a8b265b260b275327032b351b251b051325021505310
private theorem box21995_13_gram419_checked : box21995_13_gram419.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram418_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram419_run (by decide +kernel)

private def box21995_13_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram418_right.bind (run row21995Orientation.signs 32 0xb1a7a18771a4a194a164815361b2b7627652a842b73242b1849174919781a6b091b0b4a0b690b490a19094607120b310321084ba74ba97b8a087738598b385b3a2b382b380b39083825381538053a8b265b2a0b260b27052b73275327132703240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_13_gram420_run0 : Option (Grid 12) := box21995_13_gram420_run0Rows.map Grid.ofRows
private theorem box21995_13_gram420_run0_eq : (box21995_13_gram418_right.bind (run row21995Orientation.signs 32 0xb1a7a18771a4a194a164815361b2b7627652a842b73242b1849174919781a6b091b0b4a0b690b490a19094607120b310321084ba74ba97b8a087738598b385b3a2b382b380b39083825381538053a8b265b2a0b260b27052b73275327132703240b1b351b251b051b460325021505310)) = box21995_13_gram420_run0 := by decide +kernel

private def box21995_13_gram420_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram420_run0.bind (run row21995Orientation.signs 24 0xb1a7a18771a4a194a164815361b2b7627652a842b73242b1849174919781a6b091b0b4a0b690b490a19094607120b310))).map Grid.toRows)
private def box21995_13_gram420_run32 : Option (Grid 12) := box21995_13_gram420_run32Rows.map Grid.ofRows
private theorem box21995_13_gram420_run32_eq : (box21995_13_gram420_run0.bind (run row21995Orientation.signs 24 0xb1a7a18771a4a194a164815361b2b7627652a842b73242b1849174919781a6b091b0b4a0b690b490a19094607120b310)) = box21995_13_gram420_run32 := by decide +kernel

private theorem box21995_13_gram420_run : box21995_13_gram418_right.bind (run row21995Orientation.signs 56 0xb1a7a18771a4a194a164815361b2b7627652a842b73242b1849174919781a6b091b0b4a0b690b490a19094607120b310321084ba74ba97b8a087738598b385b3a2b382b380b39083825381538053a8b265b2a0b260b27052b73275327132703240b1b351b251b051b460325021505310) = box21995_13_gram420_run32 :=
  run_from_eq row21995Orientation.signs 32 24 0xb1a7a18771a4a194a164815361b2b7627652a842b73242b1849174919781a6b091b0b4a0b690b490a19094607120b310321084ba74ba97b8a087738598b385b3a2b382b380b39083825381538053a8b265b2a0b260b27052b73275327132703240b1b351b251b051b460325021505310 box21995_13_gram420_run0_eq (box21995_13_gram420_run32_eq)

def box21995_13_gram420 : Tree 12 := .close 56 0xb1a7a18771a4a194a164815361b2b7627652a842b73242b1849174919781a6b091b0b4a0b690b490a19094607120b310321084ba74ba97b8a087738598b385b3a2b382b380b39083825381538053a8b265b2a0b260b27052b73275327132703240b1b351b251b051b460325021505310
private theorem box21995_13_gram420_checked : box21995_13_gram420.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram418_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram420_run (by decide +kernel)

def box21995_13_gram418 : Tree 12 := .split 24 0x40b1b46040b1b46040b1b690b46060b240b1b690b460a3b8738585b360b240b191b0b690b460b310a8b260b2b251b051 0 5 (200904397928958) box21995_13_gram419 box21995_13_gram420
private theorem box21995_13_gram418_checked : box21995_13_gram418.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram417_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram418_run box21995_13_gram418_left_eq box21995_13_gram418_right_eq box21995_13_gram419_checked box21995_13_gram420_checked

private def box21995_13_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram417_right.bind (run row21995Orientation.signs 18 0x40b1b690b46060b240b1b690b460a1b9a3b8738585b3a8b260b240b1b351b251b05191b0))).map Grid.toRows)
private def box21995_13_gram421_run0 : Option (Grid 12) := box21995_13_gram421_run0Rows.map Grid.ofRows
private theorem box21995_13_gram421_run0_eq : (box21995_13_gram417_right.bind (run row21995Orientation.signs 18 0x40b1b690b46060b240b1b690b460a1b9a3b8738585b3a8b260b240b1b351b251b05191b0)) = box21995_13_gram421_run0 := by decide +kernel

private theorem box21995_13_gram421_run : box21995_13_gram417_right.bind (run row21995Orientation.signs 18 0x40b1b690b46060b240b1b690b460a1b9a3b8738585b3a8b260b240b1b351b251b05191b0) = box21995_13_gram421_run0 :=
  box21995_13_gram421_run0_eq

private def box21995_13_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram421_run0 0 0 0 5 (200904397928958) false).map Grid.toRows)
private def box21995_13_gram421_left : Option (Grid 12) := box21995_13_gram421_leftRows.map Grid.ofRows
private theorem box21995_13_gram421_left_eq : splitChild? row21995Orientation.signs box21995_13_gram421_run0 0 0 0 5 (200904397928958) false = box21995_13_gram421_left := by decide +kernel

private def box21995_13_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram421_run0 0 0 0 5 (200904397928958) true).map Grid.toRows)
private def box21995_13_gram421_right : Option (Grid 12) := box21995_13_gram421_rightRows.map Grid.ofRows
private theorem box21995_13_gram421_right_eq : splitChild? row21995Orientation.signs box21995_13_gram421_run0 0 0 0 5 (200904397928958) true = box21995_13_gram421_right := by decide +kernel

private def box21995_13_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram421_left.bind (run row21995Orientation.signs 32 0xb1a7a187b7a471a4a194a164815361b2a842b73242b184917491978191b0a690b490b46094607120b310321084ba74ba97b8a087738585b3a2b39083825381538053a8b2a0b260b2b7327132703240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_13_gram422_run0 : Option (Grid 12) := box21995_13_gram422_run0Rows.map Grid.ofRows
private theorem box21995_13_gram422_run0_eq : (box21995_13_gram421_left.bind (run row21995Orientation.signs 32 0xb1a7a187b7a471a4a194a164815361b2a842b73242b184917491978191b0a690b490b46094607120b310321084ba74ba97b8a087738585b3a2b39083825381538053a8b2a0b260b2b7327132703240b1b351b251b051b460325021505310)) = box21995_13_gram422_run0 := by decide +kernel

private def box21995_13_gram422_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram422_run0.bind (run row21995Orientation.signs 15 0xb1a7a187b7a471a4a194a164815361b2a842b73242b184917491978191b0))).map Grid.toRows)
private def box21995_13_gram422_run32 : Option (Grid 12) := box21995_13_gram422_run32Rows.map Grid.ofRows
private theorem box21995_13_gram422_run32_eq : (box21995_13_gram422_run0.bind (run row21995Orientation.signs 15 0xb1a7a187b7a471a4a194a164815361b2a842b73242b184917491978191b0)) = box21995_13_gram422_run32 := by decide +kernel

private theorem box21995_13_gram422_run : box21995_13_gram421_left.bind (run row21995Orientation.signs 47 0xb1a7a187b7a471a4a194a164815361b2a842b73242b184917491978191b0a690b490b46094607120b310321084ba74ba97b8a087738585b3a2b39083825381538053a8b2a0b260b2b7327132703240b1b351b251b051b460325021505310) = box21995_13_gram422_run32 :=
  run_from_eq row21995Orientation.signs 32 15 0xb1a7a187b7a471a4a194a164815361b2a842b73242b184917491978191b0a690b490b46094607120b310321084ba74ba97b8a087738585b3a2b39083825381538053a8b2a0b260b2b7327132703240b1b351b251b051b460325021505310 box21995_13_gram422_run0_eq (box21995_13_gram422_run32_eq)

def box21995_13_gram422 : Tree 12 := .close 47 0xb1a7a187b7a471a4a194a164815361b2a842b73242b184917491978191b0a690b490b46094607120b310321084ba74ba97b8a087738585b3a2b39083825381538053a8b2a0b260b2b7327132703240b1b351b251b051b460325021505310
private theorem box21995_13_gram422_checked : box21995_13_gram422.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram421_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram422_run (by decide +kernel)

private def box21995_13_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram421_right.bind (run row21995Orientation.signs 32 0xb1a7a187b7a471a4a194a1648153a842b73242b1849174919781a6b091b061b0b690b490b46094607120321084ba74ba97b8a087738598b385b3a2b382b39083825381538053a8b260b2b73275327132703240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_13_gram423_run0 : Option (Grid 12) := box21995_13_gram423_run0Rows.map Grid.ofRows
private theorem box21995_13_gram423_run0_eq : (box21995_13_gram421_right.bind (run row21995Orientation.signs 32 0xb1a7a187b7a471a4a194a1648153a842b73242b1849174919781a6b091b061b0b690b490b46094607120321084ba74ba97b8a087738598b385b3a2b382b39083825381538053a8b260b2b73275327132703240b1b351b251b051b460325021505310)) = box21995_13_gram423_run0 := by decide +kernel

private def box21995_13_gram423_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram423_run0.bind (run row21995Orientation.signs 17 0xb1a7a187b7a471a4a194a1648153a842b73242b1849174919781a6b091b061b0b690))).map Grid.toRows)
private def box21995_13_gram423_run32 : Option (Grid 12) := box21995_13_gram423_run32Rows.map Grid.ofRows
private theorem box21995_13_gram423_run32_eq : (box21995_13_gram423_run0.bind (run row21995Orientation.signs 17 0xb1a7a187b7a471a4a194a1648153a842b73242b1849174919781a6b091b061b0b690)) = box21995_13_gram423_run32 := by decide +kernel

private theorem box21995_13_gram423_run : box21995_13_gram421_right.bind (run row21995Orientation.signs 49 0xb1a7a187b7a471a4a194a1648153a842b73242b1849174919781a6b091b061b0b690b490b46094607120321084ba74ba97b8a087738598b385b3a2b382b39083825381538053a8b260b2b73275327132703240b1b351b251b051b460325021505310) = box21995_13_gram423_run32 :=
  run_from_eq row21995Orientation.signs 32 17 0xb1a7a187b7a471a4a194a1648153a842b73242b1849174919781a6b091b061b0b690b490b46094607120321084ba74ba97b8a087738598b385b3a2b382b39083825381538053a8b260b2b73275327132703240b1b351b251b051b460325021505310 box21995_13_gram423_run0_eq (box21995_13_gram423_run32_eq)

def box21995_13_gram423 : Tree 12 := .close 49 0xb1a7a187b7a471a4a194a1648153a842b73242b1849174919781a6b091b061b0b690b490b46094607120321084ba74ba97b8a087738598b385b3a2b382b39083825381538053a8b260b2b73275327132703240b1b351b251b051b460325021505310
private theorem box21995_13_gram423_checked : box21995_13_gram423.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram421_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram423_run (by decide +kernel)

def box21995_13_gram421 : Tree 12 := .split 18 0x40b1b690b46060b240b1b690b460a1b9a3b8738585b3a8b260b240b1b351b251b05191b0 0 5 (200904397928958) box21995_13_gram422 box21995_13_gram423
private theorem box21995_13_gram421_checked : box21995_13_gram421.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram417_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram421_run box21995_13_gram421_left_eq box21995_13_gram421_right_eq box21995_13_gram422_checked box21995_13_gram423_checked

def box21995_13_gram417 : Tree 12 := .split 19 0x84934351753254b1b4609460b69060b2b690738598b390838053b351b251b051325021505310 1 11 (117945430268443) box21995_13_gram418 box21995_13_gram421
private theorem box21995_13_gram417_checked : box21995_13_gram417.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram416_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram417_run box21995_13_gram417_left_eq box21995_13_gram417_right_eq box21995_13_gram418_checked box21995_13_gram421_checked

private def box21995_13_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram416_right.bind (run row21995Orientation.signs 32 0x40b1b46040b1b46040b1b690b46060b27532713240b1b690b4607385849360b2753240b1435143b0b690b460738560b2753254b140b1b690b4909460908360b2b6907120321097b8738598b380b39083b753b25380537032b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram424_run0 : Option (Grid 12) := box21995_13_gram424_run0Rows.map Grid.ofRows
private theorem box21995_13_gram424_run0_eq : (box21995_13_gram416_right.bind (run row21995Orientation.signs 32 0x40b1b46040b1b46040b1b690b46060b27532713240b1b690b4607385849360b2753240b1435143b0b690b460738560b2753254b140b1b690b4909460908360b2b6907120321097b8738598b380b39083b753b25380537032b351b251b051325021505310)) = box21995_13_gram424_run0 := by decide +kernel

private def box21995_13_gram424_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram424_run0.bind (run row21995Orientation.signs 18 0x40b1b46040b1b46040b1b690b46060b27532713240b1b690b4607385849360b2753240b1))).map Grid.toRows)
private def box21995_13_gram424_run32 : Option (Grid 12) := box21995_13_gram424_run32Rows.map Grid.ofRows
private theorem box21995_13_gram424_run32_eq : (box21995_13_gram424_run0.bind (run row21995Orientation.signs 18 0x40b1b46040b1b46040b1b690b46060b27532713240b1b690b4607385849360b2753240b1)) = box21995_13_gram424_run32 := by decide +kernel

private theorem box21995_13_gram424_run : box21995_13_gram416_right.bind (run row21995Orientation.signs 50 0x40b1b46040b1b46040b1b690b46060b27532713240b1b690b4607385849360b2753240b1435143b0b690b460738560b2753254b140b1b690b4909460908360b2b6907120321097b8738598b380b39083b753b25380537032b351b251b051325021505310) = box21995_13_gram424_run32 :=
  run_from_eq row21995Orientation.signs 32 18 0x40b1b46040b1b46040b1b690b46060b27532713240b1b690b4607385849360b2753240b1435143b0b690b460738560b2753254b140b1b690b4909460908360b2b6907120321097b8738598b380b39083b753b25380537032b351b251b051325021505310 box21995_13_gram424_run0_eq (box21995_13_gram424_run32_eq)

private def box21995_13_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram424_run32 0 0 1 11 (117945430268443) false).map Grid.toRows)
private def box21995_13_gram424_left : Option (Grid 12) := box21995_13_gram424_leftRows.map Grid.ofRows
private theorem box21995_13_gram424_left_eq : splitChild? row21995Orientation.signs box21995_13_gram424_run32 0 0 1 11 (117945430268443) false = box21995_13_gram424_left := by decide +kernel

private def box21995_13_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram424_run32 0 0 1 11 (117945430268443) true).map Grid.toRows)
private def box21995_13_gram424_right : Option (Grid 12) := box21995_13_gram424_rightRows.map Grid.ofRows
private theorem box21995_13_gram424_right_eq : splitChild? row21995Orientation.signs box21995_13_gram424_run32 0 0 1 11 (117945430268443) true = box21995_13_gram424_right := by decide +kernel

private def box21995_13_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram424_left.bind (run row21995Orientation.signs 32 0xa352a5b1a271a23171baa3b8a18771a4a194b7a3a893a132a2b174919781a3b0a1b0946074baa3b87194a094a85460b2a5b154b140b18491a0919781b4a0b690b460946084ba74baa1b9a164a5b3a2b3815360b2b73240b191b061b0b690a690b460a0b9a3b8738598b385b3b253a8b2a0b260b240b1b351b251b051b460))).map Grid.toRows)
private def box21995_13_gram425_run0 : Option (Grid 12) := box21995_13_gram425_run0Rows.map Grid.ofRows
private theorem box21995_13_gram425_run0_eq : (box21995_13_gram424_left.bind (run row21995Orientation.signs 32 0xa352a5b1a271a23171baa3b8a18771a4a194b7a3a893a132a2b174919781a3b0a1b0946074baa3b87194a094a85460b2a5b154b140b18491a0919781b4a0b690b460946084ba74baa1b9a164a5b3a2b3815360b2b73240b191b061b0b690a690b460a0b9a3b8738598b385b3b253a8b2a0b260b240b1b351b251b051b460)) = box21995_13_gram425_run0 := by decide +kernel

private def box21995_13_gram425_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram425_run0.bind (run row21995Orientation.signs 31 0xa352a5b1a271a23171baa3b8a18771a4a194b7a3a893a132a2b174919781a3b0a1b0946074baa3b87194a094a85460b2a5b154b140b18491a0919781b4a0))).map Grid.toRows)
private def box21995_13_gram425_run32 : Option (Grid 12) := box21995_13_gram425_run32Rows.map Grid.ofRows
private theorem box21995_13_gram425_run32_eq : (box21995_13_gram425_run0.bind (run row21995Orientation.signs 31 0xa352a5b1a271a23171baa3b8a18771a4a194b7a3a893a132a2b174919781a3b0a1b0946074baa3b87194a094a85460b2a5b154b140b18491a0919781b4a0)) = box21995_13_gram425_run32 := by decide +kernel

private theorem box21995_13_gram425_run : box21995_13_gram424_left.bind (run row21995Orientation.signs 63 0xa352a5b1a271a23171baa3b8a18771a4a194b7a3a893a132a2b174919781a3b0a1b0946074baa3b87194a094a85460b2a5b154b140b18491a0919781b4a0b690b460946084ba74baa1b9a164a5b3a2b3815360b2b73240b191b061b0b690a690b460a0b9a3b8738598b385b3b253a8b2a0b260b240b1b351b251b051b460) = box21995_13_gram425_run32 :=
  run_from_eq row21995Orientation.signs 32 31 0xa352a5b1a271a23171baa3b8a18771a4a194b7a3a893a132a2b174919781a3b0a1b0946074baa3b87194a094a85460b2a5b154b140b18491a0919781b4a0b690b460946084ba74baa1b9a164a5b3a2b3815360b2b73240b191b061b0b690a690b460a0b9a3b8738598b385b3b253a8b2a0b260b240b1b351b251b051b460 box21995_13_gram425_run0_eq (box21995_13_gram425_run32_eq)

def box21995_13_gram425 : Tree 12 := .close 63 0xa352a5b1a271a23171baa3b8a18771a4a194b7a3a893a132a2b174919781a3b0a1b0946074baa3b87194a094a85460b2a5b154b140b18491a0919781b4a0b690b460946084ba74baa1b9a164a5b3a2b3815360b2b73240b191b061b0b690a690b460a0b9a3b8738598b385b3b253a8b2a0b260b240b1b351b251b051b460
private theorem box21995_13_gram425_checked : box21995_13_gram425.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram424_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram425_run (by decide +kernel)

private def box21995_13_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram424_right.bind (run row21995Orientation.signs 32 0xa072a2b1a0b1a27171baa194a164a6909460a1b9a2b360b2b73240b1a09191b061b0b4a0b690b460b720a1b9a0b9a3b8738585b3b253a0b260b240b1b351b251b05191b0))).map Grid.toRows)
private def box21995_13_gram426_run0 : Option (Grid 12) := box21995_13_gram426_run0Rows.map Grid.ofRows
private theorem box21995_13_gram426_run0_eq : (box21995_13_gram424_right.bind (run row21995Orientation.signs 32 0xa072a2b1a0b1a27171baa194a164a6909460a1b9a2b360b2b73240b1a09191b061b0b4a0b690b460b720a1b9a0b9a3b8738585b3b253a0b260b240b1b351b251b05191b0)) = box21995_13_gram426_run0 := by decide +kernel

private def box21995_13_gram426_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram426_run0.bind (run row21995Orientation.signs 2 0xa072a2b1))).map Grid.toRows)
private def box21995_13_gram426_run32 : Option (Grid 12) := box21995_13_gram426_run32Rows.map Grid.ofRows
private theorem box21995_13_gram426_run32_eq : (box21995_13_gram426_run0.bind (run row21995Orientation.signs 2 0xa072a2b1)) = box21995_13_gram426_run32 := by decide +kernel

private theorem box21995_13_gram426_run : box21995_13_gram424_right.bind (run row21995Orientation.signs 34 0xa072a2b1a0b1a27171baa194a164a6909460a1b9a2b360b2b73240b1a09191b061b0b4a0b690b460b720a1b9a0b9a3b8738585b3b253a0b260b240b1b351b251b05191b0) = box21995_13_gram426_run32 :=
  run_from_eq row21995Orientation.signs 32 2 0xa072a2b1a0b1a27171baa194a164a6909460a1b9a2b360b2b73240b1a09191b061b0b4a0b690b460b720a1b9a0b9a3b8738585b3b253a0b260b240b1b351b251b05191b0 box21995_13_gram426_run0_eq (box21995_13_gram426_run32_eq)

def box21995_13_gram426 : Tree 12 := .close 34 0xa072a2b1a0b1a27171baa194a164a6909460a1b9a2b360b2b73240b1a09191b061b0b4a0b690b460b720a1b9a0b9a3b8738585b3b253a0b260b240b1b351b251b05191b0
private theorem box21995_13_gram426_checked : box21995_13_gram426.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram424_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram426_run (by decide +kernel)

def box21995_13_gram424 : Tree 12 := .split 50 0x40b1b46040b1b46040b1b690b46060b27532713240b1b690b4607385849360b2753240b1435143b0b690b460738560b2753254b140b1b690b4909460908360b2b6907120321097b8738598b380b39083b753b25380537032b351b251b051325021505310 1 11 (117945430268443) box21995_13_gram425 box21995_13_gram426
private theorem box21995_13_gram424_checked : box21995_13_gram424.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram416_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram424_run box21995_13_gram424_left_eq box21995_13_gram424_right_eq box21995_13_gram425_checked box21995_13_gram426_checked

def box21995_13_gram416 : Tree 12 := .split 2 0x98b3b351 0 5 (203589593897830) box21995_13_gram417 box21995_13_gram424
private theorem box21995_13_gram416_checked : box21995_13_gram416.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram415_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram416_run box21995_13_gram416_left_eq box21995_13_gram416_right_eq box21995_13_gram417_checked box21995_13_gram424_checked

private def box21995_13_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram415_right.bind (run row21995Orientation.signs 2 0x98b3b351))).map Grid.toRows)
private def box21995_13_gram427_run0 : Option (Grid 12) := box21995_13_gram427_run0Rows.map Grid.ofRows
private theorem box21995_13_gram427_run0_eq : (box21995_13_gram415_right.bind (run row21995Orientation.signs 2 0x98b3b351)) = box21995_13_gram427_run0 := by decide +kernel

private theorem box21995_13_gram427_run : box21995_13_gram415_right.bind (run row21995Orientation.signs 2 0x98b3b351) = box21995_13_gram427_run0 :=
  box21995_13_gram427_run0_eq

private def box21995_13_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram427_run0 0 0 0 5 (203589593897830) false).map Grid.toRows)
private def box21995_13_gram427_left : Option (Grid 12) := box21995_13_gram427_leftRows.map Grid.ofRows
private theorem box21995_13_gram427_left_eq : splitChild? row21995Orientation.signs box21995_13_gram427_run0 0 0 0 5 (203589593897830) false = box21995_13_gram427_left := by decide +kernel

private def box21995_13_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram427_run0 0 0 0 5 (203589593897830) true).map Grid.toRows)
private def box21995_13_gram427_right : Option (Grid 12) := box21995_13_gram427_rightRows.map Grid.ofRows
private theorem box21995_13_gram427_right_eq : splitChild? row21995Orientation.signs box21995_13_gram427_run0 0 0 0 5 (203589593897830) true = box21995_13_gram427_right := by decide +kernel

private def box21995_13_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram427_left.bind (run row21995Orientation.signs 22 0x705275327132b690738560b27532b69060b2b69071203210738590838053a0b27032b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram428_run0 : Option (Grid 12) := box21995_13_gram428_run0Rows.map Grid.ofRows
private theorem box21995_13_gram428_run0_eq : (box21995_13_gram427_left.bind (run row21995Orientation.signs 22 0x705275327132b690738560b27532b69060b2b69071203210738590838053a0b27032b251b051325021505310)) = box21995_13_gram428_run0 := by decide +kernel

private theorem box21995_13_gram428_run : box21995_13_gram427_left.bind (run row21995Orientation.signs 22 0x705275327132b690738560b27532b69060b2b69071203210738590838053a0b27032b251b051325021505310) = box21995_13_gram428_run0 :=
  box21995_13_gram428_run0_eq

private def box21995_13_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram428_run0 0 0 1 11 (123415923490631) false).map Grid.toRows)
private def box21995_13_gram428_left : Option (Grid 12) := box21995_13_gram428_leftRows.map Grid.ofRows
private theorem box21995_13_gram428_left_eq : splitChild? row21995Orientation.signs box21995_13_gram428_run0 0 0 1 11 (123415923490631) false = box21995_13_gram428_left := by decide +kernel

private def box21995_13_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram428_run0 0 0 1 11 (123415923490631) true).map Grid.toRows)
private def box21995_13_gram428_right : Option (Grid 12) := box21995_13_gram428_rightRows.map Grid.ofRows
private theorem box21995_13_gram428_right_eq : splitChild? row21995Orientation.signs box21995_13_gram428_run0 0 0 1 11 (123415923490631) true = box21995_13_gram428_right := by decide +kernel

private def box21995_13_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram428_left.bind (run row21995Orientation.signs 32 0xb1a7a187a1948132b78194718271b751946074ba71ba40b197a19781b721b4a0b46071baa087a194a8b0a1b0a09460b2a0b140b1a091a1b4b460946040b1b690b46040b1b460815360b240b1b781b690b460a1b998b385b380b3b25360b240b191b0b690b460b720b31060b2b251b051))).map Grid.toRows)
private def box21995_13_gram429_run0 : Option (Grid 12) := box21995_13_gram429_run0Rows.map Grid.ofRows
private theorem box21995_13_gram429_run0_eq : (box21995_13_gram428_left.bind (run row21995Orientation.signs 32 0xb1a7a187a1948132b78194718271b751946074ba71ba40b197a19781b721b4a0b46071baa087a194a8b0a1b0a09460b2a0b140b1a091a1b4b460946040b1b690b46040b1b460815360b240b1b781b690b460a1b998b385b380b3b25360b240b191b0b690b460b720b31060b2b251b051)) = box21995_13_gram429_run0 := by decide +kernel

private def box21995_13_gram429_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram429_run0.bind (run row21995Orientation.signs 24 0xb1a7a187a1948132b78194718271b751946074ba71ba40b197a19781b721b4a0b46071baa087a194a8b0a1b0a09460b2))).map Grid.toRows)
private def box21995_13_gram429_run32 : Option (Grid 12) := box21995_13_gram429_run32Rows.map Grid.ofRows
private theorem box21995_13_gram429_run32_eq : (box21995_13_gram429_run0.bind (run row21995Orientation.signs 24 0xb1a7a187a1948132b78194718271b751946074ba71ba40b197a19781b721b4a0b46071baa087a194a8b0a1b0a09460b2)) = box21995_13_gram429_run32 := by decide +kernel

private theorem box21995_13_gram429_run : box21995_13_gram428_left.bind (run row21995Orientation.signs 56 0xb1a7a187a1948132b78194718271b751946074ba71ba40b197a19781b721b4a0b46071baa087a194a8b0a1b0a09460b2a0b140b1a091a1b4b460946040b1b690b46040b1b460815360b240b1b781b690b460a1b998b385b380b3b25360b240b191b0b690b460b720b31060b2b251b051) = box21995_13_gram429_run32 :=
  run_from_eq row21995Orientation.signs 32 24 0xb1a7a187a1948132b78194718271b751946074ba71ba40b197a19781b721b4a0b46071baa087a194a8b0a1b0a09460b2a0b140b1a091a1b4b460946040b1b690b46040b1b460815360b240b1b781b690b460a1b998b385b380b3b25360b240b191b0b690b460b720b31060b2b251b051 box21995_13_gram429_run0_eq (box21995_13_gram429_run32_eq)

def box21995_13_gram429 : Tree 12 := .close 56 0xb1a7a187a1948132b78194718271b751946074ba71ba40b197a19781b721b4a0b46071baa087a194a8b0a1b0a09460b2a0b140b1a091a1b4b460946040b1b690b46040b1b460815360b240b1b781b690b460a1b998b385b380b3b25360b240b191b0b690b460b720b31060b2b251b051
private theorem box21995_13_gram429_checked : box21995_13_gram429.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram428_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram429_run (by decide +kernel)

private def box21995_13_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram428_right.bind (run row21995Orientation.signs 32 0xa18771a5a87575328132a5b1a871a5718271732171baa18771a4a194a5b3a89374919781a9b0a3b0a1909460b72074ba70a9a3b8a0977194a094a854a5b154b140b18491a0919781b460946084ba74ba8475a1b4719460b240b174919781b690b460946074baa5b3815360b240b1b690b460b720a3b9a1b998b385b3b25360b2409191b0b6909460b31097b898b3a8b260b240b1b351b251b051b460))).map Grid.toRows)
private def box21995_13_gram430_run0 : Option (Grid 12) := box21995_13_gram430_run0Rows.map Grid.ofRows
private theorem box21995_13_gram430_run0_eq : (box21995_13_gram428_right.bind (run row21995Orientation.signs 32 0xa18771a5a87575328132a5b1a871a5718271732171baa18771a4a194a5b3a89374919781a9b0a3b0a1909460b72074ba70a9a3b8a0977194a094a854a5b154b140b18491a0919781b460946084ba74ba8475a1b4719460b240b174919781b690b460946074baa5b3815360b240b1b690b460b720a3b9a1b998b385b3b25360b2409191b0b6909460b31097b898b3a8b260b240b1b351b251b051b460)) = box21995_13_gram430_run0 := by decide +kernel

private def box21995_13_gram430_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram430_run0.bind (run row21995Orientation.signs 32 0xa18771a5a87575328132a5b1a871a5718271732171baa18771a4a194a5b3a89374919781a9b0a3b0a1909460b72074ba70a9a3b8a0977194a094a854a5b154b140b18491a0919781b460946084ba74ba8475a1b4719460b240b17491))).map Grid.toRows)
private def box21995_13_gram430_run32 : Option (Grid 12) := box21995_13_gram430_run32Rows.map Grid.ofRows
private theorem box21995_13_gram430_run32_eq : (box21995_13_gram430_run0.bind (run row21995Orientation.signs 32 0xa18771a5a87575328132a5b1a871a5718271732171baa18771a4a194a5b3a89374919781a9b0a3b0a1909460b72074ba70a9a3b8a0977194a094a854a5b154b140b18491a0919781b460946084ba74ba8475a1b4719460b240b17491)) = box21995_13_gram430_run32 := by decide +kernel

private def box21995_13_gram430_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram430_run32.bind (run row21995Orientation.signs 14 0xa18771a5a87575328132a5b1a871a5718271732171baa18771a4a194))).map Grid.toRows)
private def box21995_13_gram430_run64 : Option (Grid 12) := box21995_13_gram430_run64Rows.map Grid.ofRows
private theorem box21995_13_gram430_run64_eq : (box21995_13_gram430_run32.bind (run row21995Orientation.signs 14 0xa18771a5a87575328132a5b1a871a5718271732171baa18771a4a194)) = box21995_13_gram430_run64 := by decide +kernel

private theorem box21995_13_gram430_run : box21995_13_gram428_right.bind (run row21995Orientation.signs 78 0xa18771a5a87575328132a5b1a871a5718271732171baa18771a4a194a5b3a89374919781a9b0a3b0a1909460b72074ba70a9a3b8a0977194a094a854a5b154b140b18491a0919781b460946084ba74ba8475a1b4719460b240b174919781b690b460946074baa5b3815360b240b1b690b460b720a3b9a1b998b385b3b25360b2409191b0b6909460b31097b898b3a8b260b240b1b351b251b051b460) = box21995_13_gram430_run64 :=
  run_from_eq row21995Orientation.signs 32 46 0xa18771a5a87575328132a5b1a871a5718271732171baa18771a4a194a5b3a89374919781a9b0a3b0a1909460b72074ba70a9a3b8a0977194a094a854a5b154b140b18491a0919781b460946084ba74ba8475a1b4719460b240b174919781b690b460946074baa5b3815360b240b1b690b460b720a3b9a1b998b385b3b25360b2409191b0b6909460b31097b898b3a8b260b240b1b351b251b051b460 box21995_13_gram430_run0_eq (run_from_eq row21995Orientation.signs 32 14 0xa18771a5a87575328132a5b1a871a5718271732171baa18771a4a194a5b3a89374919781a9b0a3b0a1909460b72074ba70a9a3b8a0977194a094a854a5b154b140b18491a0919781b460946084ba74ba8475a1b4719460b240b17491 box21995_13_gram430_run32_eq (box21995_13_gram430_run64_eq))

def box21995_13_gram430 : Tree 12 := .close 78 0xa18771a5a87575328132a5b1a871a5718271732171baa18771a4a194a5b3a89374919781a9b0a3b0a1909460b72074ba70a9a3b8a0977194a094a854a5b154b140b18491a0919781b460946084ba74ba8475a1b4719460b240b174919781b690b460946074baa5b3815360b240b1b690b460b720a3b9a1b998b385b3b25360b2409191b0b6909460b31097b898b3a8b260b240b1b351b251b051b460
private theorem box21995_13_gram430_checked : box21995_13_gram430.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram428_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram430_run (by decide +kernel)

def box21995_13_gram428 : Tree 12 := .split 22 0x705275327132b690738560b27532b69060b2b69071203210738590838053a0b27032b251b051325021505310 1 11 (123415923490631) box21995_13_gram429 box21995_13_gram430
private theorem box21995_13_gram428_checked : box21995_13_gram428.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram427_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram428_run box21995_13_gram428_left_eq box21995_13_gram428_right_eq box21995_13_gram429_checked box21995_13_gram430_checked

private def box21995_13_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram427_right.bind (run row21995Orientation.signs 32 0xa072a2b1a0b1a27171baa18771a4a194b753a2b174919781a8b0a1909460a094a09140919460b72074ba7385a164b75360b27052753271324091b690a690b460946060b2a091409191b061b0b6909460a1b9a0b997b873859083b7538153a0b260b291b0b6907120321098b385b380b39083b25380537032b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram431_run0 : Option (Grid 12) := box21995_13_gram431_run0Rows.map Grid.ofRows
private theorem box21995_13_gram431_run0_eq : (box21995_13_gram427_right.bind (run row21995Orientation.signs 32 0xa072a2b1a0b1a27171baa18771a4a194b753a2b174919781a8b0a1909460a094a09140919460b72074ba7385a164b75360b27052753271324091b690a690b460946060b2a091409191b061b0b6909460a1b9a0b997b873859083b7538153a0b260b291b0b6907120321098b385b380b39083b25380537032b351b251b051325021505310)) = box21995_13_gram431_run0 := by decide +kernel

private def box21995_13_gram431_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram431_run0.bind (run row21995Orientation.signs 32 0xa072a2b1a0b1a27171baa18771a4a194b753a2b174919781a8b0a1909460a094a09140919460b72074ba7385a164b75360b27052753271324091b690a690b460946060b2))).map Grid.toRows)
private def box21995_13_gram431_run32 : Option (Grid 12) := box21995_13_gram431_run32Rows.map Grid.ofRows
private theorem box21995_13_gram431_run32_eq : (box21995_13_gram431_run0.bind (run row21995Orientation.signs 32 0xa072a2b1a0b1a27171baa18771a4a194b753a2b174919781a8b0a1909460a094a09140919460b72074ba7385a164b75360b27052753271324091b690a690b460946060b2)) = box21995_13_gram431_run32 := by decide +kernel

private def box21995_13_gram431_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram431_run32.bind (run row21995Orientation.signs 2 0xa072a2b1))).map Grid.toRows)
private def box21995_13_gram431_run64 : Option (Grid 12) := box21995_13_gram431_run64Rows.map Grid.ofRows
private theorem box21995_13_gram431_run64_eq : (box21995_13_gram431_run32.bind (run row21995Orientation.signs 2 0xa072a2b1)) = box21995_13_gram431_run64 := by decide +kernel

private theorem box21995_13_gram431_run : box21995_13_gram427_right.bind (run row21995Orientation.signs 66 0xa072a2b1a0b1a27171baa18771a4a194b753a2b174919781a8b0a1909460a094a09140919460b72074ba7385a164b75360b27052753271324091b690a690b460946060b2a091409191b061b0b6909460a1b9a0b997b873859083b7538153a0b260b291b0b6907120321098b385b380b39083b25380537032b351b251b051325021505310) = box21995_13_gram431_run64 :=
  run_from_eq row21995Orientation.signs 32 34 0xa072a2b1a0b1a27171baa18771a4a194b753a2b174919781a8b0a1909460a094a09140919460b72074ba7385a164b75360b27052753271324091b690a690b460946060b2a091409191b061b0b6909460a1b9a0b997b873859083b7538153a0b260b291b0b6907120321098b385b380b39083b25380537032b351b251b051325021505310 box21995_13_gram431_run0_eq (run_from_eq row21995Orientation.signs 32 2 0xa072a2b1a0b1a27171baa18771a4a194b753a2b174919781a8b0a1909460a094a09140919460b72074ba7385a164b75360b27052753271324091b690a690b460946060b2 box21995_13_gram431_run32_eq (box21995_13_gram431_run64_eq))

def box21995_13_gram431 : Tree 12 := .close 66 0xa072a2b1a0b1a27171baa18771a4a194b753a2b174919781a8b0a1909460a094a09140919460b72074ba7385a164b75360b27052753271324091b690a690b460946060b2a091409191b061b0b6909460a1b9a0b997b873859083b7538153a0b260b291b0b6907120321098b385b380b39083b25380537032b351b251b051325021505310
private theorem box21995_13_gram431_checked : box21995_13_gram431.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram427_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram431_run (by decide +kernel)

def box21995_13_gram427 : Tree 12 := .split 2 0x98b3b351 0 5 (203589593897830) box21995_13_gram428 box21995_13_gram431
private theorem box21995_13_gram427_checked : box21995_13_gram427.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram415_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram427_run box21995_13_gram427_left_eq box21995_13_gram427_right_eq box21995_13_gram428_checked box21995_13_gram431_checked

def box21995_13_gram415 : Tree 12 := .split 1 0x7385 1 11 (120680676879537) box21995_13_gram416 box21995_13_gram427
theorem box21995_13_gram415_checked : box21995_13_gram415.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram391_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram415_run box21995_13_gram415_left_eq box21995_13_gram415_right_eq box21995_13_gram416_checked box21995_13_gram427_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
