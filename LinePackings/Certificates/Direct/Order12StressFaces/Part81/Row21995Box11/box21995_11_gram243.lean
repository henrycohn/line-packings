module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box11.Bounds

/-! # Gram checks for row 21995 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_11_gram243_run : box21995_11_gram242_left.bind (run row21995Orientation.signs 0 0x0) = box21995_11_gram242_left :=
  run_from_zero row21995Orientation.signs 0 box21995_11_gram242_left

private def box21995_11_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram242_left 0 0 0 5 (197479361566427) false).map Grid.toRows)
private def box21995_11_gram243_left : Option (Grid 12) := box21995_11_gram243_leftRows.map Grid.ofRows
private theorem box21995_11_gram243_left_eq : splitChild? row21995Orientation.signs box21995_11_gram242_left 0 0 0 5 (197479361566427) false = box21995_11_gram243_left := by decide +kernel

private def box21995_11_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram242_left 0 0 0 5 (197479361566427) true).map Grid.toRows)
private def box21995_11_gram243_right : Option (Grid 12) := box21995_11_gram243_rightRows.map Grid.ofRows
private theorem box21995_11_gram243_right_eq : splitChild? row21995Orientation.signs box21995_11_gram242_left 0 0 0 5 (197479361566427) true = box21995_11_gram243_right := by decide +kernel

private def box21995_11_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram243_left.bind (run row21995Orientation.signs 1 0x7385))).map Grid.toRows)
private def box21995_11_gram244_run0 : Option (Grid 12) := box21995_11_gram244_run0Rows.map Grid.ofRows
private theorem box21995_11_gram244_run0_eq : (box21995_11_gram243_left.bind (run row21995Orientation.signs 1 0x7385)) = box21995_11_gram244_run0 := by decide +kernel

private theorem box21995_11_gram244_run : box21995_11_gram243_left.bind (run row21995Orientation.signs 1 0x7385) = box21995_11_gram244_run0 :=
  box21995_11_gram244_run0_eq

private def box21995_11_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram244_run0 0 0 1 11 (120649808104178) false).map Grid.toRows)
private def box21995_11_gram244_left : Option (Grid 12) := box21995_11_gram244_leftRows.map Grid.ofRows
private theorem box21995_11_gram244_left_eq : splitChild? row21995Orientation.signs box21995_11_gram244_run0 0 0 1 11 (120649808104178) false = box21995_11_gram244_left := by decide +kernel

private def box21995_11_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram244_run0 0 0 1 11 (120649808104178) true).map Grid.toRows)
private def box21995_11_gram244_right : Option (Grid 12) := box21995_11_gram244_rightRows.map Grid.ofRows
private theorem box21995_11_gram244_right_eq : splitChild? row21995Orientation.signs box21995_11_gram244_run0 0 0 1 11 (120649808104178) true = box21995_11_gram244_right := by decide +kernel

private theorem box21995_11_gram245_run : box21995_11_gram244_left.bind (run row21995Orientation.signs 0 0x0) = box21995_11_gram244_left :=
  run_from_zero row21995Orientation.signs 0 box21995_11_gram244_left

private def box21995_11_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram244_left 0 0 0 5 (192108485338787) false).map Grid.toRows)
private def box21995_11_gram245_left : Option (Grid 12) := box21995_11_gram245_leftRows.map Grid.ofRows
private theorem box21995_11_gram245_left_eq : splitChild? row21995Orientation.signs box21995_11_gram244_left 0 0 0 5 (192108485338787) false = box21995_11_gram245_left := by decide +kernel

private def box21995_11_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram244_left 0 0 0 5 (192108485338787) true).map Grid.toRows)
private def box21995_11_gram245_right : Option (Grid 12) := box21995_11_gram245_rightRows.map Grid.ofRows
private theorem box21995_11_gram245_right_eq : splitChild? row21995Orientation.signs box21995_11_gram244_left 0 0 0 5 (192108485338787) true = box21995_11_gram245_right := by decide +kernel

private def box21995_11_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram245_left.bind (run row21995Orientation.signs 22 0xb690b46060b275327132b690738560b2b69060b27032b69071203210908380537032b251b051325021505310))).map Grid.toRows)
private def box21995_11_gram246_run0 : Option (Grid 12) := box21995_11_gram246_run0Rows.map Grid.ofRows
private theorem box21995_11_gram246_run0_eq : (box21995_11_gram245_left.bind (run row21995Orientation.signs 22 0xb690b46060b275327132b690738560b2b69060b27032b69071203210908380537032b251b051325021505310)) = box21995_11_gram246_run0 := by decide +kernel

private theorem box21995_11_gram246_run : box21995_11_gram245_left.bind (run row21995Orientation.signs 22 0xb690b46060b275327132b690738560b2b69060b27032b69071203210908380537032b251b051325021505310) = box21995_11_gram246_run0 :=
  box21995_11_gram246_run0_eq

private def box21995_11_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram246_run0 0 0 1 11 (117851165818911) false).map Grid.toRows)
private def box21995_11_gram246_left : Option (Grid 12) := box21995_11_gram246_leftRows.map Grid.ofRows
private theorem box21995_11_gram246_left_eq : splitChild? row21995Orientation.signs box21995_11_gram246_run0 0 0 1 11 (117851165818911) false = box21995_11_gram246_left := by decide +kernel

private def box21995_11_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram246_run0 0 0 1 11 (117851165818911) true).map Grid.toRows)
private def box21995_11_gram246_right : Option (Grid 12) := box21995_11_gram246_rightRows.map Grid.ofRows
private theorem box21995_11_gram246_right_eq : splitChild? row21995Orientation.signs box21995_11_gram246_run0 0 0 1 11 (117851165818911) true = box21995_11_gram246_right := by decide +kernel

private def box21995_11_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram246_left.bind (run row21995Orientation.signs 32 0xb0a7a097a0b470b4b7a4a06440b174919781b7419741a6b0b4a0b46074baa097a0877194a8b240b1b7419741b690b460946074ba97b860b2b73240b191b0b690b460b720b310738598b385b3a0b260b240b1b351b251b051))).map Grid.toRows)
private def box21995_11_gram247_run0 : Option (Grid 12) := box21995_11_gram247_run0Rows.map Grid.ofRows
private theorem box21995_11_gram247_run0_eq : (box21995_11_gram246_left.bind (run row21995Orientation.signs 32 0xb0a7a097a0b470b4b7a4a06440b174919781b7419741a6b0b4a0b46074baa097a0877194a8b240b1b7419741b690b460946074ba97b860b2b73240b191b0b690b460b720b310738598b385b3a0b260b240b1b351b251b051)) = box21995_11_gram247_run0 := by decide +kernel

private def box21995_11_gram247_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram247_run0.bind (run row21995Orientation.signs 12 0xb0a7a097a0b470b4b7a4a06440b174919781b7419741a6b0))).map Grid.toRows)
private def box21995_11_gram247_run32 : Option (Grid 12) := box21995_11_gram247_run32Rows.map Grid.ofRows
private theorem box21995_11_gram247_run32_eq : (box21995_11_gram247_run0.bind (run row21995Orientation.signs 12 0xb0a7a097a0b470b4b7a4a06440b174919781b7419741a6b0)) = box21995_11_gram247_run32 := by decide +kernel

private theorem box21995_11_gram247_run : box21995_11_gram246_left.bind (run row21995Orientation.signs 44 0xb0a7a097a0b470b4b7a4a06440b174919781b7419741a6b0b4a0b46074baa097a0877194a8b240b1b7419741b690b460946074ba97b860b2b73240b191b0b690b460b720b310738598b385b3a0b260b240b1b351b251b051) = box21995_11_gram247_run32 :=
  run_from_eq row21995Orientation.signs 32 12 0xb0a7a097a0b470b4b7a4a06440b174919781b7419741a6b0b4a0b46074baa097a0877194a8b240b1b7419741b690b460946074ba97b860b2b73240b191b0b690b460b720b310738598b385b3a0b260b240b1b351b251b051 box21995_11_gram247_run0_eq (box21995_11_gram247_run32_eq)

def box21995_11_gram247 : Tree 12 := .close 44 0xb0a7a097a0b470b4b7a4a06440b174919781b7419741a6b0b4a0b46074baa097a0877194a8b240b1b7419741b690b460946074ba97b860b2b73240b191b0b690b460b720b310738598b385b3a0b260b240b1b351b251b051
private theorem box21995_11_gram247_checked : box21995_11_gram247.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram246_left = true :=
  Tree.checkToFrom_close_eq box21995_11_gram247_run (by decide +kernel)

private def box21995_11_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram246_right.bind (run row21995Orientation.signs 32 0x8074706480b3764242b140b17691849174919781847161b0b4a0b460946074baa097a08784757194a8b240b1849174915471b7419741b690b460946074ba97b860b2b73254b140b1749191b0b690b4609460b720b31097b8738598b385b360b2b73240b1b351b251b051))).map Grid.toRows)
private def box21995_11_gram248_run0 : Option (Grid 12) := box21995_11_gram248_run0Rows.map Grid.ofRows
private theorem box21995_11_gram248_run0_eq : (box21995_11_gram246_right.bind (run row21995Orientation.signs 32 0x8074706480b3764242b140b17691849174919781847161b0b4a0b460946074baa097a08784757194a8b240b1849174915471b7419741b690b460946074ba97b860b2b73254b140b1749191b0b690b4609460b720b31097b8738598b385b360b2b73240b1b351b251b051)) = box21995_11_gram248_run0 := by decide +kernel

private def box21995_11_gram248_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram248_run0.bind (run row21995Orientation.signs 21 0x8074706480b3764242b140b17691849174919781847161b0b4a0b460946074baa097a08784757194a8b2))).map Grid.toRows)
private def box21995_11_gram248_run32 : Option (Grid 12) := box21995_11_gram248_run32Rows.map Grid.ofRows
private theorem box21995_11_gram248_run32_eq : (box21995_11_gram248_run0.bind (run row21995Orientation.signs 21 0x8074706480b3764242b140b17691849174919781847161b0b4a0b460946074baa097a08784757194a8b2)) = box21995_11_gram248_run32 := by decide +kernel

private theorem box21995_11_gram248_run : box21995_11_gram246_right.bind (run row21995Orientation.signs 53 0x8074706480b3764242b140b17691849174919781847161b0b4a0b460946074baa097a08784757194a8b240b1849174915471b7419741b690b460946074ba97b860b2b73254b140b1749191b0b690b4609460b720b31097b8738598b385b360b2b73240b1b351b251b051) = box21995_11_gram248_run32 :=
  run_from_eq row21995Orientation.signs 32 21 0x8074706480b3764242b140b17691849174919781847161b0b4a0b460946074baa097a08784757194a8b240b1849174915471b7419741b690b460946074ba97b860b2b73254b140b1749191b0b690b4609460b720b31097b8738598b385b360b2b73240b1b351b251b051 box21995_11_gram248_run0_eq (box21995_11_gram248_run32_eq)

def box21995_11_gram248 : Tree 12 := .close 53 0x8074706480b3764242b140b17691849174919781847161b0b4a0b460946074baa097a08784757194a8b240b1849174915471b7419741b690b460946074ba97b860b2b73254b140b1749191b0b690b4609460b720b31097b8738598b385b360b2b73240b1b351b251b051
private theorem box21995_11_gram248_checked : box21995_11_gram248.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram246_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram248_run (by decide +kernel)

def box21995_11_gram246 : Tree 12 := .split 22 0xb690b46060b275327132b690738560b2b69060b27032b69071203210908380537032b251b051325021505310 1 11 (117851165818911) box21995_11_gram247 box21995_11_gram248
private theorem box21995_11_gram246_checked : box21995_11_gram246.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram245_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram246_run box21995_11_gram246_left_eq box21995_11_gram246_right_eq box21995_11_gram247_checked box21995_11_gram248_checked

private def box21995_11_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram245_right.bind (run row21995Orientation.signs 32 0x40b1b46040b1b46040b1b46040b1b69060b2b690b46060b27532b690738560b275327132b690738560b2b6907120321097b890838053b7327032b351b251b051325021505310))).map Grid.toRows)
private def box21995_11_gram249_run0 : Option (Grid 12) := box21995_11_gram249_run0Rows.map Grid.ofRows
private theorem box21995_11_gram249_run0_eq : (box21995_11_gram245_right.bind (run row21995Orientation.signs 32 0x40b1b46040b1b46040b1b46040b1b69060b2b690b46060b27532b690738560b275327132b690738560b2b6907120321097b890838053b7327032b351b251b051325021505310)) = box21995_11_gram249_run0 := by decide +kernel

private def box21995_11_gram249_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram249_run0.bind (run row21995Orientation.signs 3 0x40b1b46040b1))).map Grid.toRows)
private def box21995_11_gram249_run32 : Option (Grid 12) := box21995_11_gram249_run32Rows.map Grid.ofRows
private theorem box21995_11_gram249_run32_eq : (box21995_11_gram249_run0.bind (run row21995Orientation.signs 3 0x40b1b46040b1)) = box21995_11_gram249_run32 := by decide +kernel

private theorem box21995_11_gram249_run : box21995_11_gram245_right.bind (run row21995Orientation.signs 35 0x40b1b46040b1b46040b1b46040b1b69060b2b690b46060b27532b690738560b275327132b690738560b2b6907120321097b890838053b7327032b351b251b051325021505310) = box21995_11_gram249_run32 :=
  run_from_eq row21995Orientation.signs 32 3 0x40b1b46040b1b46040b1b46040b1b69060b2b690b46060b27532b690738560b275327132b690738560b2b6907120321097b890838053b7327032b351b251b051325021505310 box21995_11_gram249_run0_eq (box21995_11_gram249_run32_eq)

private def box21995_11_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram249_run32 0 0 1 11 (117851165818911) false).map Grid.toRows)
private def box21995_11_gram249_left : Option (Grid 12) := box21995_11_gram249_leftRows.map Grid.ofRows
private theorem box21995_11_gram249_left_eq : splitChild? row21995Orientation.signs box21995_11_gram249_run32 0 0 1 11 (117851165818911) false = box21995_11_gram249_left := by decide +kernel

private def box21995_11_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram249_run32 0 0 1 11 (117851165818911) true).map Grid.toRows)
private def box21995_11_gram249_right : Option (Grid 12) := box21995_11_gram249_rightRows.map Grid.ofRows
private theorem box21995_11_gram249_right_eq : splitChild? row21995Orientation.signs box21995_11_gram249_run32 0 0 1 11 (117851165818911) true = box21995_11_gram249_right := by decide +kernel

private def box21995_11_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram249_left.bind (run row21995Orientation.signs 32 0x91a797a4a194719491747491978194719741946074ba97b8a1b47194815360b240b1b741b690b460946074ba97b898b385b360b2b73240b1749191b0b690b4609460b720b310738585b360b240b1b351b251b051b460))).map Grid.toRows)
private def box21995_11_gram250_run0 : Option (Grid 12) := box21995_11_gram250_run0Rows.map Grid.ofRows
private theorem box21995_11_gram250_run0_eq : (box21995_11_gram249_left.bind (run row21995Orientation.signs 32 0x91a797a4a194719491747491978194719741946074ba97b8a1b47194815360b240b1b741b690b460946074ba97b898b385b360b2b73240b1749191b0b690b4609460b720b310738585b360b240b1b351b251b051b460)) = box21995_11_gram250_run0 := by decide +kernel

private def box21995_11_gram250_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram250_run0.bind (run row21995Orientation.signs 11 0x91a797a4a194719491747491978194719741946074ba))).map Grid.toRows)
private def box21995_11_gram250_run32 : Option (Grid 12) := box21995_11_gram250_run32Rows.map Grid.ofRows
private theorem box21995_11_gram250_run32_eq : (box21995_11_gram250_run0.bind (run row21995Orientation.signs 11 0x91a797a4a194719491747491978194719741946074ba)) = box21995_11_gram250_run32 := by decide +kernel

private theorem box21995_11_gram250_run : box21995_11_gram249_left.bind (run row21995Orientation.signs 43 0x91a797a4a194719491747491978194719741946074ba97b8a1b47194815360b240b1b741b690b460946074ba97b898b385b360b2b73240b1749191b0b690b4609460b720b310738585b360b240b1b351b251b051b460) = box21995_11_gram250_run32 :=
  run_from_eq row21995Orientation.signs 32 11 0x91a797a4a194719491747491978194719741946074ba97b8a1b47194815360b240b1b741b690b460946074ba97b898b385b360b2b73240b1749191b0b690b4609460b720b310738585b360b240b1b351b251b051b460 box21995_11_gram250_run0_eq (box21995_11_gram250_run32_eq)

def box21995_11_gram250 : Tree 12 := .close 43 0x91a797a4a194719491747491978194719741946074ba97b8a1b47194815360b240b1b741b690b460946074ba97b898b385b360b2b73240b1749191b0b690b4609460b720b310738585b360b240b1b351b251b051b460
private theorem box21995_11_gram250_checked : box21995_11_gram250.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram249_left = true :=
  Tree.checkToFrom_close_eq box21995_11_gram250_run (by decide +kernel)

private def box21995_11_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram249_right.bind (run row21995Orientation.signs 32 0xb783734242b174914351b741b341b4a0b460431074ba40ba73b8a097a08754b140b1a09197814351b7419741b690b460946074baa1b97194a8b260b2b73254b140b1978191b0b690b4609460b31074ba738598b385b3a0b260b2b73240b1b351b251b051))).map Grid.toRows)
private def box21995_11_gram251_run0 : Option (Grid 12) := box21995_11_gram251_run0Rows.map Grid.ofRows
private theorem box21995_11_gram251_run0_eq : (box21995_11_gram249_right.bind (run row21995Orientation.signs 32 0xb783734242b174914351b741b341b4a0b460431074ba40ba73b8a097a08754b140b1a09197814351b7419741b690b460946074baa1b97194a8b260b2b73254b140b1978191b0b690b4609460b31074ba738598b385b3a0b260b2b73240b1b351b251b051)) = box21995_11_gram251_run0 := by decide +kernel

private def box21995_11_gram251_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram251_run0.bind (run row21995Orientation.signs 18 0xb783734242b174914351b741b341b4a0b460431074ba40ba73b8a097a08754b140b1a091))).map Grid.toRows)
private def box21995_11_gram251_run32 : Option (Grid 12) := box21995_11_gram251_run32Rows.map Grid.ofRows
private theorem box21995_11_gram251_run32_eq : (box21995_11_gram251_run0.bind (run row21995Orientation.signs 18 0xb783734242b174914351b741b341b4a0b460431074ba40ba73b8a097a08754b140b1a091)) = box21995_11_gram251_run32 := by decide +kernel

private theorem box21995_11_gram251_run : box21995_11_gram249_right.bind (run row21995Orientation.signs 50 0xb783734242b174914351b741b341b4a0b460431074ba40ba73b8a097a08754b140b1a09197814351b7419741b690b460946074baa1b97194a8b260b2b73254b140b1978191b0b690b4609460b31074ba738598b385b3a0b260b2b73240b1b351b251b051) = box21995_11_gram251_run32 :=
  run_from_eq row21995Orientation.signs 32 18 0xb783734242b174914351b741b341b4a0b460431074ba40ba73b8a097a08754b140b1a09197814351b7419741b690b460946074baa1b97194a8b260b2b73254b140b1978191b0b690b4609460b31074ba738598b385b3a0b260b2b73240b1b351b251b051 box21995_11_gram251_run0_eq (box21995_11_gram251_run32_eq)

def box21995_11_gram251 : Tree 12 := .close 50 0xb783734242b174914351b741b341b4a0b460431074ba40ba73b8a097a08754b140b1a09197814351b7419741b690b460946074baa1b97194a8b260b2b73254b140b1978191b0b690b4609460b31074ba738598b385b3a0b260b2b73240b1b351b251b051
private theorem box21995_11_gram251_checked : box21995_11_gram251.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram249_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram251_run (by decide +kernel)

def box21995_11_gram249 : Tree 12 := .split 35 0x40b1b46040b1b46040b1b46040b1b69060b2b690b46060b27532b690738560b275327132b690738560b2b6907120321097b890838053b7327032b351b251b051325021505310 1 11 (117851165818911) box21995_11_gram250 box21995_11_gram251
private theorem box21995_11_gram249_checked : box21995_11_gram249.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram245_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram249_run box21995_11_gram249_left_eq box21995_11_gram249_right_eq box21995_11_gram250_checked box21995_11_gram251_checked

def box21995_11_gram245 : Tree 12 := .split 0 0x0 0 5 (192108485338787) box21995_11_gram246 box21995_11_gram249
private theorem box21995_11_gram245_checked : box21995_11_gram245.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram244_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram245_run box21995_11_gram245_left_eq box21995_11_gram245_right_eq box21995_11_gram246_checked box21995_11_gram249_checked

private def box21995_11_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram244_right.bind (run row21995Orientation.signs 4 0xa1b991b0b690b051))).map Grid.toRows)
private def box21995_11_gram252_run0 : Option (Grid 12) := box21995_11_gram252_run0Rows.map Grid.ofRows
private theorem box21995_11_gram252_run0_eq : (box21995_11_gram244_right.bind (run row21995Orientation.signs 4 0xa1b991b0b690b051)) = box21995_11_gram252_run0 := by decide +kernel

private theorem box21995_11_gram252_run : box21995_11_gram244_right.bind (run row21995Orientation.signs 4 0xa1b991b0b690b051) = box21995_11_gram252_run0 :=
  box21995_11_gram252_run0_eq

private def box21995_11_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram252_run0 0 0 0 5 (192108485338787) false).map Grid.toRows)
private def box21995_11_gram252_left : Option (Grid 12) := box21995_11_gram252_leftRows.map Grid.ofRows
private theorem box21995_11_gram252_left_eq : splitChild? row21995Orientation.signs box21995_11_gram252_run0 0 0 0 5 (192108485338787) false = box21995_11_gram252_left := by decide +kernel

private def box21995_11_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram252_run0 0 0 0 5 (192108485338787) true).map Grid.toRows)
private def box21995_11_gram252_right : Option (Grid 12) := box21995_11_gram252_rightRows.map Grid.ofRows
private theorem box21995_11_gram252_right_eq : splitChild? row21995Orientation.signs box21995_11_gram252_run0 0 0 0 5 (192108485338787) true = box21995_11_gram252_right := by decide +kernel

private def box21995_11_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram252_left.bind (run row21995Orientation.signs 32 0xa174a1646172746242b17691978198719741a6b0b4a0b460946074ba71baa097a0b4b7a461a4a194a164a06440b174919781b7419741a6b094b0a1b0b4a0b460946074baa197a09771944091978194719741b690b460946074ba719460b27052b7324091b690b460946074ba738561b260b240919781b690b460946060b2b732753271327032a09191b0b6907120321097b8738598b390838053a0b260b2b7327032b351b251b051325021505310))).map Grid.toRows)
private def box21995_11_gram253_run0 : Option (Grid 12) := box21995_11_gram253_run0Rows.map Grid.ofRows
private theorem box21995_11_gram253_run0_eq : (box21995_11_gram252_left.bind (run row21995Orientation.signs 32 0xa174a1646172746242b17691978198719741a6b0b4a0b460946074ba71baa097a0b4b7a461a4a194a164a06440b174919781b7419741a6b094b0a1b0b4a0b460946074baa197a09771944091978194719741b690b460946074ba719460b27052b7324091b690b460946074ba738561b260b240919781b690b460946060b2b732753271327032a09191b0b6907120321097b8738598b390838053a0b260b2b7327032b351b251b051325021505310)) = box21995_11_gram253_run0 := by decide +kernel

private def box21995_11_gram253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram253_run0.bind (run row21995Orientation.signs 32 0xa174a1646172746242b17691978198719741a6b0b4a0b460946074ba71baa097a0b4b7a461a4a194a164a06440b174919781b7419741a6b094b0a1b0b4a0b460946074baa197a09771944091978194719741b690b460946074ba719460b27052b7324091b690b460946074ba7385))).map Grid.toRows)
private def box21995_11_gram253_run32 : Option (Grid 12) := box21995_11_gram253_run32Rows.map Grid.ofRows
private theorem box21995_11_gram253_run32_eq : (box21995_11_gram253_run0.bind (run row21995Orientation.signs 32 0xa174a1646172746242b17691978198719741a6b0b4a0b460946074ba71baa097a0b4b7a461a4a194a164a06440b174919781b7419741a6b094b0a1b0b4a0b460946074baa197a09771944091978194719741b690b460946074ba719460b27052b7324091b690b460946074ba7385)) = box21995_11_gram253_run32 := by decide +kernel

private def box21995_11_gram253_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram253_run32.bind (run row21995Orientation.signs 23 0xa174a1646172746242b17691978198719741a6b0b4a0b460946074ba71baa097a0b4b7a461a4a194a164a06440b1))).map Grid.toRows)
private def box21995_11_gram253_run64 : Option (Grid 12) := box21995_11_gram253_run64Rows.map Grid.ofRows
private theorem box21995_11_gram253_run64_eq : (box21995_11_gram253_run32.bind (run row21995Orientation.signs 23 0xa174a1646172746242b17691978198719741a6b0b4a0b460946074ba71baa097a0b4b7a461a4a194a164a06440b1)) = box21995_11_gram253_run64 := by decide +kernel

private theorem box21995_11_gram253_run : box21995_11_gram252_left.bind (run row21995Orientation.signs 87 0xa174a1646172746242b17691978198719741a6b0b4a0b460946074ba71baa097a0b4b7a461a4a194a164a06440b174919781b7419741a6b094b0a1b0b4a0b460946074baa197a09771944091978194719741b690b460946074ba719460b27052b7324091b690b460946074ba738561b260b240919781b690b460946060b2b732753271327032a09191b0b6907120321097b8738598b390838053a0b260b2b7327032b351b251b051325021505310) = box21995_11_gram253_run64 :=
  run_from_eq row21995Orientation.signs 32 55 0xa174a1646172746242b17691978198719741a6b0b4a0b460946074ba71baa097a0b4b7a461a4a194a164a06440b174919781b7419741a6b094b0a1b0b4a0b460946074baa197a09771944091978194719741b690b460946074ba719460b27052b7324091b690b460946074ba738561b260b240919781b690b460946060b2b732753271327032a09191b0b6907120321097b8738598b390838053a0b260b2b7327032b351b251b051325021505310 box21995_11_gram253_run0_eq (run_from_eq row21995Orientation.signs 32 23 0xa174a1646172746242b17691978198719741a6b0b4a0b460946074ba71baa097a0b4b7a461a4a194a164a06440b174919781b7419741a6b094b0a1b0b4a0b460946074baa197a09771944091978194719741b690b460946074ba719460b27052b7324091b690b460946074ba7385 box21995_11_gram253_run32_eq (box21995_11_gram253_run64_eq))

def box21995_11_gram253 : Tree 12 := .close 87 0xa174a1646172746242b17691978198719741a6b0b4a0b460946074ba71baa097a0b4b7a461a4a194a164a06440b174919781b7419741a6b094b0a1b0b4a0b460946074baa197a09771944091978194719741b690b460946074ba719460b27052b7324091b690b460946074ba738561b260b240919781b690b460946060b2b732753271327032a09191b0b6907120321097b8738598b390838053a0b260b2b7327032b351b251b051325021505310
private theorem box21995_11_gram253_checked : box21995_11_gram253.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram252_left = true :=
  Tree.checkToFrom_close_eq box21995_11_gram253_run (by decide +kernel)

private def box21995_11_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram252_right.bind (run row21995Orientation.signs 32 0x21a7219671a461a4a194a274a174a264a164928342b174919781947182719741a6b0b4a0946074baa197a097719470914091978194719741b721b460946074ba719461b260b240919781b721b460946074ba719440919781b690b460946074ba719460b240919781b690b460946074ba60b2b73271324091b690b460946097b8738560b2b7327532a091409191b0b690946071203210738598b39083805360b27032b351b251b051325021505310))).map Grid.toRows)
private def box21995_11_gram254_run0 : Option (Grid 12) := box21995_11_gram254_run0Rows.map Grid.ofRows
private theorem box21995_11_gram254_run0_eq : (box21995_11_gram252_right.bind (run row21995Orientation.signs 32 0x21a7219671a461a4a194a274a174a264a164928342b174919781947182719741a6b0b4a0946074baa197a097719470914091978194719741b721b460946074ba719461b260b240919781b721b460946074ba719440919781b690b460946074ba719460b240919781b690b460946074ba60b2b73271324091b690b460946097b8738560b2b7327532a091409191b0b690946071203210738598b39083805360b27032b351b251b051325021505310)) = box21995_11_gram254_run0 := by decide +kernel

private def box21995_11_gram254_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram254_run0.bind (run row21995Orientation.signs 32 0x21a7219671a461a4a194a274a174a264a164928342b174919781947182719741a6b0b4a0946074baa197a097719470914091978194719741b721b460946074ba719461b260b240919781b721b460946074ba719440919781b690b460946074ba719460b240919781b690b4609460))).map Grid.toRows)
private def box21995_11_gram254_run32 : Option (Grid 12) := box21995_11_gram254_run32Rows.map Grid.ofRows
private theorem box21995_11_gram254_run32_eq : (box21995_11_gram254_run0.bind (run row21995Orientation.signs 32 0x21a7219671a461a4a194a274a174a264a164928342b174919781947182719741a6b0b4a0946074baa197a097719470914091978194719741b721b460946074ba719461b260b240919781b721b460946074ba719440919781b690b460946074ba719460b240919781b690b4609460)) = box21995_11_gram254_run32 := by decide +kernel

private def box21995_11_gram254_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram254_run32.bind (run row21995Orientation.signs 23 0x21a7219671a461a4a194a274a174a264a164928342b174919781947182719741a6b0b4a0946074baa197a0977194))).map Grid.toRows)
private def box21995_11_gram254_run64 : Option (Grid 12) := box21995_11_gram254_run64Rows.map Grid.ofRows
private theorem box21995_11_gram254_run64_eq : (box21995_11_gram254_run32.bind (run row21995Orientation.signs 23 0x21a7219671a461a4a194a274a174a264a164928342b174919781947182719741a6b0b4a0946074baa197a0977194)) = box21995_11_gram254_run64 := by decide +kernel

private theorem box21995_11_gram254_run : box21995_11_gram252_right.bind (run row21995Orientation.signs 87 0x21a7219671a461a4a194a274a174a264a164928342b174919781947182719741a6b0b4a0946074baa197a097719470914091978194719741b721b460946074ba719461b260b240919781b721b460946074ba719440919781b690b460946074ba719460b240919781b690b460946074ba60b2b73271324091b690b460946097b8738560b2b7327532a091409191b0b690946071203210738598b39083805360b27032b351b251b051325021505310) = box21995_11_gram254_run64 :=
  run_from_eq row21995Orientation.signs 32 55 0x21a7219671a461a4a194a274a174a264a164928342b174919781947182719741a6b0b4a0946074baa197a097719470914091978194719741b721b460946074ba719461b260b240919781b721b460946074ba719440919781b690b460946074ba719460b240919781b690b460946074ba60b2b73271324091b690b460946097b8738560b2b7327532a091409191b0b690946071203210738598b39083805360b27032b351b251b051325021505310 box21995_11_gram254_run0_eq (run_from_eq row21995Orientation.signs 32 23 0x21a7219671a461a4a194a274a174a264a164928342b174919781947182719741a6b0b4a0946074baa197a097719470914091978194719741b721b460946074ba719461b260b240919781b721b460946074ba719440919781b690b460946074ba719460b240919781b690b4609460 box21995_11_gram254_run32_eq (box21995_11_gram254_run64_eq))

def box21995_11_gram254 : Tree 12 := .close 87 0x21a7219671a461a4a194a274a174a264a164928342b174919781947182719741a6b0b4a0946074baa197a097719470914091978194719741b721b460946074ba719461b260b240919781b721b460946074ba719440919781b690b460946074ba719460b240919781b690b460946074ba60b2b73271324091b690b460946097b8738560b2b7327532a091409191b0b690946071203210738598b39083805360b27032b351b251b051325021505310
private theorem box21995_11_gram254_checked : box21995_11_gram254.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram252_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram254_run (by decide +kernel)

def box21995_11_gram252 : Tree 12 := .split 4 0xa1b991b0b690b051 0 5 (192108485338787) box21995_11_gram253 box21995_11_gram254
private theorem box21995_11_gram252_checked : box21995_11_gram252.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram244_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram252_run box21995_11_gram252_left_eq box21995_11_gram252_right_eq box21995_11_gram253_checked box21995_11_gram254_checked

def box21995_11_gram244 : Tree 12 := .split 1 0x7385 1 11 (120649808104178) box21995_11_gram245 box21995_11_gram252
private theorem box21995_11_gram244_checked : box21995_11_gram244.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram243_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram244_run box21995_11_gram244_left_eq box21995_11_gram244_right_eq box21995_11_gram245_checked box21995_11_gram252_checked

private def box21995_11_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram243_right.bind (run row21995Orientation.signs 4 0x7385908380535310))).map Grid.toRows)
private def box21995_11_gram255_run0 : Option (Grid 12) := box21995_11_gram255_run0Rows.map Grid.ofRows
private theorem box21995_11_gram255_run0_eq : (box21995_11_gram243_right.bind (run row21995Orientation.signs 4 0x7385908380535310)) = box21995_11_gram255_run0 := by decide +kernel

private theorem box21995_11_gram255_run : box21995_11_gram243_right.bind (run row21995Orientation.signs 4 0x7385908380535310) = box21995_11_gram255_run0 :=
  box21995_11_gram255_run0_eq

private def box21995_11_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram255_run0 0 0 1 11 (120649808104178) false).map Grid.toRows)
private def box21995_11_gram255_left : Option (Grid 12) := box21995_11_gram255_leftRows.map Grid.ofRows
private theorem box21995_11_gram255_left_eq : splitChild? row21995Orientation.signs box21995_11_gram255_run0 0 0 1 11 (120649808104178) false = box21995_11_gram255_left := by decide +kernel

private def box21995_11_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram255_run0 0 0 1 11 (120649808104178) true).map Grid.toRows)
private def box21995_11_gram255_right : Option (Grid 12) := box21995_11_gram255_rightRows.map Grid.ofRows
private theorem box21995_11_gram255_right_eq : splitChild? row21995Orientation.signs box21995_11_gram255_run0 0 0 1 11 (120649808104178) true = box21995_11_gram255_right := by decide +kernel

private theorem box21995_11_gram256_run : box21995_11_gram255_left.bind (run row21995Orientation.signs 0 0x0) = box21995_11_gram255_left :=
  run_from_zero row21995Orientation.signs 0 box21995_11_gram255_left

private def box21995_11_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram255_left 0 0 0 5 (202850237794067) false).map Grid.toRows)
private def box21995_11_gram256_left : Option (Grid 12) := box21995_11_gram256_leftRows.map Grid.ofRows
private theorem box21995_11_gram256_left_eq : splitChild? row21995Orientation.signs box21995_11_gram255_left 0 0 0 5 (202850237794067) false = box21995_11_gram256_left := by decide +kernel

private def box21995_11_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram255_left 0 0 0 5 (202850237794067) true).map Grid.toRows)
private def box21995_11_gram256_right : Option (Grid 12) := box21995_11_gram256_rightRows.map Grid.ofRows
private theorem box21995_11_gram256_right_eq : splitChild? row21995Orientation.signs box21995_11_gram255_left 0 0 0 5 (202850237794067) true = box21995_11_gram256_right := by decide +kernel

private def box21995_11_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram256_left.bind (run row21995Orientation.signs 32 0xb69060b240b1b690b460849360b27052753240b14351b690b4609460738560b2753254b1b690b46060b2b69071203210908380537032b251b051325021505310))).map Grid.toRows)
private def box21995_11_gram257_run0 : Option (Grid 12) := box21995_11_gram257_run0Rows.map Grid.ofRows
private theorem box21995_11_gram257_run0_eq : (box21995_11_gram256_left.bind (run row21995Orientation.signs 32 0xb69060b240b1b690b460849360b27052753240b14351b690b4609460738560b2753254b1b690b46060b2b69071203210908380537032b251b051325021505310)) = box21995_11_gram257_run0 := by decide +kernel

private theorem box21995_11_gram257_run : box21995_11_gram256_left.bind (run row21995Orientation.signs 32 0xb69060b240b1b690b460849360b27052753240b14351b690b4609460738560b2753254b1b690b46060b2b69071203210908380537032b251b051325021505310) = box21995_11_gram257_run0 :=
  box21995_11_gram257_run0_eq

private def box21995_11_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram257_run0 0 0 1 11 (117851165818911) false).map Grid.toRows)
private def box21995_11_gram257_left : Option (Grid 12) := box21995_11_gram257_leftRows.map Grid.ofRows
private theorem box21995_11_gram257_left_eq : splitChild? row21995Orientation.signs box21995_11_gram257_run0 0 0 1 11 (117851165818911) false = box21995_11_gram257_left := by decide +kernel

private def box21995_11_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram257_run0 0 0 1 11 (117851165818911) true).map Grid.toRows)
private def box21995_11_gram257_right : Option (Grid 12) := box21995_11_gram257_rightRows.map Grid.ofRows
private theorem box21995_11_gram257_right_eq : splitChild? row21995Orientation.signs box21995_11_gram257_run0 0 0 1 11 (117851165818911) true = box21995_11_gram257_right := by decide +kernel

private def box21995_11_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram257_left.bind (run row21995Orientation.signs 32 0xb7a1b75171baa187b7a4a1947194a854a5b3a5b154b18491749197815471b741b460946074baa3b88475a1b471948153a8b260b2b73254b140b1b690b460946084ba74baa1b997b8738598b385b382b3a8b260b2b73240b191b0b690b460b720b310738585b360b240b1b351b251b051b460))).map Grid.toRows)
private def box21995_11_gram258_run0 : Option (Grid 12) := box21995_11_gram258_run0Rows.map Grid.ofRows
private theorem box21995_11_gram258_run0_eq : (box21995_11_gram257_left.bind (run row21995Orientation.signs 32 0xb7a1b75171baa187b7a4a1947194a854a5b3a5b154b18491749197815471b741b460946074baa3b88475a1b471948153a8b260b2b73254b140b1b690b460946084ba74baa1b997b8738598b385b382b3a8b260b2b73240b191b0b690b460b720b310738585b360b240b1b351b251b051b460)) = box21995_11_gram258_run0 := by decide +kernel

private def box21995_11_gram258_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram258_run0.bind (run row21995Orientation.signs 25 0xb7a1b75171baa187b7a4a1947194a854a5b3a5b154b18491749197815471b741b460946074baa3b88475a1b471948153a8b2))).map Grid.toRows)
private def box21995_11_gram258_run32 : Option (Grid 12) := box21995_11_gram258_run32Rows.map Grid.ofRows
private theorem box21995_11_gram258_run32_eq : (box21995_11_gram258_run0.bind (run row21995Orientation.signs 25 0xb7a1b75171baa187b7a4a1947194a854a5b3a5b154b18491749197815471b741b460946074baa3b88475a1b471948153a8b2)) = box21995_11_gram258_run32 := by decide +kernel

private theorem box21995_11_gram258_run : box21995_11_gram257_left.bind (run row21995Orientation.signs 57 0xb7a1b75171baa187b7a4a1947194a854a5b3a5b154b18491749197815471b741b460946074baa3b88475a1b471948153a8b260b2b73254b140b1b690b460946084ba74baa1b997b8738598b385b382b3a8b260b2b73240b191b0b690b460b720b310738585b360b240b1b351b251b051b460) = box21995_11_gram258_run32 :=
  run_from_eq row21995Orientation.signs 32 25 0xb7a1b75171baa187b7a4a1947194a854a5b3a5b154b18491749197815471b741b460946074baa3b88475a1b471948153a8b260b2b73254b140b1b690b460946084ba74baa1b997b8738598b385b382b3a8b260b2b73240b191b0b690b460b720b310738585b360b240b1b351b251b051b460 box21995_11_gram258_run0_eq (box21995_11_gram258_run32_eq)

def box21995_11_gram258 : Tree 12 := .close 57 0xb7a1b75171baa187b7a4a1947194a854a5b3a5b154b18491749197815471b741b460946074baa3b88475a1b471948153a8b260b2b73254b140b1b690b460946084ba74baa1b997b8738598b385b382b3a8b260b2b73240b191b0b690b460b720b310738585b360b240b1b351b251b051b460
private theorem box21995_11_gram258_checked : box21995_11_gram258.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram257_left = true :=
  Tree.checkToFrom_close_eq box21995_11_gram258_run (by decide +kernel)

private def box21995_11_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram257_right.bind (run row21995Orientation.signs 32 0xb1a7a197b7a4a194719474919781b7419741b460946074baa1b471948153b73240b1b460946074ba97b8738598b385b360b2b73240b191b0b690b460b720b310738585b360b2b251b051b310))).map Grid.toRows)
private def box21995_11_gram259_run0 : Option (Grid 12) := box21995_11_gram259_run0Rows.map Grid.ofRows
private theorem box21995_11_gram259_run0_eq : (box21995_11_gram257_right.bind (run row21995Orientation.signs 32 0xb1a7a197b7a4a194719474919781b7419741b460946074baa1b471948153b73240b1b460946074ba97b8738598b385b360b2b73240b191b0b690b460b720b310738585b360b2b251b051b310)) = box21995_11_gram259_run0 := by decide +kernel

private def box21995_11_gram259_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram259_run0.bind (run row21995Orientation.signs 6 0xb1a7a197b7a4a19471947491))).map Grid.toRows)
private def box21995_11_gram259_run32 : Option (Grid 12) := box21995_11_gram259_run32Rows.map Grid.ofRows
private theorem box21995_11_gram259_run32_eq : (box21995_11_gram259_run0.bind (run row21995Orientation.signs 6 0xb1a7a197b7a4a19471947491)) = box21995_11_gram259_run32 := by decide +kernel

private theorem box21995_11_gram259_run : box21995_11_gram257_right.bind (run row21995Orientation.signs 38 0xb1a7a197b7a4a194719474919781b7419741b460946074baa1b471948153b73240b1b460946074ba97b8738598b385b360b2b73240b191b0b690b460b720b310738585b360b2b251b051b310) = box21995_11_gram259_run32 :=
  run_from_eq row21995Orientation.signs 32 6 0xb1a7a197b7a4a194719474919781b7419741b460946074baa1b471948153b73240b1b460946074ba97b8738598b385b360b2b73240b191b0b690b460b720b310738585b360b2b251b051b310 box21995_11_gram259_run0_eq (box21995_11_gram259_run32_eq)

def box21995_11_gram259 : Tree 12 := .close 38 0xb1a7a197b7a4a194719474919781b7419741b460946074baa1b471948153b73240b1b460946074ba97b8738598b385b360b2b73240b191b0b690b460b720b310738585b360b2b251b051b310
private theorem box21995_11_gram259_checked : box21995_11_gram259.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram257_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram259_run (by decide +kernel)

def box21995_11_gram257 : Tree 12 := .split 32 0xb69060b240b1b690b460849360b27052753240b14351b690b4609460738560b2753254b1b690b46060b2b69071203210908380537032b251b051325021505310 1 11 (117851165818911) box21995_11_gram258 box21995_11_gram259
private theorem box21995_11_gram257_checked : box21995_11_gram257.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram256_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram257_run box21995_11_gram257_left_eq box21995_11_gram257_right_eq box21995_11_gram258_checked box21995_11_gram259_checked

private def box21995_11_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram256_right.bind (run row21995Orientation.signs 32 0xa532a5b132a1a271a23171baa3b8a18771a4a19474919781a8b0a3b0a1b0946074baa094a2b360b2b732713240b1a091b690b4609460a1b997b8a3b87385a16460b2409191b061b0b690a6909460b72090838153a0b260b2b69071203210a0b998b385b380b39083b25380537032b351b251b051325021505310))).map Grid.toRows)
private def box21995_11_gram260_run0 : Option (Grid 12) := box21995_11_gram260_run0Rows.map Grid.ofRows
private theorem box21995_11_gram260_run0_eq : (box21995_11_gram256_right.bind (run row21995Orientation.signs 32 0xa532a5b132a1a271a23171baa3b8a18771a4a19474919781a8b0a3b0a1b0946074baa094a2b360b2b732713240b1a091b690b4609460a1b997b8a3b87385a16460b2409191b061b0b690a6909460b72090838153a0b260b2b69071203210a0b998b385b380b39083b25380537032b351b251b051325021505310)) = box21995_11_gram260_run0 := by decide +kernel

private def box21995_11_gram260_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram260_run0.bind (run row21995Orientation.signs 29 0xa532a5b132a1a271a23171baa3b8a18771a4a19474919781a8b0a3b0a1b0946074baa094a2b360b2b732713240b1a091b690b4609460a1b997b8))).map Grid.toRows)
private def box21995_11_gram260_run32 : Option (Grid 12) := box21995_11_gram260_run32Rows.map Grid.ofRows
private theorem box21995_11_gram260_run32_eq : (box21995_11_gram260_run0.bind (run row21995Orientation.signs 29 0xa532a5b132a1a271a23171baa3b8a18771a4a19474919781a8b0a3b0a1b0946074baa094a2b360b2b732713240b1a091b690b4609460a1b997b8)) = box21995_11_gram260_run32 := by decide +kernel

private theorem box21995_11_gram260_run : box21995_11_gram256_right.bind (run row21995Orientation.signs 61 0xa532a5b132a1a271a23171baa3b8a18771a4a19474919781a8b0a3b0a1b0946074baa094a2b360b2b732713240b1a091b690b4609460a1b997b8a3b87385a16460b2409191b061b0b690a6909460b72090838153a0b260b2b69071203210a0b998b385b380b39083b25380537032b351b251b051325021505310) = box21995_11_gram260_run32 :=
  run_from_eq row21995Orientation.signs 32 29 0xa532a5b132a1a271a23171baa3b8a18771a4a19474919781a8b0a3b0a1b0946074baa094a2b360b2b732713240b1a091b690b4609460a1b997b8a3b87385a16460b2409191b061b0b690a6909460b72090838153a0b260b2b69071203210a0b998b385b380b39083b25380537032b351b251b051325021505310 box21995_11_gram260_run0_eq (box21995_11_gram260_run32_eq)

def box21995_11_gram260 : Tree 12 := .close 61 0xa532a5b132a1a271a23171baa3b8a18771a4a19474919781a8b0a3b0a1b0946074baa094a2b360b2b732713240b1a091b690b4609460a1b997b8a3b87385a16460b2409191b061b0b690a6909460b72090838153a0b260b2b69071203210a0b998b385b380b39083b25380537032b351b251b051325021505310
private theorem box21995_11_gram260_checked : box21995_11_gram260.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram256_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram260_run (by decide +kernel)

def box21995_11_gram256 : Tree 12 := .split 0 0x0 0 5 (202850237794067) box21995_11_gram257 box21995_11_gram260
private theorem box21995_11_gram256_checked : box21995_11_gram256.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram255_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram256_run box21995_11_gram256_left_eq box21995_11_gram256_right_eq box21995_11_gram257_checked box21995_11_gram260_checked

private def box21995_11_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram255_right.bind (run row21995Orientation.signs 4 0xb69080b3b351b051))).map Grid.toRows)
private def box21995_11_gram261_run0 : Option (Grid 12) := box21995_11_gram261_run0Rows.map Grid.ofRows
private theorem box21995_11_gram261_run0_eq : (box21995_11_gram255_right.bind (run row21995Orientation.signs 4 0xb69080b3b351b051)) = box21995_11_gram261_run0 := by decide +kernel

private theorem box21995_11_gram261_run : box21995_11_gram255_right.bind (run row21995Orientation.signs 4 0xb69080b3b351b051) = box21995_11_gram261_run0 :=
  box21995_11_gram261_run0_eq

private def box21995_11_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram261_run0 0 0 0 5 (202850237794067) false).map Grid.toRows)
private def box21995_11_gram261_left : Option (Grid 12) := box21995_11_gram261_leftRows.map Grid.ofRows
private theorem box21995_11_gram261_left_eq : splitChild? row21995Orientation.signs box21995_11_gram261_run0 0 0 0 5 (202850237794067) false = box21995_11_gram261_left := by decide +kernel

private def box21995_11_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram261_run0 0 0 0 5 (202850237794067) true).map Grid.toRows)
private def box21995_11_gram261_right : Option (Grid 12) := box21995_11_gram261_rightRows.map Grid.ofRows
private theorem box21995_11_gram261_right_eq : splitChild? row21995Orientation.signs box21995_11_gram261_run0 0 0 0 5 (202850237794067) true = box21995_11_gram261_right := by decide +kernel

private def box21995_11_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram261_left.bind (run row21995Orientation.signs 32 0xa875a5b1a87171baa187b7a471a4a194a89374919781b721a9b0a3b0a190b4609460a1977194a094a09140919781946074ba7194a16460b2b73240919781b690a690b460946074ba7385719460b2a09140919781b690b460946074baa16460b2b73275327132409161b0a690b4609460a0914091b6909460a1b97385815360b2409191b0b690946071203210a3b9a0b997b898b385b39083b7538053a0b260b27032b351b251b051325021505310))).map Grid.toRows)
private def box21995_11_gram262_run0 : Option (Grid 12) := box21995_11_gram262_run0Rows.map Grid.ofRows
private theorem box21995_11_gram262_run0_eq : (box21995_11_gram261_left.bind (run row21995Orientation.signs 32 0xa875a5b1a87171baa187b7a471a4a194a89374919781b721a9b0a3b0a190b4609460a1977194a094a09140919781946074ba7194a16460b2b73240919781b690a690b460946074ba7385719460b2a09140919781b690b460946074baa16460b2b73275327132409161b0a690b4609460a0914091b6909460a1b97385815360b2409191b0b690946071203210a3b9a0b997b898b385b39083b7538053a0b260b27032b351b251b051325021505310)) = box21995_11_gram262_run0 := by decide +kernel

private def box21995_11_gram262_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram262_run0.bind (run row21995Orientation.signs 32 0xa875a5b1a87171baa187b7a471a4a194a89374919781b721a9b0a3b0a190b4609460a1977194a094a09140919781946074ba7194a16460b2b73240919781b690a690b460946074ba7385719460b2a09140919781b690b460946074baa16460b2b73275327132409161b0a690b460))).map Grid.toRows)
private def box21995_11_gram262_run32 : Option (Grid 12) := box21995_11_gram262_run32Rows.map Grid.ofRows
private theorem box21995_11_gram262_run32_eq : (box21995_11_gram262_run0.bind (run row21995Orientation.signs 32 0xa875a5b1a87171baa187b7a471a4a194a89374919781b721a9b0a3b0a190b4609460a1977194a094a09140919781946074ba7194a16460b2b73240919781b690a690b460946074ba7385719460b2a09140919781b690b460946074baa16460b2b73275327132409161b0a690b460)) = box21995_11_gram262_run32 := by decide +kernel

private def box21995_11_gram262_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram262_run32.bind (run row21995Orientation.signs 23 0xa875a5b1a87171baa187b7a471a4a194a89374919781b721a9b0a3b0a190b4609460a1977194a094a09140919781))).map Grid.toRows)
private def box21995_11_gram262_run64 : Option (Grid 12) := box21995_11_gram262_run64Rows.map Grid.ofRows
private theorem box21995_11_gram262_run64_eq : (box21995_11_gram262_run32.bind (run row21995Orientation.signs 23 0xa875a5b1a87171baa187b7a471a4a194a89374919781b721a9b0a3b0a190b4609460a1977194a094a09140919781)) = box21995_11_gram262_run64 := by decide +kernel

private theorem box21995_11_gram262_run : box21995_11_gram261_left.bind (run row21995Orientation.signs 87 0xa875a5b1a87171baa187b7a471a4a194a89374919781b721a9b0a3b0a190b4609460a1977194a094a09140919781946074ba7194a16460b2b73240919781b690a690b460946074ba7385719460b2a09140919781b690b460946074baa16460b2b73275327132409161b0a690b4609460a0914091b6909460a1b97385815360b2409191b0b690946071203210a3b9a0b997b898b385b39083b7538053a0b260b27032b351b251b051325021505310) = box21995_11_gram262_run64 :=
  run_from_eq row21995Orientation.signs 32 55 0xa875a5b1a87171baa187b7a471a4a194a89374919781b721a9b0a3b0a190b4609460a1977194a094a09140919781946074ba7194a16460b2b73240919781b690a690b460946074ba7385719460b2a09140919781b690b460946074baa16460b2b73275327132409161b0a690b4609460a0914091b6909460a1b97385815360b2409191b0b690946071203210a3b9a0b997b898b385b39083b7538053a0b260b27032b351b251b051325021505310 box21995_11_gram262_run0_eq (run_from_eq row21995Orientation.signs 32 23 0xa875a5b1a87171baa187b7a471a4a194a89374919781b721a9b0a3b0a190b4609460a1977194a094a09140919781946074ba7194a16460b2b73240919781b690a690b460946074ba7385719460b2a09140919781b690b460946074baa16460b2b73275327132409161b0a690b460 box21995_11_gram262_run32_eq (box21995_11_gram262_run64_eq))

def box21995_11_gram262 : Tree 12 := .close 87 0xa875a5b1a87171baa187b7a471a4a194a89374919781b721a9b0a3b0a190b4609460a1977194a094a09140919781946074ba7194a16460b2b73240919781b690a690b460946074ba7385719460b2a09140919781b690b460946074baa16460b2b73275327132409161b0a690b4609460a0914091b6909460a1b97385815360b2409191b0b690946071203210a3b9a0b997b898b385b39083b7538053a0b260b27032b351b251b051325021505310
private theorem box21995_11_gram262_checked : box21995_11_gram262.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram261_left = true :=
  Tree.checkToFrom_close_eq box21995_11_gram262_run (by decide +kernel)

private def box21995_11_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram261_right.bind (run row21995Orientation.signs 32 0xa072a2b1a0b170b1a091a27171baa1b9a194a164b732713261b0b690a69094607385a2b39083a0b260b2409191b0b69094607120a3b9a0b985b380b39083b253805360b2b351b251b051325021505310))).map Grid.toRows)
private def box21995_11_gram263_run0 : Option (Grid 12) := box21995_11_gram263_run0Rows.map Grid.ofRows
private theorem box21995_11_gram263_run0_eq : (box21995_11_gram261_right.bind (run row21995Orientation.signs 32 0xa072a2b1a0b170b1a091a27171baa1b9a194a164b732713261b0b690a69094607385a2b39083a0b260b2409191b0b69094607120a3b9a0b985b380b39083b253805360b2b351b251b051325021505310)) = box21995_11_gram263_run0 := by decide +kernel

private def box21995_11_gram263_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram263_run0.bind (run row21995Orientation.signs 8 0xa072a2b1a0b170b1a091a27171baa1b9))).map Grid.toRows)
private def box21995_11_gram263_run32 : Option (Grid 12) := box21995_11_gram263_run32Rows.map Grid.ofRows
private theorem box21995_11_gram263_run32_eq : (box21995_11_gram263_run0.bind (run row21995Orientation.signs 8 0xa072a2b1a0b170b1a091a27171baa1b9)) = box21995_11_gram263_run32 := by decide +kernel

private theorem box21995_11_gram263_run : box21995_11_gram261_right.bind (run row21995Orientation.signs 40 0xa072a2b1a0b170b1a091a27171baa1b9a194a164b732713261b0b690a69094607385a2b39083a0b260b2409191b0b69094607120a3b9a0b985b380b39083b253805360b2b351b251b051325021505310) = box21995_11_gram263_run32 :=
  run_from_eq row21995Orientation.signs 32 8 0xa072a2b1a0b170b1a091a27171baa1b9a194a164b732713261b0b690a69094607385a2b39083a0b260b2409191b0b69094607120a3b9a0b985b380b39083b253805360b2b351b251b051325021505310 box21995_11_gram263_run0_eq (box21995_11_gram263_run32_eq)

def box21995_11_gram263 : Tree 12 := .close 40 0xa072a2b1a0b170b1a091a27171baa1b9a194a164b732713261b0b690a69094607385a2b39083a0b260b2409191b0b69094607120a3b9a0b985b380b39083b253805360b2b351b251b051325021505310
private theorem box21995_11_gram263_checked : box21995_11_gram263.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram261_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram263_run (by decide +kernel)

def box21995_11_gram261 : Tree 12 := .split 4 0xb69080b3b351b051 0 5 (202850237794067) box21995_11_gram262 box21995_11_gram263
private theorem box21995_11_gram261_checked : box21995_11_gram261.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram255_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram261_run box21995_11_gram261_left_eq box21995_11_gram261_right_eq box21995_11_gram262_checked box21995_11_gram263_checked

def box21995_11_gram255 : Tree 12 := .split 4 0x7385908380535310 1 11 (120649808104178) box21995_11_gram256 box21995_11_gram261
private theorem box21995_11_gram255_checked : box21995_11_gram255.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram243_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram255_run box21995_11_gram255_left_eq box21995_11_gram255_right_eq box21995_11_gram256_checked box21995_11_gram261_checked

def box21995_11_gram243 : Tree 12 := .split 0 0x0 0 5 (197479361566427) box21995_11_gram244 box21995_11_gram255
theorem box21995_11_gram243_checked : box21995_11_gram243.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram242_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram243_run box21995_11_gram243_left_eq box21995_11_gram243_right_eq box21995_11_gram244_checked box21995_11_gram255_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
