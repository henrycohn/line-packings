module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box10.Bounds

/-! # Gram checks for row 21995 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_10_gram230_run : box21995_10_gram212_right.bind (run row21995Orientation.signs 0 0x0) = box21995_10_gram212_right :=
  run_from_zero row21995Orientation.signs 0 box21995_10_gram212_right

private def box21995_10_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram212_right 0 0 0 5 (197108018355788) false).map Grid.toRows)
private def box21995_10_gram230_left : Option (Grid 12) := box21995_10_gram230_leftRows.map Grid.ofRows
private theorem box21995_10_gram230_left_eq : splitChild? row21995Orientation.signs box21995_10_gram212_right 0 0 0 5 (197108018355788) false = box21995_10_gram230_left := by decide +kernel

private def box21995_10_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram212_right 0 0 0 5 (197108018355788) true).map Grid.toRows)
private def box21995_10_gram230_right : Option (Grid 12) := box21995_10_gram230_rightRows.map Grid.ofRows
private theorem box21995_10_gram230_right_eq : splitChild? row21995Orientation.signs box21995_10_gram212_right 0 0 0 5 (197108018355788) true = box21995_10_gram230_right := by decide +kernel

private def box21995_10_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram230_left.bind (run row21995Orientation.signs 4 0x7385325021505310))).map Grid.toRows)
private def box21995_10_gram231_run0 : Option (Grid 12) := box21995_10_gram231_run0Rows.map Grid.ofRows
private theorem box21995_10_gram231_run0_eq : (box21995_10_gram230_left.bind (run row21995Orientation.signs 4 0x7385325021505310)) = box21995_10_gram231_run0 := by decide +kernel

private theorem box21995_10_gram231_run : box21995_10_gram230_left.bind (run row21995Orientation.signs 4 0x7385325021505310) = box21995_10_gram231_run0 :=
  box21995_10_gram231_run0_eq

private def box21995_10_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram231_run0 0 0 1 11 (131945082456592) false).map Grid.toRows)
private def box21995_10_gram231_left : Option (Grid 12) := box21995_10_gram231_leftRows.map Grid.ofRows
private theorem box21995_10_gram231_left_eq : splitChild? row21995Orientation.signs box21995_10_gram231_run0 0 0 1 11 (131945082456592) false = box21995_10_gram231_left := by decide +kernel

private def box21995_10_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram231_run0 0 0 1 11 (131945082456592) true).map Grid.toRows)
private def box21995_10_gram231_right : Option (Grid 12) := box21995_10_gram231_rightRows.map Grid.ofRows
private theorem box21995_10_gram231_right_eq : splitChild? row21995Orientation.signs box21995_10_gram231_run0 0 0 1 11 (131945082456592) true = box21995_10_gram231_right := by decide +kernel

private def box21995_10_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram231_left.bind (run row21995Orientation.signs 8 0x60b2b69060b2b690b253b310b251b051))).map Grid.toRows)
private def box21995_10_gram232_run0 : Option (Grid 12) := box21995_10_gram232_run0Rows.map Grid.ofRows
private theorem box21995_10_gram232_run0_eq : (box21995_10_gram231_left.bind (run row21995Orientation.signs 8 0x60b2b69060b2b690b253b310b251b051)) = box21995_10_gram232_run0 := by decide +kernel

private theorem box21995_10_gram232_run : box21995_10_gram231_left.bind (run row21995Orientation.signs 8 0x60b2b69060b2b690b253b310b251b051) = box21995_10_gram232_run0 :=
  box21995_10_gram232_run0_eq

private def box21995_10_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram232_run0 0 0 0 5 (191736188476295) false).map Grid.toRows)
private def box21995_10_gram232_left : Option (Grid 12) := box21995_10_gram232_leftRows.map Grid.ofRows
private theorem box21995_10_gram232_left_eq : splitChild? row21995Orientation.signs box21995_10_gram232_run0 0 0 0 5 (191736188476295) false = box21995_10_gram232_left := by decide +kernel

private def box21995_10_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram232_run0 0 0 0 5 (191736188476295) true).map Grid.toRows)
private def box21995_10_gram232_right : Option (Grid 12) := box21995_10_gram232_rightRows.map Grid.ofRows
private theorem box21995_10_gram232_right_eq : splitChild? row21995Orientation.signs box21995_10_gram232_run0 0 0 0 5 (191736188476295) true = box21995_10_gram232_right := by decide +kernel

private def box21995_10_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram232_left.bind (run row21995Orientation.signs 32 0xb1a7a197b7a471a4a194a164749194719741a6b061b0b690b460946074ba97b8a197a09760b2b7324091978191b0b690b4909460b72071203210a0b997b8738598b39083b25380537053a0b260b271327032b351b251b051325021505310))).map Grid.toRows)
private def box21995_10_gram233_run0 : Option (Grid 12) := box21995_10_gram233_run0Rows.map Grid.ofRows
private theorem box21995_10_gram233_run0_eq : (box21995_10_gram232_left.bind (run row21995Orientation.signs 32 0xb1a7a197b7a471a4a194a164749194719741a6b061b0b690b460946074ba97b8a197a09760b2b7324091978191b0b690b4909460b72071203210a0b997b8738598b39083b25380537053a0b260b271327032b351b251b051325021505310)) = box21995_10_gram233_run0 := by decide +kernel

private def box21995_10_gram233_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram233_run0.bind (run row21995Orientation.signs 15 0xb1a7a197b7a471a4a194a164749194719741a6b061b0b690b460946074ba))).map Grid.toRows)
private def box21995_10_gram233_run32 : Option (Grid 12) := box21995_10_gram233_run32Rows.map Grid.ofRows
private theorem box21995_10_gram233_run32_eq : (box21995_10_gram233_run0.bind (run row21995Orientation.signs 15 0xb1a7a197b7a471a4a194a164749194719741a6b061b0b690b460946074ba)) = box21995_10_gram233_run32 := by decide +kernel

private theorem box21995_10_gram233_run : box21995_10_gram232_left.bind (run row21995Orientation.signs 47 0xb1a7a197b7a471a4a194a164749194719741a6b061b0b690b460946074ba97b8a197a09760b2b7324091978191b0b690b4909460b72071203210a0b997b8738598b39083b25380537053a0b260b271327032b351b251b051325021505310) = box21995_10_gram233_run32 :=
  run_from_eq row21995Orientation.signs 32 15 0xb1a7a197b7a471a4a194a164749194719741a6b061b0b690b460946074ba97b8a197a09760b2b7324091978191b0b690b4909460b72071203210a0b997b8738598b39083b25380537053a0b260b271327032b351b251b051325021505310 box21995_10_gram233_run0_eq (box21995_10_gram233_run32_eq)

def box21995_10_gram233 : Tree 12 := .close 47 0xb1a7a197b7a471a4a194a164749194719741a6b061b0b690b460946074ba97b8a197a09760b2b7324091978191b0b690b4909460b72071203210a0b997b8738598b39083b25380537053a0b260b271327032b351b251b051325021505310
private theorem box21995_10_gram233_checked : box21995_10_gram233.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram232_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram233_run (by decide +kernel)

private def box21995_10_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram232_right.bind (run row21995Orientation.signs 32 0x9741946074ba71ba97b891a7b7a471a4a194a164749140919741a6b061b0b690b460946074baa1b997b8a09760b2b73271324091978191b0b690b4909460b72071203210a0b997b8738598b39083b2538053a0b260b2b73271327032b351b251b051b690325021505310))).map Grid.toRows)
private def box21995_10_gram234_run0 : Option (Grid 12) := box21995_10_gram234_run0Rows.map Grid.ofRows
private theorem box21995_10_gram234_run0_eq : (box21995_10_gram232_right.bind (run row21995Orientation.signs 32 0x9741946074ba71ba97b891a7b7a471a4a194a164749140919741a6b061b0b690b460946074baa1b997b8a09760b2b73271324091978191b0b690b4909460b72071203210a0b997b8738598b39083b2538053a0b260b2b73271327032b351b251b051b690325021505310)) = box21995_10_gram234_run0 := by decide +kernel

private def box21995_10_gram234_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram234_run0.bind (run row21995Orientation.signs 21 0x9741946074ba71ba97b891a7b7a471a4a194a164749140919741a6b061b0b690b460946074baa1b997b8))).map Grid.toRows)
private def box21995_10_gram234_run32 : Option (Grid 12) := box21995_10_gram234_run32Rows.map Grid.ofRows
private theorem box21995_10_gram234_run32_eq : (box21995_10_gram234_run0.bind (run row21995Orientation.signs 21 0x9741946074ba71ba97b891a7b7a471a4a194a164749140919741a6b061b0b690b460946074baa1b997b8)) = box21995_10_gram234_run32 := by decide +kernel

private theorem box21995_10_gram234_run : box21995_10_gram232_right.bind (run row21995Orientation.signs 53 0x9741946074ba71ba97b891a7b7a471a4a194a164749140919741a6b061b0b690b460946074baa1b997b8a09760b2b73271324091978191b0b690b4909460b72071203210a0b997b8738598b39083b2538053a0b260b2b73271327032b351b251b051b690325021505310) = box21995_10_gram234_run32 :=
  run_from_eq row21995Orientation.signs 32 21 0x9741946074ba71ba97b891a7b7a471a4a194a164749140919741a6b061b0b690b460946074baa1b997b8a09760b2b73271324091978191b0b690b4909460b72071203210a0b997b8738598b39083b2538053a0b260b2b73271327032b351b251b051b690325021505310 box21995_10_gram234_run0_eq (box21995_10_gram234_run32_eq)

def box21995_10_gram234 : Tree 12 := .close 53 0x9741946074ba71ba97b891a7b7a471a4a194a164749140919741a6b061b0b690b460946074baa1b997b8a09760b2b73271324091978191b0b690b4909460b72071203210a0b997b8738598b39083b2538053a0b260b2b73271327032b351b251b051b690325021505310
private theorem box21995_10_gram234_checked : box21995_10_gram234.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram232_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram234_run (by decide +kernel)

def box21995_10_gram232 : Tree 12 := .split 8 0x60b2b69060b2b690b253b310b251b051 0 5 (191736188476295) box21995_10_gram233 box21995_10_gram234
private theorem box21995_10_gram232_checked : box21995_10_gram232.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram231_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram232_run box21995_10_gram232_left_eq box21995_10_gram232_right_eq box21995_10_gram233_checked box21995_10_gram234_checked

private def box21995_10_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram231_right.bind (run row21995Orientation.signs 7 0xa1b960b291b0b690b253b351b051))).map Grid.toRows)
private def box21995_10_gram235_run0 : Option (Grid 12) := box21995_10_gram235_run0Rows.map Grid.ofRows
private theorem box21995_10_gram235_run0_eq : (box21995_10_gram231_right.bind (run row21995Orientation.signs 7 0xa1b960b291b0b690b253b351b051)) = box21995_10_gram235_run0 := by decide +kernel

private theorem box21995_10_gram235_run : box21995_10_gram231_right.bind (run row21995Orientation.signs 7 0xa1b960b291b0b690b253b351b051) = box21995_10_gram235_run0 :=
  box21995_10_gram235_run0_eq

private def box21995_10_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram235_run0 0 0 0 5 (191736188476295) false).map Grid.toRows)
private def box21995_10_gram235_left : Option (Grid 12) := box21995_10_gram235_leftRows.map Grid.ofRows
private theorem box21995_10_gram235_left_eq : splitChild? row21995Orientation.signs box21995_10_gram235_run0 0 0 0 5 (191736188476295) false = box21995_10_gram235_left := by decide +kernel

private def box21995_10_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram235_run0 0 0 0 5 (191736188476295) true).map Grid.toRows)
private def box21995_10_gram235_right : Option (Grid 12) := box21995_10_gram235_rightRows.map Grid.ofRows
private theorem box21995_10_gram235_right_eq : splitChild? row21995Orientation.signs box21995_10_gram235_run0 0 0 0 5 (191736188476295) true = box21995_10_gram235_right := by decide +kernel

private def box21995_10_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram235_left.bind (run row21995Orientation.signs 32 0xa194a1747164764242b176917491947161b0b4a0b690946074ba97b8a09760b27052b732753271327032a091409191b0b690b4909460b7207120321097b8738598b39083b253805360b2b7327032b351b251b051b690325021505310))).map Grid.toRows)
private def box21995_10_gram236_run0 : Option (Grid 12) := box21995_10_gram236_run0Rows.map Grid.ofRows
private theorem box21995_10_gram236_run0_eq : (box21995_10_gram235_left.bind (run row21995Orientation.signs 32 0xa194a1747164764242b176917491947161b0b4a0b690946074ba97b8a09760b27052b732753271327032a091409191b0b690b4909460b7207120321097b8738598b39083b253805360b2b7327032b351b251b051b690325021505310)) = box21995_10_gram236_run0 := by decide +kernel

private def box21995_10_gram236_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram236_run0.bind (run row21995Orientation.signs 14 0xa194a1747164764242b176917491947161b0b4a0b690946074ba97b8))).map Grid.toRows)
private def box21995_10_gram236_run32 : Option (Grid 12) := box21995_10_gram236_run32Rows.map Grid.ofRows
private theorem box21995_10_gram236_run32_eq : (box21995_10_gram236_run0.bind (run row21995Orientation.signs 14 0xa194a1747164764242b176917491947161b0b4a0b690946074ba97b8)) = box21995_10_gram236_run32 := by decide +kernel

private theorem box21995_10_gram236_run : box21995_10_gram235_left.bind (run row21995Orientation.signs 46 0xa194a1747164764242b176917491947161b0b4a0b690946074ba97b8a09760b27052b732753271327032a091409191b0b690b4909460b7207120321097b8738598b39083b253805360b2b7327032b351b251b051b690325021505310) = box21995_10_gram236_run32 :=
  run_from_eq row21995Orientation.signs 32 14 0xa194a1747164764242b176917491947161b0b4a0b690946074ba97b8a09760b27052b732753271327032a091409191b0b690b4909460b7207120321097b8738598b39083b253805360b2b7327032b351b251b051b690325021505310 box21995_10_gram236_run0_eq (box21995_10_gram236_run32_eq)

def box21995_10_gram236 : Tree 12 := .close 46 0xa194a1747164764242b176917491947161b0b4a0b690946074ba97b8a09760b27052b732753271327032a091409191b0b690b4909460b7207120321097b8738598b39083b253805360b2b7327032b351b251b051b690325021505310
private theorem box21995_10_gram236_checked : box21995_10_gram236.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram235_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram236_run (by decide +kernel)

private def box21995_10_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram235_right.bind (run row21995Orientation.signs 32 0xb175b7a471a4a194917474919471b4a0b460946074ba97b8a09760b27052b73275327132a091409191b0b690b4909460b7207120321097b8738598b39083b253805360b2b7327032b351b251b051b690325021505310))).map Grid.toRows)
private def box21995_10_gram237_run0 : Option (Grid 12) := box21995_10_gram237_run0Rows.map Grid.ofRows
private theorem box21995_10_gram237_run0_eq : (box21995_10_gram235_right.bind (run row21995Orientation.signs 32 0xb175b7a471a4a194917474919471b4a0b460946074ba97b8a09760b27052b73275327132a091409191b0b690b4909460b7207120321097b8738598b39083b253805360b2b7327032b351b251b051b690325021505310)) = box21995_10_gram237_run0 := by decide +kernel

private def box21995_10_gram237_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram237_run0.bind (run row21995Orientation.signs 11 0xb175b7a471a4a194917474919471b4a0b460946074ba))).map Grid.toRows)
private def box21995_10_gram237_run32 : Option (Grid 12) := box21995_10_gram237_run32Rows.map Grid.ofRows
private theorem box21995_10_gram237_run32_eq : (box21995_10_gram237_run0.bind (run row21995Orientation.signs 11 0xb175b7a471a4a194917474919471b4a0b460946074ba)) = box21995_10_gram237_run32 := by decide +kernel

private theorem box21995_10_gram237_run : box21995_10_gram235_right.bind (run row21995Orientation.signs 43 0xb175b7a471a4a194917474919471b4a0b460946074ba97b8a09760b27052b73275327132a091409191b0b690b4909460b7207120321097b8738598b39083b253805360b2b7327032b351b251b051b690325021505310) = box21995_10_gram237_run32 :=
  run_from_eq row21995Orientation.signs 32 11 0xb175b7a471a4a194917474919471b4a0b460946074ba97b8a09760b27052b73275327132a091409191b0b690b4909460b7207120321097b8738598b39083b253805360b2b7327032b351b251b051b690325021505310 box21995_10_gram237_run0_eq (box21995_10_gram237_run32_eq)

def box21995_10_gram237 : Tree 12 := .close 43 0xb175b7a471a4a194917474919471b4a0b460946074ba97b8a09760b27052b73275327132a091409191b0b690b4909460b7207120321097b8738598b39083b253805360b2b7327032b351b251b051b690325021505310
private theorem box21995_10_gram237_checked : box21995_10_gram237.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram235_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram237_run (by decide +kernel)

def box21995_10_gram235 : Tree 12 := .split 7 0xa1b960b291b0b690b253b351b051 0 5 (191736188476295) box21995_10_gram236 box21995_10_gram237
private theorem box21995_10_gram235_checked : box21995_10_gram235.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram231_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram235_run box21995_10_gram235_left_eq box21995_10_gram235_right_eq box21995_10_gram236_checked box21995_10_gram237_checked

def box21995_10_gram231 : Tree 12 := .split 4 0x7385325021505310 1 11 (131945082456592) box21995_10_gram232 box21995_10_gram235
private theorem box21995_10_gram231_checked : box21995_10_gram231.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram230_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram231_run box21995_10_gram231_left_eq box21995_10_gram231_right_eq box21995_10_gram232_checked box21995_10_gram235_checked

private def box21995_10_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram230_right.bind (run row21995Orientation.signs 15 0x7120321021537032321073859083b25321538053b351b051325021505310))).map Grid.toRows)
private def box21995_10_gram238_run0 : Option (Grid 12) := box21995_10_gram238_run0Rows.map Grid.ofRows
private theorem box21995_10_gram238_run0_eq : (box21995_10_gram230_right.bind (run row21995Orientation.signs 15 0x7120321021537032321073859083b25321538053b351b051325021505310)) = box21995_10_gram238_run0 := by decide +kernel

private theorem box21995_10_gram238_run : box21995_10_gram230_right.bind (run row21995Orientation.signs 15 0x7120321021537032321073859083b25321538053b351b051325021505310) = box21995_10_gram238_run0 :=
  box21995_10_gram238_run0_eq

private def box21995_10_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram238_run0 0 0 1 11 (131945082456592) false).map Grid.toRows)
private def box21995_10_gram238_left : Option (Grid 12) := box21995_10_gram238_leftRows.map Grid.ofRows
private theorem box21995_10_gram238_left_eq : splitChild? row21995Orientation.signs box21995_10_gram238_run0 0 0 1 11 (131945082456592) false = box21995_10_gram238_left := by decide +kernel

private def box21995_10_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram238_run0 0 0 1 11 (131945082456592) true).map Grid.toRows)
private def box21995_10_gram238_right : Option (Grid 12) := box21995_10_gram238_rightRows.map Grid.ofRows
private theorem box21995_10_gram238_right_eq : splitChild? row21995Orientation.signs box21995_10_gram238_run0 0 0 1 11 (131945082456592) true = box21995_10_gram238_right := by decide +kernel

private def box21995_10_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram238_left.bind (run row21995Orientation.signs 28 0x409194604091946060b24091b690946060b24091b690946060b24091b6909460a1b960b291b0b690b72080b3b25360b2b351b251b051b690))).map Grid.toRows)
private def box21995_10_gram239_run0 : Option (Grid 12) := box21995_10_gram239_run0Rows.map Grid.ofRows
private theorem box21995_10_gram239_run0_eq : (box21995_10_gram238_left.bind (run row21995Orientation.signs 28 0x409194604091946060b24091b690946060b24091b690946060b24091b6909460a1b960b291b0b690b72080b3b25360b2b351b251b051b690)) = box21995_10_gram239_run0 := by decide +kernel

private theorem box21995_10_gram239_run : box21995_10_gram238_left.bind (run row21995Orientation.signs 28 0x409194604091946060b24091b690946060b24091b690946060b24091b6909460a1b960b291b0b690b72080b3b25360b2b351b251b051b690) = box21995_10_gram239_run0 :=
  box21995_10_gram239_run0_eq

private def box21995_10_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram239_run0 0 0 0 5 (202479848235281) false).map Grid.toRows)
private def box21995_10_gram239_left : Option (Grid 12) := box21995_10_gram239_leftRows.map Grid.ofRows
private theorem box21995_10_gram239_left_eq : splitChild? row21995Orientation.signs box21995_10_gram239_run0 0 0 0 5 (202479848235281) false = box21995_10_gram239_left := by decide +kernel

private def box21995_10_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram239_run0 0 0 0 5 (202479848235281) true).map Grid.toRows)
private def box21995_10_gram239_right : Option (Grid 12) := box21995_10_gram239_rightRows.map Grid.ofRows
private theorem box21995_10_gram239_right_eq : splitChild? row21995Orientation.signs box21995_10_gram239_run0 0 0 0 5 (202479848235281) true = box21995_10_gram239_right := by decide +kernel

private def box21995_10_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram239_left.bind (run row21995Orientation.signs 30 0xa9719741972174ba71ba97b8a194a164b73261b0a690b4609460b7209283825360b2a091409191b0b690946071203210a0b9a0b260b2b251b0512150))).map Grid.toRows)
private def box21995_10_gram240_run0 : Option (Grid 12) := box21995_10_gram240_run0Rows.map Grid.ofRows
private theorem box21995_10_gram240_run0_eq : (box21995_10_gram239_left.bind (run row21995Orientation.signs 30 0xa9719741972174ba71ba97b8a194a164b73261b0a690b4609460b7209283825360b2a091409191b0b690946071203210a0b9a0b260b2b251b0512150)) = box21995_10_gram240_run0 := by decide +kernel

private theorem box21995_10_gram240_run : box21995_10_gram239_left.bind (run row21995Orientation.signs 30 0xa9719741972174ba71ba97b8a194a164b73261b0a690b4609460b7209283825360b2a091409191b0b690946071203210a0b9a0b260b2b251b0512150) = box21995_10_gram240_run0 :=
  box21995_10_gram240_run0_eq

def box21995_10_gram240 : Tree 12 := .close 30 0xa9719741972174ba71ba97b8a194a164b73261b0a690b4609460b7209283825360b2a091409191b0b690946071203210a0b9a0b260b2b251b0512150
private theorem box21995_10_gram240_checked : box21995_10_gram240.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram239_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram240_run (by decide +kernel)

private def box21995_10_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram239_right.bind (run row21995Orientation.signs 32 0x71a4a194749197819471946074baa1b997b87194815360b2b732409191b0b690b4909460b7207120321074ba97b8738598b385b39083b753b253805360b2753270324091b351b251b051b4609460325021505310))).map Grid.toRows)
private def box21995_10_gram241_run0 : Option (Grid 12) := box21995_10_gram241_run0Rows.map Grid.ofRows
private theorem box21995_10_gram241_run0_eq : (box21995_10_gram239_right.bind (run row21995Orientation.signs 32 0x71a4a194749197819471946074baa1b997b87194815360b2b732409191b0b690b4909460b7207120321074ba97b8738598b385b39083b753b253805360b2753270324091b351b251b051b4609460325021505310)) = box21995_10_gram241_run0 := by decide +kernel

private def box21995_10_gram241_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram241_run0.bind (run row21995Orientation.signs 10 0x71a4a194749197819471946074baa1b997b87194))).map Grid.toRows)
private def box21995_10_gram241_run32 : Option (Grid 12) := box21995_10_gram241_run32Rows.map Grid.ofRows
private theorem box21995_10_gram241_run32_eq : (box21995_10_gram241_run0.bind (run row21995Orientation.signs 10 0x71a4a194749197819471946074baa1b997b87194)) = box21995_10_gram241_run32 := by decide +kernel

private theorem box21995_10_gram241_run : box21995_10_gram239_right.bind (run row21995Orientation.signs 42 0x71a4a194749197819471946074baa1b997b87194815360b2b732409191b0b690b4909460b7207120321074ba97b8738598b385b39083b753b253805360b2753270324091b351b251b051b4609460325021505310) = box21995_10_gram241_run32 :=
  run_from_eq row21995Orientation.signs 32 10 0x71a4a194749197819471946074baa1b997b87194815360b2b732409191b0b690b4909460b7207120321074ba97b8738598b385b39083b753b253805360b2753270324091b351b251b051b4609460325021505310 box21995_10_gram241_run0_eq (box21995_10_gram241_run32_eq)

def box21995_10_gram241 : Tree 12 := .close 42 0x71a4a194749197819471946074baa1b997b87194815360b2b732409191b0b690b4909460b7207120321074ba97b8738598b385b39083b753b253805360b2753270324091b351b251b051b4609460325021505310
private theorem box21995_10_gram241_checked : box21995_10_gram241.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram239_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram241_run (by decide +kernel)

def box21995_10_gram239 : Tree 12 := .split 28 0x409194604091946060b24091b690946060b24091b690946060b24091b6909460a1b960b291b0b690b72080b3b25360b2b351b251b051b690 0 5 (202479848235281) box21995_10_gram240 box21995_10_gram241
private theorem box21995_10_gram239_checked : box21995_10_gram239.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram238_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram239_run box21995_10_gram239_left_eq box21995_10_gram239_right_eq box21995_10_gram240_checked box21995_10_gram241_checked

private def box21995_10_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram238_right.bind (run row21995Orientation.signs 32 0x71a4a194a1749174749197819471974171909460974074ba97b8b7a4719460b274917091409197819471b7519741b4a0b690b460946074baa0977194a091709140919781b751b460946074ba719440919781b460946074ba719460b24091b690b460946074ba60b24091b690b460946060b24091b6909460a1b997b860b291b0b690b72098b3b753b25360b2b351b251b051b690))).map Grid.toRows)
private def box21995_10_gram242_run0 : Option (Grid 12) := box21995_10_gram242_run0Rows.map Grid.ofRows
private theorem box21995_10_gram242_run0_eq : (box21995_10_gram238_right.bind (run row21995Orientation.signs 32 0x71a4a194a1749174749197819471974171909460974074ba97b8b7a4719460b274917091409197819471b7519741b4a0b690b460946074baa0977194a091709140919781b751b460946074ba719440919781b460946074ba719460b24091b690b460946074ba60b24091b690b460946060b24091b6909460a1b997b860b291b0b690b72098b3b753b25360b2b351b251b051b690)) = box21995_10_gram242_run0 := by decide +kernel

private def box21995_10_gram242_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram242_run0.bind (run row21995Orientation.signs 32 0x71a4a194a1749174749197819471974171909460974074ba97b8b7a4719460b274917091409197819471b7519741b4a0b690b460946074baa0977194a091709140919781b751b460946074ba719440919781b460))).map Grid.toRows)
private def box21995_10_gram242_run32 : Option (Grid 12) := box21995_10_gram242_run32Rows.map Grid.ofRows
private theorem box21995_10_gram242_run32_eq : (box21995_10_gram242_run0.bind (run row21995Orientation.signs 32 0x71a4a194a1749174749197819471974171909460974074ba97b8b7a4719460b274917091409197819471b7519741b4a0b690b460946074baa0977194a091709140919781b751b460946074ba719440919781b460)) = box21995_10_gram242_run32 := by decide +kernel

private def box21995_10_gram242_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram242_run32.bind (run row21995Orientation.signs 10 0x71a4a194a1749174749197819471974171909460))).map Grid.toRows)
private def box21995_10_gram242_run64 : Option (Grid 12) := box21995_10_gram242_run64Rows.map Grid.ofRows
private theorem box21995_10_gram242_run64_eq : (box21995_10_gram242_run32.bind (run row21995Orientation.signs 10 0x71a4a194a1749174749197819471974171909460)) = box21995_10_gram242_run64 := by decide +kernel

private theorem box21995_10_gram242_run : box21995_10_gram238_right.bind (run row21995Orientation.signs 74 0x71a4a194a1749174749197819471974171909460974074ba97b8b7a4719460b274917091409197819471b7519741b4a0b690b460946074baa0977194a091709140919781b751b460946074ba719440919781b460946074ba719460b24091b690b460946074ba60b24091b690b460946060b24091b6909460a1b997b860b291b0b690b72098b3b753b25360b2b351b251b051b690) = box21995_10_gram242_run64 :=
  run_from_eq row21995Orientation.signs 32 42 0x71a4a194a1749174749197819471974171909460974074ba97b8b7a4719460b274917091409197819471b7519741b4a0b690b460946074baa0977194a091709140919781b751b460946074ba719440919781b460946074ba719460b24091b690b460946074ba60b24091b690b460946060b24091b6909460a1b997b860b291b0b690b72098b3b753b25360b2b351b251b051b690 box21995_10_gram242_run0_eq (run_from_eq row21995Orientation.signs 32 10 0x71a4a194a1749174749197819471974171909460974074ba97b8b7a4719460b274917091409197819471b7519741b4a0b690b460946074baa0977194a091709140919781b751b460946074ba719440919781b460 box21995_10_gram242_run32_eq (box21995_10_gram242_run64_eq))

def box21995_10_gram242 : Tree 12 := .close 74 0x71a4a194a1749174749197819471974171909460974074ba97b8b7a4719460b274917091409197819471b7519741b4a0b690b460946074baa0977194a091709140919781b751b460946074ba719440919781b460946074ba719460b24091b690b460946074ba60b24091b690b460946060b24091b6909460a1b997b860b291b0b690b72098b3b753b25360b2b351b251b051b690
private theorem box21995_10_gram242_checked : box21995_10_gram242.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram238_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram242_run (by decide +kernel)

def box21995_10_gram238 : Tree 12 := .split 15 0x7120321021537032321073859083b25321538053b351b051325021505310 1 11 (131945082456592) box21995_10_gram239 box21995_10_gram242
private theorem box21995_10_gram238_checked : box21995_10_gram238.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram230_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram238_run box21995_10_gram238_left_eq box21995_10_gram238_right_eq box21995_10_gram239_checked box21995_10_gram242_checked

def box21995_10_gram230 : Tree 12 := .split 0 0x0 0 5 (197108018355788) box21995_10_gram231 box21995_10_gram238
theorem box21995_10_gram230_checked : box21995_10_gram230.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram212_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram230_run box21995_10_gram230_left_eq box21995_10_gram230_right_eq box21995_10_gram231_checked box21995_10_gram238_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
