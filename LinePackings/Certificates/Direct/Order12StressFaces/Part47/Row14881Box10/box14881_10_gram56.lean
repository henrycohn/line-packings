module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box10.Bounds

/-! # Gram checks for row 14881 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box14881_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram16_right.bind (run row14881Orientation.signs 4 0xb397978387b1b041))).map Grid.toRows)
private def box14881_10_gram56_run0 : Option (Grid 12) := box14881_10_gram56_run0Rows.map Grid.ofRows
private theorem box14881_10_gram56_run0_eq : (box14881_10_gram16_right.bind (run row14881Orientation.signs 4 0xb397978387b1b041)) = box14881_10_gram56_run0 := by decide +kernel

private theorem box14881_10_gram56_run : box14881_10_gram16_right.bind (run row14881Orientation.signs 4 0xb397978387b1b041) = box14881_10_gram56_run0 :=
  box14881_10_gram56_run0_eq

private def box14881_10_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram56_run0 0 0 3 11 (-84206351438047) false).map Grid.toRows)
private def box14881_10_gram56_left : Option (Grid 12) := box14881_10_gram56_leftRows.map Grid.ofRows
private theorem box14881_10_gram56_left_eq : splitChild? row14881Orientation.signs box14881_10_gram56_run0 0 0 3 11 (-84206351438047) false = box14881_10_gram56_left := by decide +kernel

private def box14881_10_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram56_run0 0 0 3 11 (-84206351438047) true).map Grid.toRows)
private def box14881_10_gram56_right : Option (Grid 12) := box14881_10_gram56_rightRows.map Grid.ofRows
private theorem box14881_10_gram56_right_eq : splitChild? row14881Orientation.signs box14881_10_gram56_run0 0 0 3 11 (-84206351438047) true = box14881_10_gram56_right := by decide +kernel

private def box14881_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram56_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_10_gram57_run0 : Option (Grid 12) := box14881_10_gram57_run0Rows.map Grid.ofRows
private theorem box14881_10_gram57_run0_eq : (box14881_10_gram56_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_10_gram57_run0 := by decide +kernel

private theorem box14881_10_gram57_run : box14881_10_gram56_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_10_gram57_run0 :=
  box14881_10_gram57_run0_eq

def box14881_10_gram57 : Tree 12 := .close 1 0xb031
private theorem box14881_10_gram57_checked : box14881_10_gram57.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram56_left = true :=
  Tree.checkToFrom_close_eq box14881_10_gram57_run (by decide +kernel)

private def box14881_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram56_right.bind (run row14881Orientation.signs 8 0x92b0b097978353b7928587b395b3b973))).map Grid.toRows)
private def box14881_10_gram58_run0 : Option (Grid 12) := box14881_10_gram58_run0Rows.map Grid.ofRows
private theorem box14881_10_gram58_run0_eq : (box14881_10_gram56_right.bind (run row14881Orientation.signs 8 0x92b0b097978353b7928587b395b3b973)) = box14881_10_gram58_run0 := by decide +kernel

private theorem box14881_10_gram58_run : box14881_10_gram56_right.bind (run row14881Orientation.signs 8 0x92b0b097978353b7928587b395b3b973) = box14881_10_gram58_run0 :=
  box14881_10_gram58_run0_eq

private def box14881_10_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram58_run0 0 0 3 11 (-71812525040120) false).map Grid.toRows)
private def box14881_10_gram58_left : Option (Grid 12) := box14881_10_gram58_leftRows.map Grid.ofRows
private theorem box14881_10_gram58_left_eq : splitChild? row14881Orientation.signs box14881_10_gram58_run0 0 0 3 11 (-71812525040120) false = box14881_10_gram58_left := by decide +kernel

private def box14881_10_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram58_run0 0 0 3 11 (-71812525040120) true).map Grid.toRows)
private def box14881_10_gram58_right : Option (Grid 12) := box14881_10_gram58_rightRows.map Grid.ofRows
private theorem box14881_10_gram58_right_eq : splitChild? row14881Orientation.signs box14881_10_gram58_run0 0 0 3 11 (-71812525040120) true = box14881_10_gram58_right := by decide +kernel

private def box14881_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram58_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_10_gram59_run0 : Option (Grid 12) := box14881_10_gram59_run0Rows.map Grid.ofRows
private theorem box14881_10_gram59_run0_eq : (box14881_10_gram58_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_10_gram59_run0 := by decide +kernel

private theorem box14881_10_gram59_run : box14881_10_gram58_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_10_gram59_run0 :=
  box14881_10_gram59_run0_eq

def box14881_10_gram59 : Tree 12 := .close 1 0xb031
private theorem box14881_10_gram59_checked : box14881_10_gram59.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram58_left = true :=
  Tree.checkToFrom_close_eq box14881_10_gram59_run (by decide +kernel)

private def box14881_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram58_right.bind (run row14881Orientation.signs 32 0x42a994b794a6a276a795a29596756475a57495b374b354b392b3b25372534253a592653243b192b042b032b06480b397637554b390b3b193978391839573a753b253659243b174814081b03192b032b075b8a59896b786b7b697b3976397b295b67587b395b392b381b3b19397836582b03192b075b886b753b7b397b097b29597b387b395b392b3b193b973))).map Grid.toRows)
private def box14881_10_gram60_run0 : Option (Grid 12) := box14881_10_gram60_run0Rows.map Grid.ofRows
private theorem box14881_10_gram60_run0_eq : (box14881_10_gram58_right.bind (run row14881Orientation.signs 32 0x42a994b794a6a276a795a29596756475a57495b374b354b392b3b25372534253a592653243b192b042b032b06480b397637554b390b3b193978391839573a753b253659243b174814081b03192b032b075b8a59896b786b7b697b3976397b295b67587b395b392b381b3b19397836582b03192b075b886b753b7b397b097b29597b387b395b392b3b193b973)) = box14881_10_gram60_run0 := by decide +kernel

private def box14881_10_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram60_run0.bind (run row14881Orientation.signs 32 0x42a994b794a6a276a795a29596756475a57495b374b354b392b3b25372534253a592653243b192b042b032b06480b397637554b390b3b193978391839573a753b253659243b174814081b031))).map Grid.toRows)
private def box14881_10_gram60_run32 : Option (Grid 12) := box14881_10_gram60_run32Rows.map Grid.ofRows
private theorem box14881_10_gram60_run32_eq : (box14881_10_gram60_run0.bind (run row14881Orientation.signs 32 0x42a994b794a6a276a795a29596756475a57495b374b354b392b3b25372534253a592653243b192b042b032b06480b397637554b390b3b193978391839573a753b253659243b174814081b031)) = box14881_10_gram60_run32 := by decide +kernel

private def box14881_10_gram60_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram60_run32.bind (run row14881Orientation.signs 6 0x42a994b794a6a276a795a295))).map Grid.toRows)
private def box14881_10_gram60_run64 : Option (Grid 12) := box14881_10_gram60_run64Rows.map Grid.ofRows
private theorem box14881_10_gram60_run64_eq : (box14881_10_gram60_run32.bind (run row14881Orientation.signs 6 0x42a994b794a6a276a795a295)) = box14881_10_gram60_run64 := by decide +kernel

private theorem box14881_10_gram60_run : box14881_10_gram58_right.bind (run row14881Orientation.signs 70 0x42a994b794a6a276a795a29596756475a57495b374b354b392b3b25372534253a592653243b192b042b032b06480b397637554b390b3b193978391839573a753b253659243b174814081b03192b032b075b8a59896b786b7b697b3976397b295b67587b395b392b381b3b19397836582b03192b075b886b753b7b397b097b29597b387b395b392b3b193b973) = box14881_10_gram60_run64 :=
  run_from_eq row14881Orientation.signs 32 38 0x42a994b794a6a276a795a29596756475a57495b374b354b392b3b25372534253a592653243b192b042b032b06480b397637554b390b3b193978391839573a753b253659243b174814081b03192b032b075b8a59896b786b7b697b3976397b295b67587b395b392b381b3b19397836582b03192b075b886b753b7b397b097b29597b387b395b392b3b193b973 box14881_10_gram60_run0_eq (run_from_eq row14881Orientation.signs 32 6 0x42a994b794a6a276a795a29596756475a57495b374b354b392b3b25372534253a592653243b192b042b032b06480b397637554b390b3b193978391839573a753b253659243b174814081b031 box14881_10_gram60_run32_eq (box14881_10_gram60_run64_eq))

def box14881_10_gram60 : Tree 12 := .close 70 0x42a994b794a6a276a795a29596756475a57495b374b354b392b3b25372534253a592653243b192b042b032b06480b397637554b390b3b193978391839573a753b253659243b174814081b03192b032b075b8a59896b786b7b697b3976397b295b67587b395b392b381b3b19397836582b03192b075b886b753b7b397b097b29597b387b395b392b3b193b973
private theorem box14881_10_gram60_checked : box14881_10_gram60.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram58_right = true :=
  Tree.checkToFrom_close_eq box14881_10_gram60_run (by decide +kernel)

def box14881_10_gram58 : Tree 12 := .split 8 0x92b0b097978353b7928587b395b3b973 3 11 (-71812525040120) box14881_10_gram59 box14881_10_gram60
private theorem box14881_10_gram58_checked : box14881_10_gram58.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram56_right = true :=
  Tree.checkToFrom_split_eq box14881_10_gram58_run box14881_10_gram58_left_eq box14881_10_gram58_right_eq box14881_10_gram59_checked box14881_10_gram60_checked

def box14881_10_gram56 : Tree 12 := .split 4 0xb397978387b1b041 3 11 (-84206351438047) box14881_10_gram57 box14881_10_gram58
theorem box14881_10_gram56_checked : box14881_10_gram56.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram16_right = true :=
  Tree.checkToFrom_split_eq box14881_10_gram56_run box14881_10_gram56_left_eq box14881_10_gram56_right_eq box14881_10_gram57_checked box14881_10_gram58_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
