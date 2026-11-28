module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box14.Bounds

/-! # Gram checks for row 22839 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22839_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram52_left.bind (run row22839Orientation.signs 9 0x6490a587a743605275324351853165405310))).map Grid.toRows)
private def box22839_14_gram53_run0 : Option (Grid 12) := box22839_14_gram53_run0Rows.map Grid.ofRows
private theorem box22839_14_gram53_run0_eq : (box22839_14_gram52_left.bind (run row22839Orientation.signs 9 0x6490a587a743605275324351853165405310)) = box22839_14_gram53_run0 := by decide +kernel

private theorem box22839_14_gram53_run : box22839_14_gram52_left.bind (run row22839Orientation.signs 9 0x6490a587a743605275324351853165405310) = box22839_14_gram53_run0 :=
  box22839_14_gram53_run0_eq

private def box22839_14_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram53_run0 0 0 4 5 (120713702512064) false).map Grid.toRows)
private def box22839_14_gram53_left : Option (Grid 12) := box22839_14_gram53_leftRows.map Grid.ofRows
private theorem box22839_14_gram53_left_eq : splitChild? row22839Orientation.signs box22839_14_gram53_run0 0 0 4 5 (120713702512064) false = box22839_14_gram53_left := by decide +kernel

private def box22839_14_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram53_run0 0 0 4 5 (120713702512064) true).map Grid.toRows)
private def box22839_14_gram53_right : Option (Grid 12) := box22839_14_gram53_rightRows.map Grid.ofRows
private theorem box22839_14_gram53_right_eq : splitChild? row22839Orientation.signs box22839_14_gram53_run0 0 0 4 5 (120713702512064) true = box22839_14_gram53_right := by decide +kernel

private theorem box22839_14_gram54_run : box22839_14_gram53_left.bind (run row22839Orientation.signs 0 0x0) = box22839_14_gram53_left :=
  run_from_zero row22839Orientation.signs 0 box22839_14_gram53_left

private def box22839_14_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram53_left 0 0 0 5 (186681702332351) false).map Grid.toRows)
private def box22839_14_gram54_left : Option (Grid 12) := box22839_14_gram54_leftRows.map Grid.ofRows
private theorem box22839_14_gram54_left_eq : splitChild? row22839Orientation.signs box22839_14_gram53_left 0 0 0 5 (186681702332351) false = box22839_14_gram54_left := by decide +kernel

private def box22839_14_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram53_left 0 0 0 5 (186681702332351) true).map Grid.toRows)
private def box22839_14_gram54_right : Option (Grid 12) := box22839_14_gram54_rightRows.map Grid.ofRows
private theorem box22839_14_gram54_right_eq : splitChild? row22839Orientation.signs box22839_14_gram53_left 0 0 0 5 (186681702332351) true = box22839_14_gram54_right := by decide +kernel

private def box22839_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram54_left.bind (run row22839Orientation.signs 32 0xb0a4a084b0548053b46084bab4a8b8a4b854b0546052b4a0b460654084bab895b054a05498536490b960b460a587b0548573b062605275326490b460954065403210b9a673858475b265605275327351405185313250215065405310))).map Grid.toRows)
private def box22839_14_gram55_run0 : Option (Grid 12) := box22839_14_gram55_run0Rows.map Grid.ofRows
private theorem box22839_14_gram55_run0_eq : (box22839_14_gram54_left.bind (run row22839Orientation.signs 32 0xb0a4a084b0548053b46084bab4a8b8a4b854b0546052b4a0b460654084bab895b054a05498536490b960b460a587b0548573b062605275326490b460954065403210b9a673858475b265605275327351405185313250215065405310)) = box22839_14_gram55_run0 := by decide +kernel

private def box22839_14_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram55_run0.bind (run row22839Orientation.signs 14 0xb0a4a084b0548053b46084bab4a8b8a4b854b0546052b4a0b4606540))).map Grid.toRows)
private def box22839_14_gram55_run32 : Option (Grid 12) := box22839_14_gram55_run32Rows.map Grid.ofRows
private theorem box22839_14_gram55_run32_eq : (box22839_14_gram55_run0.bind (run row22839Orientation.signs 14 0xb0a4a084b0548053b46084bab4a8b8a4b854b0546052b4a0b4606540)) = box22839_14_gram55_run32 := by decide +kernel

private theorem box22839_14_gram55_run : box22839_14_gram54_left.bind (run row22839Orientation.signs 46 0xb0a4a084b0548053b46084bab4a8b8a4b854b0546052b4a0b460654084bab895b054a05498536490b960b460a587b0548573b062605275326490b460954065403210b9a673858475b265605275327351405185313250215065405310) = box22839_14_gram55_run32 :=
  run_from_eq row22839Orientation.signs 32 14 0xb0a4a084b0548053b46084bab4a8b8a4b854b0546052b4a0b460654084bab895b054a05498536490b960b460a587b0548573b062605275326490b460954065403210b9a673858475b265605275327351405185313250215065405310 box22839_14_gram55_run0_eq (box22839_14_gram55_run32_eq)

def box22839_14_gram55 : Tree 12 := .close 46 0xb0a4a084b0548053b46084bab4a8b8a4b854b0546052b4a0b460654084bab895b054a05498536490b960b460a587b0548573b062605275326490b460954065403210b9a673858475b265605275327351405185313250215065405310
private theorem box22839_14_gram55_checked : box22839_14_gram55.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram54_left = true :=
  Tree.checkToFrom_close_eq box22839_14_gram55_run (by decide +kernel)

private def box22839_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram54_right.bind (run row22839Orientation.signs 32 0x854185ba84baa5b9a5b4b8a4a584a974b8548541b4a0b960b46084bab8a4a784b854b054b4a06490b46084bab895b0546052b4a0b960b4606540b0546490b460b095b054b06260526490b4606540b9a6a6b5b265a05498539753b062605265408475b265a574a743605275326490954065403210735143514051853121505310))).map Grid.toRows)
private def box22839_14_gram56_run0 : Option (Grid 12) := box22839_14_gram56_run0Rows.map Grid.ofRows
private theorem box22839_14_gram56_run0_eq : (box22839_14_gram54_right.bind (run row22839Orientation.signs 32 0x854185ba84baa5b9a5b4b8a4a584a974b8548541b4a0b960b46084bab8a4a784b854b054b4a06490b46084bab895b0546052b4a0b960b4606540b0546490b460b095b054b06260526490b4606540b9a6a6b5b265a05498539753b062605265408475b265a574a743605275326490954065403210735143514051853121505310)) = box22839_14_gram56_run0 := by decide +kernel

private def box22839_14_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram56_run0.bind (run row22839Orientation.signs 32 0x854185ba84baa5b9a5b4b8a4a584a974b8548541b4a0b960b46084bab8a4a784b854b054b4a06490b46084bab895b0546052b4a0b960b4606540b0546490b460))).map Grid.toRows)
private def box22839_14_gram56_run32 : Option (Grid 12) := box22839_14_gram56_run32Rows.map Grid.ofRows
private theorem box22839_14_gram56_run32_eq : (box22839_14_gram56_run0.bind (run row22839Orientation.signs 32 0x854185ba84baa5b9a5b4b8a4a584a974b8548541b4a0b960b46084bab8a4a784b854b054b4a06490b46084bab895b0546052b4a0b960b4606540b0546490b460)) = box22839_14_gram56_run32 := by decide +kernel

private theorem box22839_14_gram56_run : box22839_14_gram54_right.bind (run row22839Orientation.signs 64 0x854185ba84baa5b9a5b4b8a4a584a974b8548541b4a0b960b46084bab8a4a784b854b054b4a06490b46084bab895b0546052b4a0b960b4606540b0546490b460b095b054b06260526490b4606540b9a6a6b5b265a05498539753b062605265408475b265a574a743605275326490954065403210735143514051853121505310) = box22839_14_gram56_run32 :=
  run_from_eq row22839Orientation.signs 32 32 0x854185ba84baa5b9a5b4b8a4a584a974b8548541b4a0b960b46084bab8a4a784b854b054b4a06490b46084bab895b0546052b4a0b960b4606540b0546490b460b095b054b06260526490b4606540b9a6a6b5b265a05498539753b062605265408475b265a574a743605275326490954065403210735143514051853121505310 box22839_14_gram56_run0_eq (box22839_14_gram56_run32_eq)

def box22839_14_gram56 : Tree 12 := .close 64 0x854185ba84baa5b9a5b4b8a4a584a974b8548541b4a0b960b46084bab8a4a784b854b054b4a06490b46084bab895b0546052b4a0b960b4606540b0546490b460b095b054b06260526490b4606540b9a6a6b5b265a05498539753b062605265408475b265a574a743605275326490954065403210735143514051853121505310
private theorem box22839_14_gram56_checked : box22839_14_gram56.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram54_right = true :=
  Tree.checkToFrom_close_eq box22839_14_gram56_run (by decide +kernel)

def box22839_14_gram54 : Tree 12 := .split 0 0x0 0 5 (186681702332351) box22839_14_gram55 box22839_14_gram56
private theorem box22839_14_gram54_checked : box22839_14_gram54.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram53_left = true :=
  Tree.checkToFrom_split_eq box22839_14_gram54_run box22839_14_gram54_left_eq box22839_14_gram54_right_eq box22839_14_gram55_checked box22839_14_gram56_checked

private def box22839_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram53_right.bind (run row22839Orientation.signs 7 0xb354b154b460a640a05443514051))).map Grid.toRows)
private def box22839_14_gram57_run0 : Option (Grid 12) := box22839_14_gram57_run0Rows.map Grid.ofRows
private theorem box22839_14_gram57_run0_eq : (box22839_14_gram53_right.bind (run row22839Orientation.signs 7 0xb354b154b460a640a05443514051)) = box22839_14_gram57_run0 := by decide +kernel

private theorem box22839_14_gram57_run : box22839_14_gram53_right.bind (run row22839Orientation.signs 7 0xb354b154b460a640a05443514051) = box22839_14_gram57_run0 :=
  box22839_14_gram57_run0_eq

private def box22839_14_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram57_run0 0 0 0 5 (186681702332351) false).map Grid.toRows)
private def box22839_14_gram57_left : Option (Grid 12) := box22839_14_gram57_leftRows.map Grid.ofRows
private theorem box22839_14_gram57_left_eq : splitChild? row22839Orientation.signs box22839_14_gram57_run0 0 0 0 5 (186681702332351) false = box22839_14_gram57_left := by decide +kernel

private def box22839_14_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram57_run0 0 0 0 5 (186681702332351) true).map Grid.toRows)
private def box22839_14_gram57_right : Option (Grid 12) := box22839_14_gram57_rightRows.map Grid.ofRows
private theorem box22839_14_gram57_right_eq : splitChild? row22839Orientation.signs box22839_14_gram57_run0 0 0 0 5 (186681702332351) true = box22839_14_gram57_right := by decide +kernel

private def box22839_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram57_left.bind (run row22839Orientation.signs 32 0xb8548541b46084bab4a8b098b8a4b854b4a0b960b46084baa098b895b8a4b0549853b960b4608430b0958475a974a754b054857397538053a743b06275326490b46095403210a587b9a67385b2658573a7436052753273514351b05140518531215065405310))).map Grid.toRows)
private def box22839_14_gram58_run0 : Option (Grid 12) := box22839_14_gram58_run0Rows.map Grid.ofRows
private theorem box22839_14_gram58_run0_eq : (box22839_14_gram57_left.bind (run row22839Orientation.signs 32 0xb8548541b46084bab4a8b098b8a4b854b4a0b960b46084baa098b895b8a4b0549853b960b4608430b0958475a974a754b054857397538053a743b06275326490b46095403210a587b9a67385b2658573a7436052753273514351b05140518531215065405310)) = box22839_14_gram58_run0 := by decide +kernel

private def box22839_14_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram58_run0.bind (run row22839Orientation.signs 19 0xb8548541b46084bab4a8b098b8a4b854b4a0b960b46084baa098b895b8a4b0549853b960b460))).map Grid.toRows)
private def box22839_14_gram58_run32 : Option (Grid 12) := box22839_14_gram58_run32Rows.map Grid.ofRows
private theorem box22839_14_gram58_run32_eq : (box22839_14_gram58_run0.bind (run row22839Orientation.signs 19 0xb8548541b46084bab4a8b098b8a4b854b4a0b960b46084baa098b895b8a4b0549853b960b460)) = box22839_14_gram58_run32 := by decide +kernel

private theorem box22839_14_gram58_run : box22839_14_gram57_left.bind (run row22839Orientation.signs 51 0xb8548541b46084bab4a8b098b8a4b854b4a0b960b46084baa098b895b8a4b0549853b960b4608430b0958475a974a754b054857397538053a743b06275326490b46095403210a587b9a67385b2658573a7436052753273514351b05140518531215065405310) = box22839_14_gram58_run32 :=
  run_from_eq row22839Orientation.signs 32 19 0xb8548541b46084bab4a8b098b8a4b854b4a0b960b46084baa098b895b8a4b0549853b960b4608430b0958475a974a754b054857397538053a743b06275326490b46095403210a587b9a67385b2658573a7436052753273514351b05140518531215065405310 box22839_14_gram58_run0_eq (box22839_14_gram58_run32_eq)

def box22839_14_gram58 : Tree 12 := .close 51 0xb8548541b46084bab4a8b098b8a4b854b4a0b960b46084baa098b895b8a4b0549853b960b4608430b0958475a974a754b054857397538053a743b06275326490b46095403210a587b9a67385b2658573a7436052753273514351b05140518531215065405310
private theorem box22839_14_gram58_checked : box22839_14_gram58.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram57_left = true :=
  Tree.checkToFrom_close_eq box22839_14_gram58_run (by decide +kernel)

private def box22839_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram57_right.bind (run row22839Orientation.signs 32 0x8543854184ba8574b8548541b46084bab4a8b8a4b854b054b46084bab4a8b895b8a48574b054b960b46084bab895b054b960b460b054b460b9a6b0549853b043b4608475b354b0438571b4609540b3547154b0437532735143514051853132505310))).map Grid.toRows)
private def box22839_14_gram59_run0 : Option (Grid 12) := box22839_14_gram59_run0Rows.map Grid.ofRows
private theorem box22839_14_gram59_run0_eq : (box22839_14_gram57_right.bind (run row22839Orientation.signs 32 0x8543854184ba8574b8548541b46084bab4a8b8a4b854b054b46084bab4a8b895b8a48574b054b960b46084bab895b054b960b460b054b460b9a6b0549853b043b4608475b354b0438571b4609540b3547154b0437532735143514051853132505310)) = box22839_14_gram59_run0 := by decide +kernel

private def box22839_14_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram59_run0.bind (run row22839Orientation.signs 17 0x8543854184ba8574b8548541b46084bab4a8b8a4b854b054b46084bab4a8b895b8a4))).map Grid.toRows)
private def box22839_14_gram59_run32 : Option (Grid 12) := box22839_14_gram59_run32Rows.map Grid.ofRows
private theorem box22839_14_gram59_run32_eq : (box22839_14_gram59_run0.bind (run row22839Orientation.signs 17 0x8543854184ba8574b8548541b46084bab4a8b8a4b854b054b46084bab4a8b895b8a4)) = box22839_14_gram59_run32 := by decide +kernel

private theorem box22839_14_gram59_run : box22839_14_gram57_right.bind (run row22839Orientation.signs 49 0x8543854184ba8574b8548541b46084bab4a8b8a4b854b054b46084bab4a8b895b8a48574b054b960b46084bab895b054b960b460b054b460b9a6b0549853b043b4608475b354b0438571b4609540b3547154b0437532735143514051853132505310) = box22839_14_gram59_run32 :=
  run_from_eq row22839Orientation.signs 32 17 0x8543854184ba8574b8548541b46084bab4a8b8a4b854b054b46084bab4a8b895b8a48574b054b960b46084bab895b054b960b460b054b460b9a6b0549853b043b4608475b354b0438571b4609540b3547154b0437532735143514051853132505310 box22839_14_gram59_run0_eq (box22839_14_gram59_run32_eq)

def box22839_14_gram59 : Tree 12 := .close 49 0x8543854184ba8574b8548541b46084bab4a8b8a4b854b054b46084bab4a8b895b8a48574b054b960b46084bab895b054b960b460b054b460b9a6b0549853b043b4608475b354b0438571b4609540b3547154b0437532735143514051853132505310
private theorem box22839_14_gram59_checked : box22839_14_gram59.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram57_right = true :=
  Tree.checkToFrom_close_eq box22839_14_gram59_run (by decide +kernel)

def box22839_14_gram57 : Tree 12 := .split 7 0xb354b154b460a640a05443514051 0 5 (186681702332351) box22839_14_gram58 box22839_14_gram59
private theorem box22839_14_gram57_checked : box22839_14_gram57.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram53_right = true :=
  Tree.checkToFrom_split_eq box22839_14_gram57_run box22839_14_gram57_left_eq box22839_14_gram57_right_eq box22839_14_gram58_checked box22839_14_gram59_checked

def box22839_14_gram53 : Tree 12 := .split 9 0x6490a587a743605275324351853165405310 4 5 (120713702512064) box22839_14_gram54 box22839_14_gram57
theorem box22839_14_gram53_checked : box22839_14_gram53.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram52_left = true :=
  Tree.checkToFrom_split_eq box22839_14_gram53_run box22839_14_gram53_left_eq box22839_14_gram53_right_eq box22839_14_gram54_checked box22839_14_gram57_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
