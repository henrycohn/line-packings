module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box15.Bounds

/-! # Gram checks for row 22839 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22839_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram48_left.bind (run row22839Orientation.signs 9 0x6490a587a743605243518051405165405310))).map Grid.toRows)
private def box22839_15_gram49_run0 : Option (Grid 12) := box22839_15_gram49_run0Rows.map Grid.ofRows
private theorem box22839_15_gram49_run0_eq : (box22839_15_gram48_left.bind (run row22839Orientation.signs 9 0x6490a587a743605243518051405165405310)) = box22839_15_gram49_run0 := by decide +kernel

private theorem box22839_15_gram49_run : box22839_15_gram48_left.bind (run row22839Orientation.signs 9 0x6490a587a743605243518051405165405310) = box22839_15_gram49_run0 :=
  box22839_15_gram49_run0_eq

private def box22839_15_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram49_run0 0 0 4 5 (119102371233177) false).map Grid.toRows)
private def box22839_15_gram49_left : Option (Grid 12) := box22839_15_gram49_leftRows.map Grid.ofRows
private theorem box22839_15_gram49_left_eq : splitChild? row22839Orientation.signs box22839_15_gram49_run0 0 0 4 5 (119102371233177) false = box22839_15_gram49_left := by decide +kernel

private def box22839_15_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram49_run0 0 0 4 5 (119102371233177) true).map Grid.toRows)
private def box22839_15_gram49_right : Option (Grid 12) := box22839_15_gram49_rightRows.map Grid.ofRows
private theorem box22839_15_gram49_right_eq : splitChild? row22839Orientation.signs box22839_15_gram49_run0 0 0 4 5 (119102371233177) true = box22839_15_gram49_right := by decide +kernel

private def box22839_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram49_left.bind (run row22839Orientation.signs 2 0xa7434351))).map Grid.toRows)
private def box22839_15_gram50_run0 : Option (Grid 12) := box22839_15_gram50_run0Rows.map Grid.ofRows
private theorem box22839_15_gram50_run0_eq : (box22839_15_gram49_left.bind (run row22839Orientation.signs 2 0xa7434351)) = box22839_15_gram50_run0 := by decide +kernel

private theorem box22839_15_gram50_run : box22839_15_gram49_left.bind (run row22839Orientation.signs 2 0xa7434351) = box22839_15_gram50_run0 :=
  box22839_15_gram50_run0_eq

private def box22839_15_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram50_run0 0 0 0 5 (188495637241010) false).map Grid.toRows)
private def box22839_15_gram50_left : Option (Grid 12) := box22839_15_gram50_leftRows.map Grid.ofRows
private theorem box22839_15_gram50_left_eq : splitChild? row22839Orientation.signs box22839_15_gram50_run0 0 0 0 5 (188495637241010) false = box22839_15_gram50_left := by decide +kernel

private def box22839_15_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram50_run0 0 0 0 5 (188495637241010) true).map Grid.toRows)
private def box22839_15_gram50_right : Option (Grid 12) := box22839_15_gram50_rightRows.map Grid.ofRows
private theorem box22839_15_gram50_right_eq : splitChild? row22839Orientation.signs box22839_15_gram50_run0 0 0 0 5 (188495637241010) true = box22839_15_gram50_right := by decide +kernel

private def box22839_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram50_left.bind (run row22839Orientation.signs 32 0x40b6b48585b4b8a4b0a4a084b854b4a06490b46084bab8a4b854b0546052b4a06490b460654084bab895b054a0549853805360526490b960b4606540a587b9a68475b0548573b062605275326490b4609540654032107385b265605275327351405185313250215065405310))).map Grid.toRows)
private def box22839_15_gram51_run0 : Option (Grid 12) := box22839_15_gram51_run0Rows.map Grid.ofRows
private theorem box22839_15_gram51_run0_eq : (box22839_15_gram50_left.bind (run row22839Orientation.signs 32 0x40b6b48585b4b8a4b0a4a084b854b4a06490b46084bab8a4b854b0546052b4a06490b460654084bab895b054a0549853805360526490b960b4606540a587b9a68475b0548573b062605275326490b4609540654032107385b265605275327351405185313250215065405310)) = box22839_15_gram51_run0 := by decide +kernel

private def box22839_15_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram51_run0.bind (run row22839Orientation.signs 22 0x40b6b48585b4b8a4b0a4a084b854b4a06490b46084bab8a4b854b0546052b4a06490b460654084bab895b054))).map Grid.toRows)
private def box22839_15_gram51_run32 : Option (Grid 12) := box22839_15_gram51_run32Rows.map Grid.ofRows
private theorem box22839_15_gram51_run32_eq : (box22839_15_gram51_run0.bind (run row22839Orientation.signs 22 0x40b6b48585b4b8a4b0a4a084b854b4a06490b46084bab8a4b854b0546052b4a06490b460654084bab895b054)) = box22839_15_gram51_run32 := by decide +kernel

private theorem box22839_15_gram51_run : box22839_15_gram50_left.bind (run row22839Orientation.signs 54 0x40b6b48585b4b8a4b0a4a084b854b4a06490b46084bab8a4b854b0546052b4a06490b460654084bab895b054a0549853805360526490b960b4606540a587b9a68475b0548573b062605275326490b4609540654032107385b265605275327351405185313250215065405310) = box22839_15_gram51_run32 :=
  run_from_eq row22839Orientation.signs 32 22 0x40b6b48585b4b8a4b0a4a084b854b4a06490b46084bab8a4b854b0546052b4a06490b460654084bab895b054a0549853805360526490b960b4606540a587b9a68475b0548573b062605275326490b4609540654032107385b265605275327351405185313250215065405310 box22839_15_gram51_run0_eq (box22839_15_gram51_run32_eq)

def box22839_15_gram51 : Tree 12 := .close 54 0x40b6b48585b4b8a4b0a4a084b854b4a06490b46084bab8a4b854b0546052b4a06490b460654084bab895b054a0549853805360526490b960b4606540a587b9a68475b0548573b062605275326490b4609540654032107385b265605275327351405185313250215065405310
private theorem box22839_15_gram51_checked : box22839_15_gram51.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram50_left = true :=
  Tree.checkToFrom_close_eq box22839_15_gram51_run (by decide +kernel)

private def box22839_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram50_right.bind (run row22839Orientation.signs 16 0xb354b460b9a6a6b5b062b265a574753265403210735143514051853121505310))).map Grid.toRows)
private def box22839_15_gram52_run0 : Option (Grid 12) := box22839_15_gram52_run0Rows.map Grid.ofRows
private theorem box22839_15_gram52_run0_eq : (box22839_15_gram50_right.bind (run row22839Orientation.signs 16 0xb354b460b9a6a6b5b062b265a574753265403210735143514051853121505310)) = box22839_15_gram52_run0 := by decide +kernel

private theorem box22839_15_gram52_run : box22839_15_gram50_right.bind (run row22839Orientation.signs 16 0xb354b460b9a6a6b5b062b265a574753265403210735143514051853121505310) = box22839_15_gram52_run0 :=
  box22839_15_gram52_run0_eq

private def box22839_15_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram52_run0 0 0 4 5 (114802236396423) false).map Grid.toRows)
private def box22839_15_gram52_left : Option (Grid 12) := box22839_15_gram52_leftRows.map Grid.ofRows
private theorem box22839_15_gram52_left_eq : splitChild? row22839Orientation.signs box22839_15_gram52_run0 0 0 4 5 (114802236396423) false = box22839_15_gram52_left := by decide +kernel

private def box22839_15_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram52_run0 0 0 4 5 (114802236396423) true).map Grid.toRows)
private def box22839_15_gram52_right : Option (Grid 12) := box22839_15_gram52_rightRows.map Grid.ofRows
private theorem box22839_15_gram52_right_eq : splitChild? row22839Orientation.signs box22839_15_gram52_run0 0 0 4 5 (114802236396423) true = box22839_15_gram52_right := by decide +kernel

private def box22839_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram52_left.bind (run row22839Orientation.signs 32 0x54baa587a5b485b4b8a4b4a0b46084bab854b054b4a0b46084bab895b054a0549853b4a06490b960b4609540b0958475a574b054a054b043904360524351405195406540))).map Grid.toRows)
private def box22839_15_gram53_run0 : Option (Grid 12) := box22839_15_gram53_run0Rows.map Grid.ofRows
private theorem box22839_15_gram53_run0_eq : (box22839_15_gram52_left.bind (run row22839Orientation.signs 32 0x54baa587a5b485b4b8a4b4a0b46084bab854b054b4a0b46084bab895b054a0549853b4a06490b960b4609540b0958475a574b054a054b043904360524351405195406540)) = box22839_15_gram53_run0 := by decide +kernel

private def box22839_15_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram53_run0.bind (run row22839Orientation.signs 2 0x54baa587))).map Grid.toRows)
private def box22839_15_gram53_run32 : Option (Grid 12) := box22839_15_gram53_run32Rows.map Grid.ofRows
private theorem box22839_15_gram53_run32_eq : (box22839_15_gram53_run0.bind (run row22839Orientation.signs 2 0x54baa587)) = box22839_15_gram53_run32 := by decide +kernel

private theorem box22839_15_gram53_run : box22839_15_gram52_left.bind (run row22839Orientation.signs 34 0x54baa587a5b485b4b8a4b4a0b46084bab854b054b4a0b46084bab895b054a0549853b4a06490b960b4609540b0958475a574b054a054b043904360524351405195406540) = box22839_15_gram53_run32 :=
  run_from_eq row22839Orientation.signs 32 2 0x54baa587a5b485b4b8a4b4a0b46084bab854b054b4a0b46084bab895b054a0549853b4a06490b960b4609540b0958475a574b054a054b043904360524351405195406540 box22839_15_gram53_run0_eq (box22839_15_gram53_run32_eq)

def box22839_15_gram53 : Tree 12 := .close 34 0x54baa587a5b485b4b8a4b4a0b46084bab854b054b4a0b46084bab895b054a0549853b4a06490b960b4609540b0958475a574b054a054b043904360524351405195406540
private theorem box22839_15_gram53_checked : box22839_15_gram53.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram52_left = true :=
  Tree.checkToFrom_close_eq box22839_15_gram53_run (by decide +kernel)

private def box22839_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram52_right.bind (run row22839Orientation.signs 31 0x8574854184bab8a4b854b4a0b46084bab8a4b854b054b4a0b46084bab895b054a05498538571b960b4609540b0958475a5747154b054b043435140519540))).map Grid.toRows)
private def box22839_15_gram54_run0 : Option (Grid 12) := box22839_15_gram54_run0Rows.map Grid.ofRows
private theorem box22839_15_gram54_run0_eq : (box22839_15_gram52_right.bind (run row22839Orientation.signs 31 0x8574854184bab8a4b854b4a0b46084bab8a4b854b054b4a0b46084bab895b054a05498538571b960b4609540b0958475a5747154b054b043435140519540)) = box22839_15_gram54_run0 := by decide +kernel

private theorem box22839_15_gram54_run : box22839_15_gram52_right.bind (run row22839Orientation.signs 31 0x8574854184bab8a4b854b4a0b46084bab8a4b854b054b4a0b46084bab895b054a05498538571b960b4609540b0958475a5747154b054b043435140519540) = box22839_15_gram54_run0 :=
  box22839_15_gram54_run0_eq

def box22839_15_gram54 : Tree 12 := .close 31 0x8574854184bab8a4b854b4a0b46084bab8a4b854b054b4a0b46084bab895b054a05498538571b960b4609540b0958475a5747154b054b043435140519540
private theorem box22839_15_gram54_checked : box22839_15_gram54.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram52_right = true :=
  Tree.checkToFrom_close_eq box22839_15_gram54_run (by decide +kernel)

def box22839_15_gram52 : Tree 12 := .split 16 0xb354b460b9a6a6b5b062b265a574753265403210735143514051853121505310 4 5 (114802236396423) box22839_15_gram53 box22839_15_gram54
private theorem box22839_15_gram52_checked : box22839_15_gram52.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram50_right = true :=
  Tree.checkToFrom_split_eq box22839_15_gram52_run box22839_15_gram52_left_eq box22839_15_gram52_right_eq box22839_15_gram53_checked box22839_15_gram54_checked

def box22839_15_gram50 : Tree 12 := .split 2 0xa7434351 0 5 (188495637241010) box22839_15_gram51 box22839_15_gram52
private theorem box22839_15_gram50_checked : box22839_15_gram50.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram49_left = true :=
  Tree.checkToFrom_split_eq box22839_15_gram50_run box22839_15_gram50_left_eq box22839_15_gram50_right_eq box22839_15_gram51_checked box22839_15_gram52_checked

private def box22839_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram49_right.bind (run row22839Orientation.signs 3 0xb354b4604351))).map Grid.toRows)
private def box22839_15_gram55_run0 : Option (Grid 12) := box22839_15_gram55_run0Rows.map Grid.ofRows
private theorem box22839_15_gram55_run0_eq : (box22839_15_gram49_right.bind (run row22839Orientation.signs 3 0xb354b4604351)) = box22839_15_gram55_run0 := by decide +kernel

private theorem box22839_15_gram55_run : box22839_15_gram49_right.bind (run row22839Orientation.signs 3 0xb354b4604351) = box22839_15_gram55_run0 :=
  box22839_15_gram55_run0_eq

private def box22839_15_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram55_run0 0 0 0 5 (188495637241010) false).map Grid.toRows)
private def box22839_15_gram55_left : Option (Grid 12) := box22839_15_gram55_leftRows.map Grid.ofRows
private theorem box22839_15_gram55_left_eq : splitChild? row22839Orientation.signs box22839_15_gram55_run0 0 0 0 5 (188495637241010) false = box22839_15_gram55_left := by decide +kernel

private def box22839_15_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram55_run0 0 0 0 5 (188495637241010) true).map Grid.toRows)
private def box22839_15_gram55_right : Option (Grid 12) := box22839_15_gram55_rightRows.map Grid.ofRows
private theorem box22839_15_gram55_right_eq : splitChild? row22839Orientation.signs box22839_15_gram55_run0 0 0 0 5 (188495637241010) true = box22839_15_gram55_right := by decide +kernel

private def box22839_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram55_left.bind (run row22839Orientation.signs 32 0x40b5b485b8a4b0a4a084b4a0b46084bab8a4b854b054b4a0b46084bab895b054a05498538053b960b460a587b095b0548573b052b460b9a6a6b5b2959253a743b06275326490954065403210a58773858475b2656052753273514351405185313250215065405310))).map Grid.toRows)
private def box22839_15_gram56_run0 : Option (Grid 12) := box22839_15_gram56_run0Rows.map Grid.ofRows
private theorem box22839_15_gram56_run0_eq : (box22839_15_gram55_left.bind (run row22839Orientation.signs 32 0x40b5b485b8a4b0a4a084b4a0b46084bab8a4b854b054b4a0b46084bab895b054a05498538053b960b460a587b095b0548573b052b460b9a6a6b5b2959253a743b06275326490954065403210a58773858475b2656052753273514351405185313250215065405310)) = box22839_15_gram56_run0 := by decide +kernel

private def box22839_15_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram56_run0.bind (run row22839Orientation.signs 20 0x40b5b485b8a4b0a4a084b4a0b46084bab8a4b854b054b4a0b46084bab895b054a05498538053b960))).map Grid.toRows)
private def box22839_15_gram56_run32 : Option (Grid 12) := box22839_15_gram56_run32Rows.map Grid.ofRows
private theorem box22839_15_gram56_run32_eq : (box22839_15_gram56_run0.bind (run row22839Orientation.signs 20 0x40b5b485b8a4b0a4a084b4a0b46084bab8a4b854b054b4a0b46084bab895b054a05498538053b960)) = box22839_15_gram56_run32 := by decide +kernel

private theorem box22839_15_gram56_run : box22839_15_gram55_left.bind (run row22839Orientation.signs 52 0x40b5b485b8a4b0a4a084b4a0b46084bab8a4b854b054b4a0b46084bab895b054a05498538053b960b460a587b095b0548573b052b460b9a6a6b5b2959253a743b06275326490954065403210a58773858475b2656052753273514351405185313250215065405310) = box22839_15_gram56_run32 :=
  run_from_eq row22839Orientation.signs 32 20 0x40b5b485b8a4b0a4a084b4a0b46084bab8a4b854b054b4a0b46084bab895b054a05498538053b960b460a587b095b0548573b052b460b9a6a6b5b2959253a743b06275326490954065403210a58773858475b2656052753273514351405185313250215065405310 box22839_15_gram56_run0_eq (box22839_15_gram56_run32_eq)

def box22839_15_gram56 : Tree 12 := .close 52 0x40b5b485b8a4b0a4a084b4a0b46084bab8a4b854b054b4a0b46084bab895b054a05498538053b960b460a587b095b0548573b052b460b9a6a6b5b2959253a743b06275326490954065403210a58773858475b2656052753273514351405185313250215065405310
private theorem box22839_15_gram56_checked : box22839_15_gram56.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram55_left = true :=
  Tree.checkToFrom_close_eq box22839_15_gram56_run (by decide +kernel)

private def box22839_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram55_right.bind (run row22839Orientation.signs 32 0x84baa587b895a784b054b4a0b960b46084bab054b4a0b460b054b4a0b460b054a054b4a0b460a587a784b054a054b46084baa587b895a784b054b960b46084bab895b054b960b460b054b460b054b460b9a69853b04385328475b35482537532b46095403210b0438271735143514051853121505310))).map Grid.toRows)
private def box22839_15_gram57_run0 : Option (Grid 12) := box22839_15_gram57_run0Rows.map Grid.ofRows
private theorem box22839_15_gram57_run0_eq : (box22839_15_gram55_right.bind (run row22839Orientation.signs 32 0x84baa587b895a784b054b4a0b960b46084bab054b4a0b460b054b4a0b460b054a054b4a0b460a587a784b054a054b46084baa587b895a784b054b960b46084bab895b054b960b460b054b460b054b460b9a69853b04385328475b35482537532b46095403210b0438271735143514051853121505310)) = box22839_15_gram57_run0 := by decide +kernel

private def box22839_15_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram57_run0.bind (run row22839Orientation.signs 27 0x84baa587b895a784b054b4a0b960b46084bab054b4a0b460b054b4a0b460b054a054b4a0b460a587a784b054a054b46084baa587b895))).map Grid.toRows)
private def box22839_15_gram57_run32 : Option (Grid 12) := box22839_15_gram57_run32Rows.map Grid.ofRows
private theorem box22839_15_gram57_run32_eq : (box22839_15_gram57_run0.bind (run row22839Orientation.signs 27 0x84baa587b895a784b054b4a0b960b46084bab054b4a0b460b054b4a0b460b054a054b4a0b460a587a784b054a054b46084baa587b895)) = box22839_15_gram57_run32 := by decide +kernel

private theorem box22839_15_gram57_run : box22839_15_gram55_right.bind (run row22839Orientation.signs 59 0x84baa587b895a784b054b4a0b960b46084bab054b4a0b460b054b4a0b460b054a054b4a0b460a587a784b054a054b46084baa587b895a784b054b960b46084bab895b054b960b460b054b460b054b460b9a69853b04385328475b35482537532b46095403210b0438271735143514051853121505310) = box22839_15_gram57_run32 :=
  run_from_eq row22839Orientation.signs 32 27 0x84baa587b895a784b054b4a0b960b46084bab054b4a0b460b054b4a0b460b054a054b4a0b460a587a784b054a054b46084baa587b895a784b054b960b46084bab895b054b960b460b054b460b054b460b9a69853b04385328475b35482537532b46095403210b0438271735143514051853121505310 box22839_15_gram57_run0_eq (box22839_15_gram57_run32_eq)

private def box22839_15_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram57_run32 0 0 4 5 (123402506069931) false).map Grid.toRows)
private def box22839_15_gram57_left : Option (Grid 12) := box22839_15_gram57_leftRows.map Grid.ofRows
private theorem box22839_15_gram57_left_eq : splitChild? row22839Orientation.signs box22839_15_gram57_run32 0 0 4 5 (123402506069931) false = box22839_15_gram57_left := by decide +kernel

private def box22839_15_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram57_run32 0 0 4 5 (123402506069931) true).map Grid.toRows)
private def box22839_15_gram57_right : Option (Grid 12) := box22839_15_gram57_rightRows.map Grid.ofRows
private theorem box22839_15_gram57_right_eq : splitChild? row22839Orientation.signs box22839_15_gram57_run32 0 0 4 5 (123402506069931) true = box22839_15_gram57_right := by decide +kernel

private def box22839_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram57_left.bind (run row22839Orientation.signs 30 0xb8a4b8548541b46084bab4a8b8a4b854b054b4a0b46084bab8a4b854b054a054b4a0b46084bab8958475a5748574b054a0544051b4a0b960b4609540))).map Grid.toRows)
private def box22839_15_gram58_run0 : Option (Grid 12) := box22839_15_gram58_run0Rows.map Grid.ofRows
private theorem box22839_15_gram58_run0_eq : (box22839_15_gram57_left.bind (run row22839Orientation.signs 30 0xb8a4b8548541b46084bab4a8b8a4b854b054b4a0b46084bab8a4b854b054a054b4a0b46084bab8958475a5748574b054a0544051b4a0b960b4609540)) = box22839_15_gram58_run0 := by decide +kernel

private theorem box22839_15_gram58_run : box22839_15_gram57_left.bind (run row22839Orientation.signs 30 0xb8a4b8548541b46084bab4a8b8a4b854b054b4a0b46084bab8a4b854b054a054b4a0b46084bab8958475a5748574b054a0544051b4a0b960b4609540) = box22839_15_gram58_run0 :=
  box22839_15_gram58_run0_eq

def box22839_15_gram58 : Tree 12 := .close 30 0xb8a4b8548541b46084bab4a8b8a4b854b054b4a0b46084bab8a4b854b054a054b4a0b46084bab8958475a5748574b054a0544051b4a0b960b4609540
private theorem box22839_15_gram58_checked : box22839_15_gram58.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram57_left = true :=
  Tree.checkToFrom_close_eq box22839_15_gram58_run (by decide +kernel)

private def box22839_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram57_right.bind (run row22839Orientation.signs 32 0xb185b8a4b1a4a1848574b854b154a15481548541b46084bab4a8b8a48574b854b054b4a0b46084bab8958574b054a05498539541b4a06490b960b460954084baa587b8958475b8a48574b054a0549143904343514051b4a09540))).map Grid.toRows)
private def box22839_15_gram59_run0 : Option (Grid 12) := box22839_15_gram59_run0Rows.map Grid.ofRows
private theorem box22839_15_gram59_run0_eq : (box22839_15_gram57_right.bind (run row22839Orientation.signs 32 0xb185b8a4b1a4a1848574b854b154a15481548541b46084bab4a8b8a48574b854b054b4a0b46084bab8958574b054a05498539541b4a06490b960b460954084baa587b8958475b8a48574b054a0549143904343514051b4a09540)) = box22839_15_gram59_run0 := by decide +kernel

private def box22839_15_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram59_run0.bind (run row22839Orientation.signs 13 0xb185b8a4b1a4a1848574b854b154a15481548541b46084bab4a8))).map Grid.toRows)
private def box22839_15_gram59_run32 : Option (Grid 12) := box22839_15_gram59_run32Rows.map Grid.ofRows
private theorem box22839_15_gram59_run32_eq : (box22839_15_gram59_run0.bind (run row22839Orientation.signs 13 0xb185b8a4b1a4a1848574b854b154a15481548541b46084bab4a8)) = box22839_15_gram59_run32 := by decide +kernel

private theorem box22839_15_gram59_run : box22839_15_gram57_right.bind (run row22839Orientation.signs 45 0xb185b8a4b1a4a1848574b854b154a15481548541b46084bab4a8b8a48574b854b054b4a0b46084bab8958574b054a05498539541b4a06490b960b460954084baa587b8958475b8a48574b054a0549143904343514051b4a09540) = box22839_15_gram59_run32 :=
  run_from_eq row22839Orientation.signs 32 13 0xb185b8a4b1a4a1848574b854b154a15481548541b46084bab4a8b8a48574b854b054b4a0b46084bab8958574b054a05498539541b4a06490b960b460954084baa587b8958475b8a48574b054a0549143904343514051b4a09540 box22839_15_gram59_run0_eq (box22839_15_gram59_run32_eq)

def box22839_15_gram59 : Tree 12 := .close 45 0xb185b8a4b1a4a1848574b854b154a15481548541b46084bab4a8b8a48574b854b054b4a0b46084bab8958574b054a05498539541b4a06490b960b460954084baa587b8958475b8a48574b054a0549143904343514051b4a09540
private theorem box22839_15_gram59_checked : box22839_15_gram59.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram57_right = true :=
  Tree.checkToFrom_close_eq box22839_15_gram59_run (by decide +kernel)

def box22839_15_gram57 : Tree 12 := .split 59 0x84baa587b895a784b054b4a0b960b46084bab054b4a0b460b054b4a0b460b054a054b4a0b460a587a784b054a054b46084baa587b895a784b054b960b46084bab895b054b960b460b054b460b054b460b9a69853b04385328475b35482537532b46095403210b0438271735143514051853121505310 4 5 (123402506069931) box22839_15_gram58 box22839_15_gram59
private theorem box22839_15_gram57_checked : box22839_15_gram57.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram55_right = true :=
  Tree.checkToFrom_split_eq box22839_15_gram57_run box22839_15_gram57_left_eq box22839_15_gram57_right_eq box22839_15_gram58_checked box22839_15_gram59_checked

def box22839_15_gram55 : Tree 12 := .split 3 0xb354b4604351 0 5 (188495637241010) box22839_15_gram56 box22839_15_gram57
private theorem box22839_15_gram55_checked : box22839_15_gram55.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram49_right = true :=
  Tree.checkToFrom_split_eq box22839_15_gram55_run box22839_15_gram55_left_eq box22839_15_gram55_right_eq box22839_15_gram56_checked box22839_15_gram57_checked

def box22839_15_gram49 : Tree 12 := .split 9 0x6490a587a743605243518051405165405310 4 5 (119102371233177) box22839_15_gram50 box22839_15_gram55
theorem box22839_15_gram49_checked : box22839_15_gram49.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram48_left = true :=
  Tree.checkToFrom_split_eq box22839_15_gram49_run box22839_15_gram49_left_eq box22839_15_gram49_right_eq box22839_15_gram50_checked box22839_15_gram55_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
