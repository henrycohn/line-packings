module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box11.Bounds

/-! # Gram checks for row 22839 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box22839_11_gram49_run : box22839_11_gram45_right.bind (run row22839Orientation.signs 0 0x0) = box22839_11_gram45_right :=
  run_from_zero row22839Orientation.signs 0 box22839_11_gram45_right

private def box22839_11_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram45_right 0 0 4 5 (135726191506515) false).map Grid.toRows)
private def box22839_11_gram49_left : Option (Grid 12) := box22839_11_gram49_leftRows.map Grid.ofRows
private theorem box22839_11_gram49_left_eq : splitChild? row22839Orientation.signs box22839_11_gram45_right 0 0 4 5 (135726191506515) false = box22839_11_gram49_left := by decide +kernel

private def box22839_11_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram45_right 0 0 4 5 (135726191506515) true).map Grid.toRows)
private def box22839_11_gram49_right : Option (Grid 12) := box22839_11_gram49_rightRows.map Grid.ofRows
private theorem box22839_11_gram49_right_eq : splitChild? row22839Orientation.signs box22839_11_gram45_right 0 0 4 5 (135726191506515) true = box22839_11_gram49_right := by decide +kernel

private theorem box22839_11_gram50_run : box22839_11_gram49_left.bind (run row22839Orientation.signs 0 0x0) = box22839_11_gram49_left :=
  run_from_zero row22839Orientation.signs 0 box22839_11_gram49_left

private def box22839_11_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram49_left 0 0 0 5 (190097087774079) false).map Grid.toRows)
private def box22839_11_gram50_left : Option (Grid 12) := box22839_11_gram50_leftRows.map Grid.ofRows
private theorem box22839_11_gram50_left_eq : splitChild? row22839Orientation.signs box22839_11_gram49_left 0 0 0 5 (190097087774079) false = box22839_11_gram50_left := by decide +kernel

private def box22839_11_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram49_left 0 0 0 5 (190097087774079) true).map Grid.toRows)
private def box22839_11_gram50_right : Option (Grid 12) := box22839_11_gram50_rightRows.map Grid.ofRows
private theorem box22839_11_gram50_right_eq : splitChild? row22839Orientation.signs box22839_11_gram49_left 0 0 0 5 (190097087774079) true = box22839_11_gram50_right := by decide +kernel

private def box22839_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram50_left.bind (run row22839Orientation.signs 10 0x7532321064906052735140518531215065405310))).map Grid.toRows)
private def box22839_11_gram51_run0 : Option (Grid 12) := box22839_11_gram51_run0Rows.map Grid.ofRows
private theorem box22839_11_gram51_run0_eq : (box22839_11_gram50_left.bind (run row22839Orientation.signs 10 0x7532321064906052735140518531215065405310)) = box22839_11_gram51_run0 := by decide +kernel

private theorem box22839_11_gram51_run : box22839_11_gram50_left.bind (run row22839Orientation.signs 10 0x7532321064906052735140518531215065405310) = box22839_11_gram51_run0 :=
  box22839_11_gram51_run0_eq

private def box22839_11_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram51_run0 0 0 4 5 (125784238625188) false).map Grid.toRows)
private def box22839_11_gram51_left : Option (Grid 12) := box22839_11_gram51_leftRows.map Grid.ofRows
private theorem box22839_11_gram51_left_eq : splitChild? row22839Orientation.signs box22839_11_gram51_run0 0 0 4 5 (125784238625188) false = box22839_11_gram51_left := by decide +kernel

private def box22839_11_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram51_run0 0 0 4 5 (125784238625188) true).map Grid.toRows)
private def box22839_11_gram51_right : Option (Grid 12) := box22839_11_gram51_rightRows.map Grid.ofRows
private theorem box22839_11_gram51_right_eq : splitChild? row22839Orientation.signs box22839_11_gram51_run0 0 0 4 5 (125784238625188) true = box22839_11_gram51_right := by decide +kernel

private def box22839_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram51_left.bind (run row22839Orientation.signs 32 0x84ba8475b8a4b8548541b46084bab4a88475b854b054854184bab4a8b8a4b854b46084bab854b054b46084bab854b054b46084bab895b054b960b460b054b460b054b4609853b062857195408475b265715440516540))).map Grid.toRows)
private def box22839_11_gram52_run0 : Option (Grid 12) := box22839_11_gram52_run0Rows.map Grid.ofRows
private theorem box22839_11_gram52_run0_eq : (box22839_11_gram51_left.bind (run row22839Orientation.signs 32 0x84ba8475b8a4b8548541b46084bab4a88475b854b054854184bab4a8b8a4b854b46084bab854b054b46084bab854b054b46084bab895b054b960b460b054b460b054b4609853b062857195408475b265715440516540)) = box22839_11_gram52_run0 := by decide +kernel

private def box22839_11_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram52_run0.bind (run row22839Orientation.signs 11 0x84ba8475b8a4b8548541b46084bab4a88475b854b054))).map Grid.toRows)
private def box22839_11_gram52_run32 : Option (Grid 12) := box22839_11_gram52_run32Rows.map Grid.ofRows
private theorem box22839_11_gram52_run32_eq : (box22839_11_gram52_run0.bind (run row22839Orientation.signs 11 0x84ba8475b8a4b8548541b46084bab4a88475b854b054)) = box22839_11_gram52_run32 := by decide +kernel

private theorem box22839_11_gram52_run : box22839_11_gram51_left.bind (run row22839Orientation.signs 43 0x84ba8475b8a4b8548541b46084bab4a88475b854b054854184bab4a8b8a4b854b46084bab854b054b46084bab854b054b46084bab895b054b960b460b054b460b054b4609853b062857195408475b265715440516540) = box22839_11_gram52_run32 :=
  run_from_eq row22839Orientation.signs 32 11 0x84ba8475b8a4b8548541b46084bab4a88475b854b054854184bab4a8b8a4b854b46084bab854b054b46084bab854b054b46084bab895b054b960b460b054b460b054b4609853b062857195408475b265715440516540 box22839_11_gram52_run0_eq (box22839_11_gram52_run32_eq)

def box22839_11_gram52 : Tree 12 := .close 43 0x84ba8475b8a4b8548541b46084bab4a88475b854b054854184bab4a8b8a4b854b46084bab854b054b46084bab854b054b46084bab895b054b960b460b054b460b054b4609853b062857195408475b265715440516540
private theorem box22839_11_gram52_checked : box22839_11_gram52.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram51_left = true :=
  Tree.checkToFrom_close_eq box22839_11_gram52_run (by decide +kernel)

private def box22839_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram51_right.bind (run row22839Orientation.signs 6 0xb154b051b460b9a6b1544051))).map Grid.toRows)
private def box22839_11_gram53_run0 : Option (Grid 12) := box22839_11_gram53_run0Rows.map Grid.ofRows
private theorem box22839_11_gram53_run0_eq : (box22839_11_gram51_right.bind (run row22839Orientation.signs 6 0xb154b051b460b9a6b1544051)) = box22839_11_gram53_run0 := by decide +kernel

private theorem box22839_11_gram53_run : box22839_11_gram51_right.bind (run row22839Orientation.signs 6 0xb154b051b460b9a6b1544051) = box22839_11_gram53_run0 :=
  box22839_11_gram53_run0_eq

private def box22839_11_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram53_run0 0 0 0 5 (181035074650265) false).map Grid.toRows)
private def box22839_11_gram53_left : Option (Grid 12) := box22839_11_gram53_leftRows.map Grid.ofRows
private theorem box22839_11_gram53_left_eq : splitChild? row22839Orientation.signs box22839_11_gram53_run0 0 0 0 5 (181035074650265) false = box22839_11_gram53_left := by decide +kernel

private def box22839_11_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram53_run0 0 0 0 5 (181035074650265) true).map Grid.toRows)
private def box22839_11_gram53_right : Option (Grid 12) := box22839_11_gram53_rightRows.map Grid.ofRows
private theorem box22839_11_gram53_right_eq : splitChild? row22839Orientation.signs box22839_11_gram53_run0 0 0 0 5 (181035074650265) true = box22839_11_gram53_right := by decide +kernel

private def box22839_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram53_left.bind (run row22839Orientation.signs 21 0x8574854184bab895b8a49853b960b460954084308475b0548573605273514351b05140518531b4605310))).map Grid.toRows)
private def box22839_11_gram54_run0 : Option (Grid 12) := box22839_11_gram54_run0Rows.map Grid.ofRows
private theorem box22839_11_gram54_run0_eq : (box22839_11_gram53_left.bind (run row22839Orientation.signs 21 0x8574854184bab895b8a49853b960b460954084308475b0548573605273514351b05140518531b4605310)) = box22839_11_gram54_run0 := by decide +kernel

private theorem box22839_11_gram54_run : box22839_11_gram53_left.bind (run row22839Orientation.signs 21 0x8574854184bab895b8a49853b960b460954084308475b0548573605273514351b05140518531b4605310) = box22839_11_gram54_run0 :=
  box22839_11_gram54_run0_eq

def box22839_11_gram54 : Tree 12 := .close 21 0x8574854184bab895b8a49853b960b460954084308475b0548573605273514351b05140518531b4605310
private theorem box22839_11_gram54_checked : box22839_11_gram54.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram53_left = true :=
  Tree.checkToFrom_close_eq box22839_11_gram54_run (by decide +kernel)

private def box22839_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram53_right.bind (run row22839Orientation.signs 26 0xb485b8a485748541b46084bab895b054b960b460b0549853b052b2958475b265b460954065409240425343514051853142505310))).map Grid.toRows)
private def box22839_11_gram55_run0 : Option (Grid 12) := box22839_11_gram55_run0Rows.map Grid.ofRows
private theorem box22839_11_gram55_run0_eq : (box22839_11_gram53_right.bind (run row22839Orientation.signs 26 0xb485b8a485748541b46084bab895b054b960b460b0549853b052b2958475b265b460954065409240425343514051853142505310)) = box22839_11_gram55_run0 := by decide +kernel

private theorem box22839_11_gram55_run : box22839_11_gram53_right.bind (run row22839Orientation.signs 26 0xb485b8a485748541b46084bab895b054b960b460b0549853b052b2958475b265b460954065409240425343514051853142505310) = box22839_11_gram55_run0 :=
  box22839_11_gram55_run0_eq

def box22839_11_gram55 : Tree 12 := .close 26 0xb485b8a485748541b46084bab895b054b960b460b0549853b052b2958475b265b460954065409240425343514051853142505310
private theorem box22839_11_gram55_checked : box22839_11_gram55.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram53_right = true :=
  Tree.checkToFrom_close_eq box22839_11_gram55_run (by decide +kernel)

def box22839_11_gram53 : Tree 12 := .split 6 0xb154b051b460b9a6b1544051 0 5 (181035074650265) box22839_11_gram54 box22839_11_gram55
private theorem box22839_11_gram53_checked : box22839_11_gram53.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram51_right = true :=
  Tree.checkToFrom_split_eq box22839_11_gram53_run box22839_11_gram53_left_eq box22839_11_gram53_right_eq box22839_11_gram54_checked box22839_11_gram55_checked

def box22839_11_gram51 : Tree 12 := .split 10 0x7532321064906052735140518531215065405310 4 5 (125784238625188) box22839_11_gram52 box22839_11_gram53
private theorem box22839_11_gram51_checked : box22839_11_gram51.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram50_left = true :=
  Tree.checkToFrom_split_eq box22839_11_gram51_run box22839_11_gram51_left_eq box22839_11_gram51_right_eq box22839_11_gram52_checked box22839_11_gram53_checked

private def box22839_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram50_right.bind (run row22839Orientation.signs 1 0x5310))).map Grid.toRows)
private def box22839_11_gram56_run0 : Option (Grid 12) := box22839_11_gram56_run0Rows.map Grid.ofRows
private theorem box22839_11_gram56_run0_eq : (box22839_11_gram50_right.bind (run row22839Orientation.signs 1 0x5310)) = box22839_11_gram56_run0 := by decide +kernel

private theorem box22839_11_gram56_run : box22839_11_gram50_right.bind (run row22839Orientation.signs 1 0x5310) = box22839_11_gram56_run0 :=
  box22839_11_gram56_run0_eq

private def box22839_11_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram56_run0 0 0 4 5 (125784238625188) false).map Grid.toRows)
private def box22839_11_gram56_left : Option (Grid 12) := box22839_11_gram56_leftRows.map Grid.ofRows
private theorem box22839_11_gram56_left_eq : splitChild? row22839Orientation.signs box22839_11_gram56_run0 0 0 4 5 (125784238625188) false = box22839_11_gram56_left := by decide +kernel

private def box22839_11_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram56_run0 0 0 4 5 (125784238625188) true).map Grid.toRows)
private def box22839_11_gram56_right : Option (Grid 12) := box22839_11_gram56_rightRows.map Grid.ofRows
private theorem box22839_11_gram56_right_eq : splitChild? row22839Orientation.signs box22839_11_gram56_run0 0 0 4 5 (125784238625188) true = box22839_11_gram56_right := by decide +kernel

private theorem box22839_11_gram57_run : box22839_11_gram56_left.bind (run row22839Orientation.signs 0 0x0) = box22839_11_gram56_left :=
  run_from_zero row22839Orientation.signs 0 box22839_11_gram56_left

private def box22839_11_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram56_left 0 0 0 5 (199159100897893) false).map Grid.toRows)
private def box22839_11_gram57_left : Option (Grid 12) := box22839_11_gram57_leftRows.map Grid.ofRows
private theorem box22839_11_gram57_left_eq : splitChild? row22839Orientation.signs box22839_11_gram56_left 0 0 0 5 (199159100897893) false = box22839_11_gram57_left := by decide +kernel

private def box22839_11_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram56_left 0 0 0 5 (199159100897893) true).map Grid.toRows)
private def box22839_11_gram57_right : Option (Grid 12) := box22839_11_gram57_rightRows.map Grid.ofRows
private theorem box22839_11_gram57_right_eq : splitChild? row22839Orientation.signs box22839_11_gram56_left 0 0 0 5 (199159100897893) true = box22839_11_gram57_right := by decide +kernel

private def box22839_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram57_left.bind (run row22839Orientation.signs 16 0xb354b9a6b04375326490b4603210b35460527351435140518531215065405310))).map Grid.toRows)
private def box22839_11_gram58_run0 : Option (Grid 12) := box22839_11_gram58_run0Rows.map Grid.ofRows
private theorem box22839_11_gram58_run0_eq : (box22839_11_gram57_left.bind (run row22839Orientation.signs 16 0xb354b9a6b04375326490b4603210b35460527351435140518531215065405310)) = box22839_11_gram58_run0 := by decide +kernel

private theorem box22839_11_gram58_run : box22839_11_gram57_left.bind (run row22839Orientation.signs 16 0xb354b9a6b04375326490b4603210b35460527351435140518531215065405310) = box22839_11_gram58_run0 :=
  box22839_11_gram58_run0_eq

private def box22839_11_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram58_run0 0 0 4 5 (120813262184524) false).map Grid.toRows)
private def box22839_11_gram58_left : Option (Grid 12) := box22839_11_gram58_leftRows.map Grid.ofRows
private theorem box22839_11_gram58_left_eq : splitChild? row22839Orientation.signs box22839_11_gram58_run0 0 0 4 5 (120813262184524) false = box22839_11_gram58_left := by decide +kernel

private def box22839_11_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram58_run0 0 0 4 5 (120813262184524) true).map Grid.toRows)
private def box22839_11_gram58_right : Option (Grid 12) := box22839_11_gram58_rightRows.map Grid.ofRows
private theorem box22839_11_gram58_right_eq : splitChild? row22839Orientation.signs box22839_11_gram58_run0 0 0 4 5 (120813262184524) true = box22839_11_gram58_right := by decide +kernel

private def box22839_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram58_left.bind (run row22839Orientation.signs 31 0x854384ba8475b8a48574b8548541b46084bab895b054b960b460b054b043b460b354b043b460b3549853b0438571b46095408475b354715443514051b460))).map Grid.toRows)
private def box22839_11_gram59_run0 : Option (Grid 12) := box22839_11_gram59_run0Rows.map Grid.ofRows
private theorem box22839_11_gram59_run0_eq : (box22839_11_gram58_left.bind (run row22839Orientation.signs 31 0x854384ba8475b8a48574b8548541b46084bab895b054b960b460b054b043b460b354b043b460b3549853b0438571b46095408475b354715443514051b460)) = box22839_11_gram59_run0 := by decide +kernel

private theorem box22839_11_gram59_run : box22839_11_gram58_left.bind (run row22839Orientation.signs 31 0x854384ba8475b8a48574b8548541b46084bab895b054b960b460b054b043b460b354b043b460b3549853b0438571b46095408475b354715443514051b460) = box22839_11_gram59_run0 :=
  box22839_11_gram59_run0_eq

def box22839_11_gram59 : Tree 12 := .close 31 0x854384ba8475b8a48574b8548541b46084bab895b054b960b460b054b043b460b354b043b460b3549853b0438571b46095408475b354715443514051b460
private theorem box22839_11_gram59_checked : box22839_11_gram59.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram58_left = true :=
  Tree.checkToFrom_close_eq box22839_11_gram59_run (by decide +kernel)

private def box22839_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram58_right.bind (run row22839Orientation.signs 31 0x84bab8958475b8a485748541b960b46084bab895b054b960b460b095b0549853b043857195416490b46095408475b35471549143b043904343514051b460))).map Grid.toRows)
private def box22839_11_gram60_run0 : Option (Grid 12) := box22839_11_gram60_run0Rows.map Grid.ofRows
private theorem box22839_11_gram60_run0_eq : (box22839_11_gram58_right.bind (run row22839Orientation.signs 31 0x84bab8958475b8a485748541b960b46084bab895b054b960b460b095b0549853b043857195416490b46095408475b35471549143b043904343514051b460)) = box22839_11_gram60_run0 := by decide +kernel

private theorem box22839_11_gram60_run : box22839_11_gram58_right.bind (run row22839Orientation.signs 31 0x84bab8958475b8a485748541b960b46084bab895b054b960b460b095b0549853b043857195416490b46095408475b35471549143b043904343514051b460) = box22839_11_gram60_run0 :=
  box22839_11_gram60_run0_eq

def box22839_11_gram60 : Tree 12 := .close 31 0x84bab8958475b8a485748541b960b46084bab895b054b960b460b095b0549853b043857195416490b46095408475b35471549143b043904343514051b460
private theorem box22839_11_gram60_checked : box22839_11_gram60.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram58_right = true :=
  Tree.checkToFrom_close_eq box22839_11_gram60_run (by decide +kernel)

def box22839_11_gram58 : Tree 12 := .split 16 0xb354b9a6b04375326490b4603210b35460527351435140518531215065405310 4 5 (120813262184524) box22839_11_gram59 box22839_11_gram60
private theorem box22839_11_gram58_checked : box22839_11_gram58.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram57_left = true :=
  Tree.checkToFrom_split_eq box22839_11_gram58_run box22839_11_gram58_left_eq box22839_11_gram58_right_eq box22839_11_gram59_checked box22839_11_gram60_checked

private def box22839_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram57_right.bind (run row22839Orientation.signs 7 0x215375323210b9a6405121505310))).map Grid.toRows)
private def box22839_11_gram61_run0 : Option (Grid 12) := box22839_11_gram61_run0Rows.map Grid.ofRows
private theorem box22839_11_gram61_run0_eq : (box22839_11_gram57_right.bind (run row22839Orientation.signs 7 0x215375323210b9a6405121505310)) = box22839_11_gram61_run0 := by decide +kernel

private theorem box22839_11_gram61_run : box22839_11_gram57_right.bind (run row22839Orientation.signs 7 0x215375323210b9a6405121505310) = box22839_11_gram61_run0 :=
  box22839_11_gram61_run0_eq

private def box22839_11_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram61_run0 0 0 4 5 (120813262184524) false).map Grid.toRows)
private def box22839_11_gram61_left : Option (Grid 12) := box22839_11_gram61_leftRows.map Grid.ofRows
private theorem box22839_11_gram61_left_eq : splitChild? row22839Orientation.signs box22839_11_gram61_run0 0 0 4 5 (120813262184524) false = box22839_11_gram61_left := by decide +kernel

private def box22839_11_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram61_run0 0 0 4 5 (120813262184524) true).map Grid.toRows)
private def box22839_11_gram61_right : Option (Grid 12) := box22839_11_gram61_rightRows.map Grid.ofRows
private theorem box22839_11_gram61_right_eq : splitChild? row22839Orientation.signs box22839_11_gram61_run0 0 0 4 5 (120813262184524) true = box22839_11_gram61_right := by decide +kernel

private def box22839_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram61_left.bind (run row22839Orientation.signs 30 0x5483854384bab89585748541b960b46084bab895b054b960b460b095b0549853b0438571954164909540b495b3547154954391439043435140519540))).map Grid.toRows)
private def box22839_11_gram62_run0 : Option (Grid 12) := box22839_11_gram62_run0Rows.map Grid.ofRows
private theorem box22839_11_gram62_run0_eq : (box22839_11_gram61_left.bind (run row22839Orientation.signs 30 0x5483854384bab89585748541b960b46084bab895b054b960b460b095b0549853b0438571954164909540b495b3547154954391439043435140519540)) = box22839_11_gram62_run0 := by decide +kernel

private theorem box22839_11_gram62_run : box22839_11_gram61_left.bind (run row22839Orientation.signs 30 0x5483854384bab89585748541b960b46084bab895b054b960b460b095b0549853b0438571954164909540b495b3547154954391439043435140519540) = box22839_11_gram62_run0 :=
  box22839_11_gram62_run0_eq

def box22839_11_gram62 : Tree 12 := .close 30 0x5483854384bab89585748541b960b46084bab895b054b960b460b095b0549853b0438571954164909540b495b3547154954391439043435140519540
private theorem box22839_11_gram62_checked : box22839_11_gram62.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram61_left = true :=
  Tree.checkToFrom_close_eq box22839_11_gram62_run (by decide +kernel)

private def box22839_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram61_right.bind (run row22839Orientation.signs 32 0x82538543824384bab895847585748541b960b46084bab895b054b960b460b095b0549853b0438571827195416490b495b35471544253954391439043435140519540))).map Grid.toRows)
private def box22839_11_gram63_run0 : Option (Grid 12) := box22839_11_gram63_run0Rows.map Grid.ofRows
private theorem box22839_11_gram63_run0_eq : (box22839_11_gram61_right.bind (run row22839Orientation.signs 32 0x82538543824384bab895847585748541b960b46084bab895b054b960b460b095b0549853b0438571827195416490b495b35471544253954391439043435140519540)) = box22839_11_gram63_run0 := by decide +kernel

private def box22839_11_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram63_run0.bind (run row22839Orientation.signs 1 0x8253))).map Grid.toRows)
private def box22839_11_gram63_run32 : Option (Grid 12) := box22839_11_gram63_run32Rows.map Grid.ofRows
private theorem box22839_11_gram63_run32_eq : (box22839_11_gram63_run0.bind (run row22839Orientation.signs 1 0x8253)) = box22839_11_gram63_run32 := by decide +kernel

private theorem box22839_11_gram63_run : box22839_11_gram61_right.bind (run row22839Orientation.signs 33 0x82538543824384bab895847585748541b960b46084bab895b054b960b460b095b0549853b0438571827195416490b495b35471544253954391439043435140519540) = box22839_11_gram63_run32 :=
  run_from_eq row22839Orientation.signs 32 1 0x82538543824384bab895847585748541b960b46084bab895b054b960b460b095b0549853b0438571827195416490b495b35471544253954391439043435140519540 box22839_11_gram63_run0_eq (box22839_11_gram63_run32_eq)

def box22839_11_gram63 : Tree 12 := .close 33 0x82538543824384bab895847585748541b960b46084bab895b054b960b460b095b0549853b0438571827195416490b495b35471544253954391439043435140519540
private theorem box22839_11_gram63_checked : box22839_11_gram63.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram61_right = true :=
  Tree.checkToFrom_close_eq box22839_11_gram63_run (by decide +kernel)

def box22839_11_gram61 : Tree 12 := .split 7 0x215375323210b9a6405121505310 4 5 (120813262184524) box22839_11_gram62 box22839_11_gram63
private theorem box22839_11_gram61_checked : box22839_11_gram61.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram57_right = true :=
  Tree.checkToFrom_split_eq box22839_11_gram61_run box22839_11_gram61_left_eq box22839_11_gram61_right_eq box22839_11_gram62_checked box22839_11_gram63_checked

def box22839_11_gram57 : Tree 12 := .split 0 0x0 0 5 (199159100897893) box22839_11_gram58 box22839_11_gram61
private theorem box22839_11_gram57_checked : box22839_11_gram57.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram56_left = true :=
  Tree.checkToFrom_split_eq box22839_11_gram57_run box22839_11_gram57_left_eq box22839_11_gram57_right_eq box22839_11_gram58_checked box22839_11_gram61_checked

private def box22839_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram56_right.bind (run row22839Orientation.signs 3 0x954191434351))).map Grid.toRows)
private def box22839_11_gram64_run0 : Option (Grid 12) := box22839_11_gram64_run0Rows.map Grid.ofRows
private theorem box22839_11_gram64_run0_eq : (box22839_11_gram56_right.bind (run row22839Orientation.signs 3 0x954191434351)) = box22839_11_gram64_run0 := by decide +kernel

private theorem box22839_11_gram64_run : box22839_11_gram56_right.bind (run row22839Orientation.signs 3 0x954191434351) = box22839_11_gram64_run0 :=
  box22839_11_gram64_run0_eq

private def box22839_11_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram64_run0 0 0 0 5 (199159100897893) false).map Grid.toRows)
private def box22839_11_gram64_left : Option (Grid 12) := box22839_11_gram64_leftRows.map Grid.ofRows
private theorem box22839_11_gram64_left_eq : splitChild? row22839Orientation.signs box22839_11_gram64_run0 0 0 0 5 (199159100897893) false = box22839_11_gram64_left := by decide +kernel

private def box22839_11_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram64_run0 0 0 0 5 (199159100897893) true).map Grid.toRows)
private def box22839_11_gram64_right : Option (Grid 12) := box22839_11_gram64_rightRows.map Grid.ofRows
private theorem box22839_11_gram64_right_eq : splitChild? row22839Orientation.signs box22839_11_gram64_run0 0 0 0 5 (199159100897893) true = box22839_11_gram64_right := by decide +kernel

private def box22839_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram64_left.bind (run row22839Orientation.signs 16 0xb354b460b052b9a6b29592406490425042539543605243514051853165405310))).map Grid.toRows)
private def box22839_11_gram65_run0 : Option (Grid 12) := box22839_11_gram65_run0Rows.map Grid.ofRows
private theorem box22839_11_gram65_run0_eq : (box22839_11_gram64_left.bind (run row22839Orientation.signs 16 0xb354b460b052b9a6b29592406490425042539543605243514051853165405310)) = box22839_11_gram65_run0 := by decide +kernel

private theorem box22839_11_gram65_run : box22839_11_gram64_left.bind (run row22839Orientation.signs 16 0xb354b460b052b9a6b29592406490425042539543605243514051853165405310) = box22839_11_gram65_run0 :=
  box22839_11_gram65_run0_eq

private def box22839_11_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram65_run0 0 0 4 5 (130755215065851) false).map Grid.toRows)
private def box22839_11_gram65_left : Option (Grid 12) := box22839_11_gram65_leftRows.map Grid.ofRows
private theorem box22839_11_gram65_left_eq : splitChild? row22839Orientation.signs box22839_11_gram65_run0 0 0 4 5 (130755215065851) false = box22839_11_gram65_left := by decide +kernel

private def box22839_11_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram65_run0 0 0 4 5 (130755215065851) true).map Grid.toRows)
private def box22839_11_gram65_right : Option (Grid 12) := box22839_11_gram65_rightRows.map Grid.ofRows
private theorem box22839_11_gram65_right_eq : splitChild? row22839Orientation.signs box22839_11_gram65_run0 0 0 4 5 (130755215065851) true = box22839_11_gram65_right := by decide +kernel

private def box22839_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram65_left.bind (run row22839Orientation.signs 24 0x84bab8958475b8a485748541b960b46084bab895b054985395416490b960b46095408475b0549143b043904343514051))).map Grid.toRows)
private def box22839_11_gram66_run0 : Option (Grid 12) := box22839_11_gram66_run0Rows.map Grid.ofRows
private theorem box22839_11_gram66_run0_eq : (box22839_11_gram65_left.bind (run row22839Orientation.signs 24 0x84bab8958475b8a485748541b960b46084bab895b054985395416490b960b46095408475b0549143b043904343514051)) = box22839_11_gram66_run0 := by decide +kernel

private theorem box22839_11_gram66_run : box22839_11_gram65_left.bind (run row22839Orientation.signs 24 0x84bab8958475b8a485748541b960b46084bab895b054985395416490b960b46095408475b0549143b043904343514051) = box22839_11_gram66_run0 :=
  box22839_11_gram66_run0_eq

def box22839_11_gram66 : Tree 12 := .close 24 0x84bab8958475b8a485748541b960b46084bab895b054985395416490b960b46095408475b0549143b043904343514051
private theorem box22839_11_gram66_checked : box22839_11_gram66.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram65_left = true :=
  Tree.checkToFrom_close_eq box22839_11_gram66_run (by decide +kernel)

private def box22839_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram65_right.bind (run row22839Orientation.signs 22 0x84bab8958475b8a485748541b960b46084bab895b05498539541b960b46095408475b054b043904343514051))).map Grid.toRows)
private def box22839_11_gram67_run0 : Option (Grid 12) := box22839_11_gram67_run0Rows.map Grid.ofRows
private theorem box22839_11_gram67_run0_eq : (box22839_11_gram65_right.bind (run row22839Orientation.signs 22 0x84bab8958475b8a485748541b960b46084bab895b05498539541b960b46095408475b054b043904343514051)) = box22839_11_gram67_run0 := by decide +kernel

private theorem box22839_11_gram67_run : box22839_11_gram65_right.bind (run row22839Orientation.signs 22 0x84bab8958475b8a485748541b960b46084bab895b05498539541b960b46095408475b054b043904343514051) = box22839_11_gram67_run0 :=
  box22839_11_gram67_run0_eq

def box22839_11_gram67 : Tree 12 := .close 22 0x84bab8958475b8a485748541b960b46084bab895b05498539541b960b46095408475b054b043904343514051
private theorem box22839_11_gram67_checked : box22839_11_gram67.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram65_right = true :=
  Tree.checkToFrom_close_eq box22839_11_gram67_run (by decide +kernel)

def box22839_11_gram65 : Tree 12 := .split 16 0xb354b460b052b9a6b29592406490425042539543605243514051853165405310 4 5 (130755215065851) box22839_11_gram66 box22839_11_gram67
private theorem box22839_11_gram65_checked : box22839_11_gram65.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram64_left = true :=
  Tree.checkToFrom_split_eq box22839_11_gram65_run box22839_11_gram65_left_eq box22839_11_gram65_right_eq box22839_11_gram66_checked box22839_11_gram67_checked

private def box22839_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram64_right.bind (run row22839Orientation.signs 32 0x82538543824382718541321084bab89585748541b960b46084bab895b05498538571b960b460b095b960b09584757194b05442532153b0433210b9a69785b3546490b495975321539543904343514051325021505310))).map Grid.toRows)
private def box22839_11_gram68_run0 : Option (Grid 12) := box22839_11_gram68_run0Rows.map Grid.ofRows
private theorem box22839_11_gram68_run0_eq : (box22839_11_gram64_right.bind (run row22839Orientation.signs 32 0x82538543824382718541321084bab89585748541b960b46084bab895b05498538571b960b460b095b960b09584757194b05442532153b0433210b9a69785b3546490b495975321539543904343514051325021505310)) = box22839_11_gram68_run0 := by decide +kernel

private def box22839_11_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram68_run0.bind (run row22839Orientation.signs 11 0x82538543824382718541321084bab89585748541b960))).map Grid.toRows)
private def box22839_11_gram68_run32 : Option (Grid 12) := box22839_11_gram68_run32Rows.map Grid.ofRows
private theorem box22839_11_gram68_run32_eq : (box22839_11_gram68_run0.bind (run row22839Orientation.signs 11 0x82538543824382718541321084bab89585748541b960)) = box22839_11_gram68_run32 := by decide +kernel

private theorem box22839_11_gram68_run : box22839_11_gram64_right.bind (run row22839Orientation.signs 43 0x82538543824382718541321084bab89585748541b960b46084bab895b05498538571b960b460b095b960b09584757194b05442532153b0433210b9a69785b3546490b495975321539543904343514051325021505310) = box22839_11_gram68_run32 :=
  run_from_eq row22839Orientation.signs 32 11 0x82538543824382718541321084bab89585748541b960b46084bab895b05498538571b960b460b095b960b09584757194b05442532153b0433210b9a69785b3546490b495975321539543904343514051325021505310 box22839_11_gram68_run0_eq (box22839_11_gram68_run32_eq)

def box22839_11_gram68 : Tree 12 := .close 43 0x82538543824382718541321084bab89585748541b960b46084bab895b05498538571b960b460b095b960b09584757194b05442532153b0433210b9a69785b3546490b495975321539543904343514051325021505310
private theorem box22839_11_gram68_checked : box22839_11_gram68.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram64_right = true :=
  Tree.checkToFrom_close_eq box22839_11_gram68_run (by decide +kernel)

def box22839_11_gram64 : Tree 12 := .split 3 0x954191434351 0 5 (199159100897893) box22839_11_gram65 box22839_11_gram68
private theorem box22839_11_gram64_checked : box22839_11_gram64.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram56_right = true :=
  Tree.checkToFrom_split_eq box22839_11_gram64_run box22839_11_gram64_left_eq box22839_11_gram64_right_eq box22839_11_gram65_checked box22839_11_gram68_checked

def box22839_11_gram56 : Tree 12 := .split 1 0x5310 4 5 (125784238625188) box22839_11_gram57 box22839_11_gram64
private theorem box22839_11_gram56_checked : box22839_11_gram56.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram50_right = true :=
  Tree.checkToFrom_split_eq box22839_11_gram56_run box22839_11_gram56_left_eq box22839_11_gram56_right_eq box22839_11_gram57_checked box22839_11_gram64_checked

def box22839_11_gram50 : Tree 12 := .split 0 0x0 0 5 (190097087774079) box22839_11_gram51 box22839_11_gram56
private theorem box22839_11_gram50_checked : box22839_11_gram50.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram49_left = true :=
  Tree.checkToFrom_split_eq box22839_11_gram50_run box22839_11_gram50_left_eq box22839_11_gram50_right_eq box22839_11_gram51_checked box22839_11_gram56_checked

private def box22839_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram49_right.bind (run row22839Orientation.signs 2 0xa1544051))).map Grid.toRows)
private def box22839_11_gram69_run0 : Option (Grid 12) := box22839_11_gram69_run0Rows.map Grid.ofRows
private theorem box22839_11_gram69_run0_eq : (box22839_11_gram49_right.bind (run row22839Orientation.signs 2 0xa1544051)) = box22839_11_gram69_run0 := by decide +kernel

private theorem box22839_11_gram69_run : box22839_11_gram49_right.bind (run row22839Orientation.signs 2 0xa1544051) = box22839_11_gram69_run0 :=
  box22839_11_gram69_run0_eq

private def box22839_11_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram69_run0 0 0 0 5 (190097087774079) false).map Grid.toRows)
private def box22839_11_gram69_left : Option (Grid 12) := box22839_11_gram69_leftRows.map Grid.ofRows
private theorem box22839_11_gram69_left_eq : splitChild? row22839Orientation.signs box22839_11_gram69_run0 0 0 0 5 (190097087774079) false = box22839_11_gram69_left := by decide +kernel

private def box22839_11_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram69_run0 0 0 0 5 (190097087774079) true).map Grid.toRows)
private def box22839_11_gram69_right : Option (Grid 12) := box22839_11_gram69_rightRows.map Grid.ofRows
private theorem box22839_11_gram69_right_eq : splitChild? row22839Orientation.signs box22839_11_gram69_run0 0 0 0 5 (190097087774079) true = box22839_11_gram69_right := by decide +kernel

private def box22839_11_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram69_left.bind (run row22839Orientation.signs 21 0xa587753292403210a798975498539541a041649042539143605273514351805140518531215065405310))).map Grid.toRows)
private def box22839_11_gram70_run0 : Option (Grid 12) := box22839_11_gram70_run0Rows.map Grid.ofRows
private theorem box22839_11_gram70_run0_eq : (box22839_11_gram69_left.bind (run row22839Orientation.signs 21 0xa587753292403210a798975498539541a041649042539143605273514351805140518531215065405310)) = box22839_11_gram70_run0 := by decide +kernel

private theorem box22839_11_gram70_run : box22839_11_gram69_left.bind (run row22839Orientation.signs 21 0xa587753292403210a798975498539541a041649042539143605273514351805140518531215065405310) = box22839_11_gram70_run0 :=
  box22839_11_gram70_run0_eq

private def box22839_11_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram70_run0 0 0 4 5 (145668144387842) false).map Grid.toRows)
private def box22839_11_gram70_left : Option (Grid 12) := box22839_11_gram70_leftRows.map Grid.ofRows
private theorem box22839_11_gram70_left_eq : splitChild? row22839Orientation.signs box22839_11_gram70_run0 0 0 4 5 (145668144387842) false = box22839_11_gram70_left := by decide +kernel

private def box22839_11_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram70_run0 0 0 4 5 (145668144387842) true).map Grid.toRows)
private def box22839_11_gram70_right : Option (Grid 12) := box22839_11_gram70_rightRows.map Grid.ofRows
private theorem box22839_11_gram70_right_eq : splitChild? row22839Orientation.signs box22839_11_gram70_run0 0 0 4 5 (145668144387842) true = box22839_11_gram70_right := by decide +kernel

private def box22839_11_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram70_left.bind (run row22839Orientation.signs 5 0xb051b154b460b9a64051))).map Grid.toRows)
private def box22839_11_gram71_run0 : Option (Grid 12) := box22839_11_gram71_run0Rows.map Grid.ofRows
private theorem box22839_11_gram71_run0_eq : (box22839_11_gram70_left.bind (run row22839Orientation.signs 5 0xb051b154b460b9a64051)) = box22839_11_gram71_run0 := by decide +kernel

private theorem box22839_11_gram71_run : box22839_11_gram70_left.bind (run row22839Orientation.signs 5 0xb051b154b460b9a64051) = box22839_11_gram71_run0 :=
  box22839_11_gram71_run0_eq

private def box22839_11_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram71_run0 0 0 0 5 (181035074650265) false).map Grid.toRows)
private def box22839_11_gram71_left : Option (Grid 12) := box22839_11_gram71_leftRows.map Grid.ofRows
private theorem box22839_11_gram71_left_eq : splitChild? row22839Orientation.signs box22839_11_gram71_run0 0 0 0 5 (181035074650265) false = box22839_11_gram71_left := by decide +kernel

private def box22839_11_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram71_run0 0 0 0 5 (181035074650265) true).map Grid.toRows)
private def box22839_11_gram71_right : Option (Grid 12) := box22839_11_gram71_rightRows.map Grid.ofRows
private theorem box22839_11_gram71_right_eq : splitChild? row22839Orientation.signs box22839_11_gram71_run0 0 0 0 5 (181035074650265) true = box22839_11_gram71_right := by decide +kernel

private def box22839_11_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram71_left.bind (run row22839Orientation.signs 25 0x8754854184bab895b8a498538532b960b4609540843032108475b054605275328271b051405185318231b460325021505310))).map Grid.toRows)
private def box22839_11_gram72_run0 : Option (Grid 12) := box22839_11_gram72_run0Rows.map Grid.ofRows
private theorem box22839_11_gram72_run0_eq : (box22839_11_gram71_left.bind (run row22839Orientation.signs 25 0x8754854184bab895b8a498538532b960b4609540843032108475b054605275328271b051405185318231b460325021505310)) = box22839_11_gram72_run0 := by decide +kernel

private theorem box22839_11_gram72_run : box22839_11_gram71_left.bind (run row22839Orientation.signs 25 0x8754854184bab895b8a498538532b960b4609540843032108475b054605275328271b051405185318231b460325021505310) = box22839_11_gram72_run0 :=
  box22839_11_gram72_run0_eq

def box22839_11_gram72 : Tree 12 := .close 25 0x8754854184bab895b8a498538532b960b4609540843032108475b054605275328271b051405185318231b460325021505310
private theorem box22839_11_gram72_checked : box22839_11_gram72.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram71_left = true :=
  Tree.checkToFrom_close_eq box22839_11_gram72_run (by decide +kernel)

private def box22839_11_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram71_right.bind (run row22839Orientation.signs 27 0xb485b8a485748541b46084bab895b05498538571b960b4607194b0549753b0529541b460b29584754051853192313250215095405310))).map Grid.toRows)
private def box22839_11_gram73_run0 : Option (Grid 12) := box22839_11_gram73_run0Rows.map Grid.ofRows
private theorem box22839_11_gram73_run0_eq : (box22839_11_gram71_right.bind (run row22839Orientation.signs 27 0xb485b8a485748541b46084bab895b05498538571b960b4607194b0549753b0529541b460b29584754051853192313250215095405310)) = box22839_11_gram73_run0 := by decide +kernel

private theorem box22839_11_gram73_run : box22839_11_gram71_right.bind (run row22839Orientation.signs 27 0xb485b8a485748541b46084bab895b05498538571b960b4607194b0549753b0529541b460b29584754051853192313250215095405310) = box22839_11_gram73_run0 :=
  box22839_11_gram73_run0_eq

def box22839_11_gram73 : Tree 12 := .close 27 0xb485b8a485748541b46084bab895b05498538571b960b4607194b0549753b0529541b460b29584754051853192313250215095405310
private theorem box22839_11_gram73_checked : box22839_11_gram73.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram71_right = true :=
  Tree.checkToFrom_close_eq box22839_11_gram73_run (by decide +kernel)

def box22839_11_gram71 : Tree 12 := .split 5 0xb051b154b460b9a64051 0 5 (181035074650265) box22839_11_gram72 box22839_11_gram73
private theorem box22839_11_gram71_checked : box22839_11_gram71.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram70_left = true :=
  Tree.checkToFrom_split_eq box22839_11_gram71_run box22839_11_gram71_left_eq box22839_11_gram71_right_eq box22839_11_gram72_checked box22839_11_gram73_checked

private def box22839_11_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram70_right.bind (run row22839Orientation.signs 32 0xa098a9b6a0b690b698b5b98585b4b8a4b0a4b854b054a6b0b4a0b960b460a64084baa098b895b0a4a974b054b960b460a098b095978598758475a974b054b05275328571b460a798b9a6b2959785987571949754a0838053b05285719541a640954092403240a398b295978571949754a354a0549753425391434351405195419540))).map Grid.toRows)
private def box22839_11_gram74_run0 : Option (Grid 12) := box22839_11_gram74_run0Rows.map Grid.ofRows
private theorem box22839_11_gram74_run0_eq : (box22839_11_gram70_right.bind (run row22839Orientation.signs 32 0xa098a9b6a0b690b698b5b98585b4b8a4b0a4b854b054a6b0b4a0b960b460a64084baa098b895b0a4a974b054b960b460a098b095978598758475a974b054b05275328571b460a798b9a6b2959785987571949754a0838053b05285719541a640954092403240a398b295978571949754a354a0549753425391434351405195419540)) = box22839_11_gram74_run0 := by decide +kernel

private def box22839_11_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram74_run0.bind (run row22839Orientation.signs 32 0xa098a9b6a0b690b698b5b98585b4b8a4b0a4b854b054a6b0b4a0b960b460a64084baa098b895b0a4a974b054b960b460a098b095978598758475a974b054b0527532))).map Grid.toRows)
private def box22839_11_gram74_run32 : Option (Grid 12) := box22839_11_gram74_run32Rows.map Grid.ofRows
private theorem box22839_11_gram74_run32_eq : (box22839_11_gram74_run0.bind (run row22839Orientation.signs 32 0xa098a9b6a0b690b698b5b98585b4b8a4b0a4b854b054a6b0b4a0b960b460a64084baa098b895b0a4a974b054b960b460a098b095978598758475a974b054b0527532)) = box22839_11_gram74_run32 := by decide +kernel

private def box22839_11_gram74_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram74_run32.bind (run row22839Orientation.signs 1 0xa098))).map Grid.toRows)
private def box22839_11_gram74_run64 : Option (Grid 12) := box22839_11_gram74_run64Rows.map Grid.ofRows
private theorem box22839_11_gram74_run64_eq : (box22839_11_gram74_run32.bind (run row22839Orientation.signs 1 0xa098)) = box22839_11_gram74_run64 := by decide +kernel

private theorem box22839_11_gram74_run : box22839_11_gram70_right.bind (run row22839Orientation.signs 65 0xa098a9b6a0b690b698b5b98585b4b8a4b0a4b854b054a6b0b4a0b960b460a64084baa098b895b0a4a974b054b960b460a098b095978598758475a974b054b05275328571b460a798b9a6b2959785987571949754a0838053b05285719541a640954092403240a398b295978571949754a354a0549753425391434351405195419540) = box22839_11_gram74_run64 :=
  run_from_eq row22839Orientation.signs 32 33 0xa098a9b6a0b690b698b5b98585b4b8a4b0a4b854b054a6b0b4a0b960b460a64084baa098b895b0a4a974b054b960b460a098b095978598758475a974b054b05275328571b460a798b9a6b2959785987571949754a0838053b05285719541a640954092403240a398b295978571949754a354a0549753425391434351405195419540 box22839_11_gram74_run0_eq (run_from_eq row22839Orientation.signs 32 1 0xa098a9b6a0b690b698b5b98585b4b8a4b0a4b854b054a6b0b4a0b960b460a64084baa098b895b0a4a974b054b960b460a098b095978598758475a974b054b0527532 box22839_11_gram74_run32_eq (box22839_11_gram74_run64_eq))

def box22839_11_gram74 : Tree 12 := .close 65 0xa098a9b6a0b690b698b5b98585b4b8a4b0a4b854b054a6b0b4a0b960b460a64084baa098b895b0a4a974b054b960b460a098b095978598758475a974b054b05275328571b460a798b9a6b2959785987571949754a0838053b05285719541a640954092403240a398b295978571949754a354a0549753425391434351405195419540
private theorem box22839_11_gram74_checked : box22839_11_gram74.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram70_right = true :=
  Tree.checkToFrom_close_eq box22839_11_gram74_run (by decide +kernel)

def box22839_11_gram70 : Tree 12 := .split 21 0xa587753292403210a798975498539541a041649042539143605273514351805140518531215065405310 4 5 (145668144387842) box22839_11_gram71 box22839_11_gram74
private theorem box22839_11_gram70_checked : box22839_11_gram70.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram69_left = true :=
  Tree.checkToFrom_split_eq box22839_11_gram70_run box22839_11_gram70_left_eq box22839_11_gram70_right_eq box22839_11_gram71_checked box22839_11_gram74_checked

private def box22839_11_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram69_right.bind (run row22839Orientation.signs 3 0x914343515310))).map Grid.toRows)
private def box22839_11_gram75_run0 : Option (Grid 12) := box22839_11_gram75_run0Rows.map Grid.ofRows
private theorem box22839_11_gram75_run0_eq : (box22839_11_gram69_right.bind (run row22839Orientation.signs 3 0x914343515310)) = box22839_11_gram75_run0 := by decide +kernel

private theorem box22839_11_gram75_run : box22839_11_gram69_right.bind (run row22839Orientation.signs 3 0x914343515310) = box22839_11_gram75_run0 :=
  box22839_11_gram75_run0_eq

private def box22839_11_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram75_run0 0 0 4 5 (145668144387842) false).map Grid.toRows)
private def box22839_11_gram75_left : Option (Grid 12) := box22839_11_gram75_leftRows.map Grid.ofRows
private theorem box22839_11_gram75_left_eq : splitChild? row22839Orientation.signs box22839_11_gram75_run0 0 0 4 5 (145668144387842) false = box22839_11_gram75_left := by decide +kernel

private def box22839_11_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram75_run0 0 0 4 5 (145668144387842) true).map Grid.toRows)
private def box22839_11_gram75_right : Option (Grid 12) := box22839_11_gram75_rightRows.map Grid.ofRows
private theorem box22839_11_gram75_right_eq : splitChild? row22839Orientation.signs box22839_11_gram75_run0 0 0 4 5 (145668144387842) true = box22839_11_gram75_right := by decide +kernel

private def box22839_11_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram75_left.bind (run row22839Orientation.signs 6 0xb9a6a640a041975440519541))).map Grid.toRows)
private def box22839_11_gram76_run0 : Option (Grid 12) := box22839_11_gram76_run0Rows.map Grid.ofRows
private theorem box22839_11_gram76_run0_eq : (box22839_11_gram75_left.bind (run row22839Orientation.signs 6 0xb9a6a640a041975440519541)) = box22839_11_gram76_run0 := by decide +kernel

private theorem box22839_11_gram76_run : box22839_11_gram75_left.bind (run row22839Orientation.signs 6 0xb9a6a640a041975440519541) = box22839_11_gram76_run0 :=
  box22839_11_gram76_run0_eq

private def box22839_11_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram76_run0 0 0 0 5 (199159100897893) false).map Grid.toRows)
private def box22839_11_gram76_left : Option (Grid 12) := box22839_11_gram76_leftRows.map Grid.ofRows
private theorem box22839_11_gram76_left_eq : splitChild? row22839Orientation.signs box22839_11_gram76_run0 0 0 0 5 (199159100897893) false = box22839_11_gram76_left := by decide +kernel

private def box22839_11_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram76_run0 0 0 0 5 (199159100897893) true).map Grid.toRows)
private def box22839_11_gram76_right : Option (Grid 12) := box22839_11_gram76_rightRows.map Grid.ofRows
private theorem box22839_11_gram76_right_eq : splitChild? row22839Orientation.signs box22839_11_gram76_run0 0 0 0 5 (199159100897893) true = box22839_11_gram76_right := by decide +kernel

private def box22839_11_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram76_left.bind (run row22839Orientation.signs 32 0x8253854382438451854184bab8958574b960b46084bab895b054985385718271b960b460b0957194b0544253b052954164903210b495b2959785954391439043605243514051853192313250215065405310))).map Grid.toRows)
private def box22839_11_gram77_run0 : Option (Grid 12) := box22839_11_gram77_run0Rows.map Grid.ofRows
private theorem box22839_11_gram77_run0_eq : (box22839_11_gram76_left.bind (run row22839Orientation.signs 32 0x8253854382438451854184bab8958574b960b46084bab895b054985385718271b960b460b0957194b0544253b052954164903210b495b2959785954391439043605243514051853192313250215065405310)) = box22839_11_gram77_run0 := by decide +kernel

private def box22839_11_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram77_run0.bind (run row22839Orientation.signs 9 0x8253854382438451854184bab8958574b960))).map Grid.toRows)
private def box22839_11_gram77_run32 : Option (Grid 12) := box22839_11_gram77_run32Rows.map Grid.ofRows
private theorem box22839_11_gram77_run32_eq : (box22839_11_gram77_run0.bind (run row22839Orientation.signs 9 0x8253854382438451854184bab8958574b960)) = box22839_11_gram77_run32 := by decide +kernel

private theorem box22839_11_gram77_run : box22839_11_gram76_left.bind (run row22839Orientation.signs 41 0x8253854382438451854184bab8958574b960b46084bab895b054985385718271b960b460b0957194b0544253b052954164903210b495b2959785954391439043605243514051853192313250215065405310) = box22839_11_gram77_run32 :=
  run_from_eq row22839Orientation.signs 32 9 0x8253854382438451854184bab8958574b960b46084bab895b054985385718271b960b460b0957194b0544253b052954164903210b495b2959785954391439043605243514051853192313250215065405310 box22839_11_gram77_run0_eq (box22839_11_gram77_run32_eq)

def box22839_11_gram77 : Tree 12 := .close 41 0x8253854382438451854184bab8958574b960b46084bab895b054985385718271b960b460b0957194b0544253b052954164903210b495b2959785954391439043605243514051853192313250215065405310
private theorem box22839_11_gram77_checked : box22839_11_gram77.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram76_left = true :=
  Tree.checkToFrom_close_eq box22839_11_gram77_run (by decide +kernel)

private def box22839_11_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram76_right.bind (run row22839Orientation.signs 27 0x82538543824382718541843084bab895b960b4603240b095b0549853b05260426490b495b29592534253954390434351405132505310))).map Grid.toRows)
private def box22839_11_gram78_run0 : Option (Grid 12) := box22839_11_gram78_run0Rows.map Grid.ofRows
private theorem box22839_11_gram78_run0_eq : (box22839_11_gram76_right.bind (run row22839Orientation.signs 27 0x82538543824382718541843084bab895b960b4603240b095b0549853b05260426490b495b29592534253954390434351405132505310)) = box22839_11_gram78_run0 := by decide +kernel

private theorem box22839_11_gram78_run : box22839_11_gram76_right.bind (run row22839Orientation.signs 27 0x82538543824382718541843084bab895b960b4603240b095b0549853b05260426490b495b29592534253954390434351405132505310) = box22839_11_gram78_run0 :=
  box22839_11_gram78_run0_eq

def box22839_11_gram78 : Tree 12 := .close 27 0x82538543824382718541843084bab895b960b4603240b095b0549853b05260426490b495b29592534253954390434351405132505310
private theorem box22839_11_gram78_checked : box22839_11_gram78.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram76_right = true :=
  Tree.checkToFrom_close_eq box22839_11_gram78_run (by decide +kernel)

def box22839_11_gram76 : Tree 12 := .split 6 0xb9a6a640a041975440519541 0 5 (199159100897893) box22839_11_gram77 box22839_11_gram78
private theorem box22839_11_gram76_checked : box22839_11_gram76.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram75_left = true :=
  Tree.checkToFrom_split_eq box22839_11_gram76_run box22839_11_gram76_left_eq box22839_11_gram76_right_eq box22839_11_gram77_checked box22839_11_gram78_checked

private def box22839_11_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram75_right.bind (run row22839Orientation.signs 32 0x60428571a5416490a6406340a198a098b9a6a6b598757194a9749754b3546593809342539043635260427532a541954164904390a64063403240a798a198a098b4957395b29597859875a9749754425391439043604275328571954164904390719465938093a083925342539143904360429541a0416490439063403240a798a398978598759754a3544253954391439043435140519541))).map Grid.toRows)
private def box22839_11_gram79_run0 : Option (Grid 12) := box22839_11_gram79_run0Rows.map Grid.ofRows
private theorem box22839_11_gram79_run0_eq : (box22839_11_gram75_right.bind (run row22839Orientation.signs 32 0x60428571a5416490a6406340a198a098b9a6a6b598757194a9749754b3546593809342539043635260427532a541954164904390a64063403240a798a198a098b4957395b29597859875a9749754425391439043604275328571954164904390719465938093a083925342539143904360429541a0416490439063403240a798a398978598759754a3544253954391439043435140519541)) = box22839_11_gram79_run0 := by decide +kernel

private def box22839_11_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram79_run0.bind (run row22839Orientation.signs 32 0x60428571a5416490a6406340a198a098b9a6a6b598757194a9749754b3546593809342539043635260427532a541954164904390a64063403240a798a198a098b4957395b29597859875a974975442539143904360427532))).map Grid.toRows)
private def box22839_11_gram79_run32 : Option (Grid 12) := box22839_11_gram79_run32Rows.map Grid.ofRows
private theorem box22839_11_gram79_run32_eq : (box22839_11_gram79_run0.bind (run row22839Orientation.signs 32 0x60428571a5416490a6406340a198a098b9a6a6b598757194a9749754b3546593809342539043635260427532a541954164904390a64063403240a798a198a098b4957395b29597859875a974975442539143904360427532)) = box22839_11_gram79_run32 := by decide +kernel

private def box22839_11_gram79_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram79_run32.bind (run row22839Orientation.signs 12 0x60428571a5416490a6406340a198a098b9a6a6b598757194))).map Grid.toRows)
private def box22839_11_gram79_run64 : Option (Grid 12) := box22839_11_gram79_run64Rows.map Grid.ofRows
private theorem box22839_11_gram79_run64_eq : (box22839_11_gram79_run32.bind (run row22839Orientation.signs 12 0x60428571a5416490a6406340a198a098b9a6a6b598757194)) = box22839_11_gram79_run64 := by decide +kernel

private theorem box22839_11_gram79_run : box22839_11_gram75_right.bind (run row22839Orientation.signs 76 0x60428571a5416490a6406340a198a098b9a6a6b598757194a9749754b3546593809342539043635260427532a541954164904390a64063403240a798a198a098b4957395b29597859875a9749754425391439043604275328571954164904390719465938093a083925342539143904360429541a0416490439063403240a798a398978598759754a3544253954391439043435140519541) = box22839_11_gram79_run64 :=
  run_from_eq row22839Orientation.signs 32 44 0x60428571a5416490a6406340a198a098b9a6a6b598757194a9749754b3546593809342539043635260427532a541954164904390a64063403240a798a198a098b4957395b29597859875a9749754425391439043604275328571954164904390719465938093a083925342539143904360429541a0416490439063403240a798a398978598759754a3544253954391439043435140519541 box22839_11_gram79_run0_eq (run_from_eq row22839Orientation.signs 32 12 0x60428571a5416490a6406340a198a098b9a6a6b598757194a9749754b3546593809342539043635260427532a541954164904390a64063403240a798a198a098b4957395b29597859875a974975442539143904360427532 box22839_11_gram79_run32_eq (box22839_11_gram79_run64_eq))

private def box22839_11_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram79_run64 0 0 0 5 (199159100897893) false).map Grid.toRows)
private def box22839_11_gram79_left : Option (Grid 12) := box22839_11_gram79_leftRows.map Grid.ofRows
private theorem box22839_11_gram79_left_eq : splitChild? row22839Orientation.signs box22839_11_gram79_run64 0 0 0 5 (199159100897893) false = box22839_11_gram79_left := by decide +kernel

private def box22839_11_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram79_run64 0 0 0 5 (199159100897893) true).map Grid.toRows)
private def box22839_11_gram79_right : Option (Grid 12) := box22839_11_gram79_rightRows.map Grid.ofRows
private theorem box22839_11_gram79_right_eq : splitChild? row22839Orientation.signs box22839_11_gram79_run64 0 0 0 5 (199159100897893) true = box22839_11_gram79_right := by decide +kernel

private def box22839_11_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram79_left.bind (run row22839Orientation.signs 32 0x90a8a0b6a6b5b095a5b4b0a4a974b954659398539543904363526052a5419541b4a04390b960b460a640634065ba85a9a198a098a5b6a6b5b09597859875b054a054659380539543914390436352b05260427532735143514051853165405310))).map Grid.toRows)
private def box22839_11_gram80_run0 : Option (Grid 12) := box22839_11_gram80_run0Rows.map Grid.ofRows
private theorem box22839_11_gram80_run0_eq : (box22839_11_gram79_left.bind (run row22839Orientation.signs 32 0x90a8a0b6a6b5b095a5b4b0a4a974b954659398539543904363526052a5419541b4a04390b960b460a640634065ba85a9a198a098a5b6a6b5b09597859875b054a054659380539543914390436352b05260427532735143514051853165405310)) = box22839_11_gram80_run0 := by decide +kernel

private def box22839_11_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram80_run0.bind (run row22839Orientation.signs 16 0x90a8a0b6a6b5b095a5b4b0a4a974b954659398539543904363526052a5419541))).map Grid.toRows)
private def box22839_11_gram80_run32 : Option (Grid 12) := box22839_11_gram80_run32Rows.map Grid.ofRows
private theorem box22839_11_gram80_run32_eq : (box22839_11_gram80_run0.bind (run row22839Orientation.signs 16 0x90a8a0b6a6b5b095a5b4b0a4a974b954659398539543904363526052a5419541)) = box22839_11_gram80_run32 := by decide +kernel

private theorem box22839_11_gram80_run : box22839_11_gram79_left.bind (run row22839Orientation.signs 48 0x90a8a0b6a6b5b095a5b4b0a4a974b954659398539543904363526052a5419541b4a04390b960b460a640634065ba85a9a198a098a5b6a6b5b09597859875b054a054659380539543914390436352b05260427532735143514051853165405310) = box22839_11_gram80_run32 :=
  run_from_eq row22839Orientation.signs 32 16 0x90a8a0b6a6b5b095a5b4b0a4a974b954659398539543904363526052a5419541b4a04390b960b460a640634065ba85a9a198a098a5b6a6b5b09597859875b054a054659380539543914390436352b05260427532735143514051853165405310 box22839_11_gram80_run0_eq (box22839_11_gram80_run32_eq)

def box22839_11_gram80 : Tree 12 := .close 48 0x90a8a0b6a6b5b095a5b4b0a4a974b954659398539543904363526052a5419541b4a04390b960b460a640634065ba85a9a198a098a5b6a6b5b09597859875b054a054659380539543914390436352b05260427532735143514051853165405310
private theorem box22839_11_gram80_checked : box22839_11_gram80.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram79_left = true :=
  Tree.checkToFrom_close_eq box22839_11_gram80_run (by decide +kernel)

private def box22839_11_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram79_right.bind (run row22839Orientation.signs 19 0xb0a4b064b054b4a06490b460a098b095a974a0544093985397539543b0439043435140515310))).map Grid.toRows)
private def box22839_11_gram81_run0 : Option (Grid 12) := box22839_11_gram81_run0Rows.map Grid.ofRows
private theorem box22839_11_gram81_run0_eq : (box22839_11_gram79_right.bind (run row22839Orientation.signs 19 0xb0a4b064b054b4a06490b460a098b095a974a0544093985397539543b0439043435140515310)) = box22839_11_gram81_run0 := by decide +kernel

private theorem box22839_11_gram81_run : box22839_11_gram79_right.bind (run row22839Orientation.signs 19 0xb0a4b064b054b4a06490b460a098b095a974a0544093985397539543b0439043435140515310) = box22839_11_gram81_run0 :=
  box22839_11_gram81_run0_eq

def box22839_11_gram81 : Tree 12 := .close 19 0xb0a4b064b054b4a06490b460a098b095a974a0544093985397539543b0439043435140515310
private theorem box22839_11_gram81_checked : box22839_11_gram81.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram79_right = true :=
  Tree.checkToFrom_close_eq box22839_11_gram81_run (by decide +kernel)

def box22839_11_gram79 : Tree 12 := .split 76 0x60428571a5416490a6406340a198a098b9a6a6b598757194a9749754b3546593809342539043635260427532a541954164904390a64063403240a798a198a098b4957395b29597859875a9749754425391439043604275328571954164904390719465938093a083925342539143904360429541a0416490439063403240a798a398978598759754a3544253954391439043435140519541 0 5 (199159100897893) box22839_11_gram80 box22839_11_gram81
private theorem box22839_11_gram79_checked : box22839_11_gram79.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram75_right = true :=
  Tree.checkToFrom_split_eq box22839_11_gram79_run box22839_11_gram79_left_eq box22839_11_gram79_right_eq box22839_11_gram80_checked box22839_11_gram81_checked

def box22839_11_gram75 : Tree 12 := .split 3 0x914343515310 4 5 (145668144387842) box22839_11_gram76 box22839_11_gram79
private theorem box22839_11_gram75_checked : box22839_11_gram75.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram69_right = true :=
  Tree.checkToFrom_split_eq box22839_11_gram75_run box22839_11_gram75_left_eq box22839_11_gram75_right_eq box22839_11_gram76_checked box22839_11_gram79_checked

def box22839_11_gram69 : Tree 12 := .split 2 0xa1544051 0 5 (190097087774079) box22839_11_gram70 box22839_11_gram75
private theorem box22839_11_gram69_checked : box22839_11_gram69.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram49_right = true :=
  Tree.checkToFrom_split_eq box22839_11_gram69_run box22839_11_gram69_left_eq box22839_11_gram69_right_eq box22839_11_gram70_checked box22839_11_gram75_checked

def box22839_11_gram49 : Tree 12 := .split 0 0x0 4 5 (135726191506515) box22839_11_gram50 box22839_11_gram69
theorem box22839_11_gram49_checked : box22839_11_gram49.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram45_right = true :=
  Tree.checkToFrom_split_eq box22839_11_gram49_run box22839_11_gram49_left_eq box22839_11_gram49_right_eq box22839_11_gram50_checked box22839_11_gram69_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
