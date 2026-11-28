module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

/-! # Gram checks for row 36647 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_14_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram211_right.bind (run row36647Orientation.signs 7 0x425121a661546194915442a69564))).map Grid.toRows)
private def box36647_14_gram263_run0 : Option (Grid 11) := box36647_14_gram263_run0Rows.map Grid.ofRows
private theorem box36647_14_gram263_run0_eq : (box36647_14_gram211_right.bind (run row36647Orientation.signs 7 0x425121a661546194915442a69564)) = box36647_14_gram263_run0 := by decide +kernel

private theorem box36647_14_gram263_run : box36647_14_gram211_right.bind (run row36647Orientation.signs 7 0x425121a661546194915442a69564) = box36647_14_gram263_run0 :=
  box36647_14_gram263_run0_eq

private def box36647_14_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram263_run0 0 0 5 6 (77382656350752) false).map Grid.toRows)
private def box36647_14_gram263_left : Option (Grid 11) := box36647_14_gram263_leftRows.map Grid.ofRows
private theorem box36647_14_gram263_left_eq : splitChild? row36647Orientation.signs box36647_14_gram263_run0 0 0 5 6 (77382656350752) false = box36647_14_gram263_left := by decide +kernel

private def box36647_14_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram263_run0 0 0 5 6 (77382656350752) true).map Grid.toRows)
private def box36647_14_gram263_right : Option (Grid 11) := box36647_14_gram263_rightRows.map Grid.ofRows
private theorem box36647_14_gram263_right_eq : splitChild? row36647Orientation.signs box36647_14_gram263_run0 0 0 5 6 (77382656350752) true = box36647_14_gram263_right := by decide +kernel

private def box36647_14_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram263_left.bind (run row36647Orientation.signs 2 0xa2654265))).map Grid.toRows)
private def box36647_14_gram264_run0 : Option (Grid 11) := box36647_14_gram264_run0Rows.map Grid.ofRows
private theorem box36647_14_gram264_run0_eq : (box36647_14_gram263_left.bind (run row36647Orientation.signs 2 0xa2654265)) = box36647_14_gram264_run0 := by decide +kernel

private theorem box36647_14_gram264_run : box36647_14_gram263_left.bind (run row36647Orientation.signs 2 0xa2654265) = box36647_14_gram264_run0 :=
  box36647_14_gram264_run0_eq

private def box36647_14_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram264_run0 0 0 4 5 (65054350993799) false).map Grid.toRows)
private def box36647_14_gram264_left : Option (Grid 11) := box36647_14_gram264_leftRows.map Grid.ofRows
private theorem box36647_14_gram264_left_eq : splitChild? row36647Orientation.signs box36647_14_gram264_run0 0 0 4 5 (65054350993799) false = box36647_14_gram264_left := by decide +kernel

private def box36647_14_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram264_run0 0 0 4 5 (65054350993799) true).map Grid.toRows)
private def box36647_14_gram264_right : Option (Grid 11) := box36647_14_gram264_rightRows.map Grid.ofRows
private theorem box36647_14_gram264_right_eq : splitChild? row36647Orientation.signs box36647_14_gram264_run0 0 0 4 5 (65054350993799) true = box36647_14_gram264_right := by decide +kernel

private def box36647_14_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram264_left.bind (run row36647Orientation.signs 8 0x925474954265216595646154a45295424251))).map Grid.toRows)
private def box36647_14_gram265_run0 : Option (Grid 11) := box36647_14_gram265_run0Rows.map Grid.ofRows
private theorem box36647_14_gram265_run0_eq : (box36647_14_gram264_left.bind (run row36647Orientation.signs 8 0x925474954265216595646154a45295424251)) = box36647_14_gram265_run0 := by decide +kernel

private def box36647_14_gram265_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram265_run0.bind (run row36647Orientation.signs 1 0x9254))).map Grid.toRows)
private def box36647_14_gram265_run8 : Option (Grid 11) := box36647_14_gram265_run8Rows.map Grid.ofRows
private theorem box36647_14_gram265_run8_eq : (box36647_14_gram265_run0.bind (run row36647Orientation.signs 1 0x9254)) = box36647_14_gram265_run8 := by decide +kernel

private theorem box36647_14_gram265_run : box36647_14_gram264_left.bind (run row36647Orientation.signs 9 0x925474954265216595646154a45295424251) = box36647_14_gram265_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x925474954265216595646154a45295424251 box36647_14_gram265_run0_eq (box36647_14_gram265_run8_eq)

private def box36647_14_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram265_run8 0 0 4 6 (-163680793849423) false).map Grid.toRows)
private def box36647_14_gram265_left : Option (Grid 11) := box36647_14_gram265_leftRows.map Grid.ofRows
private theorem box36647_14_gram265_left_eq : splitChild? row36647Orientation.signs box36647_14_gram265_run8 0 0 4 6 (-163680793849423) false = box36647_14_gram265_left := by decide +kernel

private def box36647_14_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram265_run8 0 0 4 6 (-163680793849423) true).map Grid.toRows)
private def box36647_14_gram265_right : Option (Grid 11) := box36647_14_gram265_rightRows.map Grid.ofRows
private theorem box36647_14_gram265_right_eq : splitChild? row36647Orientation.signs box36647_14_gram265_run8 0 0 4 6 (-163680793849423) true = box36647_14_gram265_right := by decide +kernel

private def box36647_14_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram265_left.bind (run row36647Orientation.signs 8 0x81308120312082a93284a96482738073437298428742702182a9a475725471547492984282a982a686a4a96498649264925472547492a465956472547492))).map Grid.toRows)
private def box36647_14_gram266_run0 : Option (Grid 11) := box36647_14_gram266_run0Rows.map Grid.ofRows
private theorem box36647_14_gram266_run0_eq : (box36647_14_gram265_left.bind (run row36647Orientation.signs 8 0x81308120312082a93284a96482738073437298428742702182a9a475725471547492984282a982a686a4a96498649264925472547492a465956472547492)) = box36647_14_gram266_run0 := by decide +kernel

private def box36647_14_gram266_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram266_run0.bind (run row36647Orientation.signs 8 0x81308120312082a93284a96482738073437298428742702182a9a475725471547492984282a982a686a4a9649864))).map Grid.toRows)
private def box36647_14_gram266_run8 : Option (Grid 11) := box36647_14_gram266_run8Rows.map Grid.ofRows
private theorem box36647_14_gram266_run8_eq : (box36647_14_gram266_run0.bind (run row36647Orientation.signs 8 0x81308120312082a93284a96482738073437298428742702182a9a475725471547492984282a982a686a4a9649864)) = box36647_14_gram266_run8 := by decide +kernel

private def box36647_14_gram266_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram266_run8.bind (run row36647Orientation.signs 8 0x81308120312082a93284a96482738073437298428742702182a9a4757254))).map Grid.toRows)
private def box36647_14_gram266_run16 : Option (Grid 11) := box36647_14_gram266_run16Rows.map Grid.ofRows
private theorem box36647_14_gram266_run16_eq : (box36647_14_gram266_run8.bind (run row36647Orientation.signs 8 0x81308120312082a93284a96482738073437298428742702182a9a4757254)) = box36647_14_gram266_run16 := by decide +kernel

private def box36647_14_gram266_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram266_run16.bind (run row36647Orientation.signs 7 0x81308120312082a93284a9648273))).map Grid.toRows)
private def box36647_14_gram266_run24 : Option (Grid 11) := box36647_14_gram266_run24Rows.map Grid.ofRows
private theorem box36647_14_gram266_run24_eq : (box36647_14_gram266_run16.bind (run row36647Orientation.signs 7 0x81308120312082a93284a9648273)) = box36647_14_gram266_run24 := by decide +kernel

private theorem box36647_14_gram266_run : box36647_14_gram265_left.bind (run row36647Orientation.signs 31 0x81308120312082a93284a96482738073437298428742702182a9a475725471547492984282a982a686a4a96498649264925472547492a465956472547492) = box36647_14_gram266_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x81308120312082a93284a96482738073437298428742702182a9a475725471547492984282a982a686a4a96498649264925472547492a465956472547492 box36647_14_gram266_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x81308120312082a93284a96482738073437298428742702182a9a475725471547492984282a982a686a4a9649864 box36647_14_gram266_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x81308120312082a93284a96482738073437298428742702182a9a4757254 box36647_14_gram266_run16_eq (box36647_14_gram266_run24_eq)))

def box36647_14_gram266 : Tree 11 := .close 31 0x81308120312082a93284a96482738073437298428742702182a9a475725471547492984282a982a686a4a96498649264925472547492a465956472547492
private theorem box36647_14_gram266_checked : box36647_14_gram266.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram265_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram266_run (by decide +kernel)

private def box36647_14_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram265_right.bind (run row36647Orientation.signs 3 0x546242515462))).map Grid.toRows)
private def box36647_14_gram267_run0 : Option (Grid 11) := box36647_14_gram267_run0Rows.map Grid.ofRows
private theorem box36647_14_gram267_run0_eq : (box36647_14_gram265_right.bind (run row36647Orientation.signs 3 0x546242515462)) = box36647_14_gram267_run0 := by decide +kernel

private theorem box36647_14_gram267_run : box36647_14_gram265_right.bind (run row36647Orientation.signs 3 0x546242515462) = box36647_14_gram267_run0 :=
  box36647_14_gram267_run0_eq

def box36647_14_gram267 : Tree 11 := .close 3 0x546242515462
private theorem box36647_14_gram267_checked : box36647_14_gram267.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram265_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram267_run (by decide +kernel)

def box36647_14_gram265 : Tree 11 := .split 9 0x925474954265216595646154a45295424251 4 6 (-163680793849423) box36647_14_gram266 box36647_14_gram267
private theorem box36647_14_gram265_checked : box36647_14_gram265.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram264_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram265_run box36647_14_gram265_left_eq box36647_14_gram265_right_eq box36647_14_gram266_checked box36647_14_gram267_checked

private def box36647_14_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram264_right.bind (run row36647Orientation.signs 8 0x2170712072107254715470547083879274928092984290a182a9a265a165a9649864926491649254725491547492a4526152a05295426542504264514051954190415021a2654265216586a4869491649254725461547492a462a4526152654264514051502182a67495a265426595649254915461542154615265424265956465424251))).map Grid.toRows)
private def box36647_14_gram268_run0 : Option (Grid 11) := box36647_14_gram268_run0Rows.map Grid.ofRows
private theorem box36647_14_gram268_run0_eq : (box36647_14_gram264_right.bind (run row36647Orientation.signs 8 0x2170712072107254715470547083879274928092984290a182a9a265a165a9649864926491649254725491547492a4526152a05295426542504264514051954190415021a2654265216586a4869491649254725461547492a462a4526152654264514051502182a67495a265426595649254915461542154615265424265956465424251)) = box36647_14_gram268_run0 := by decide +kernel

private def box36647_14_gram268_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram268_run0.bind (run row36647Orientation.signs 8 0x2170712072107254715470547083879274928092984290a182a9a265a165a9649864926491649254725491547492a4526152a05295426542504264514051954190415021a2654265216586a4869491649254725461547492a462a4526152654264514051502182a67495a2654265956492549154))).map Grid.toRows)
private def box36647_14_gram268_run8 : Option (Grid 11) := box36647_14_gram268_run8Rows.map Grid.ofRows
private theorem box36647_14_gram268_run8_eq : (box36647_14_gram268_run0.bind (run row36647Orientation.signs 8 0x2170712072107254715470547083879274928092984290a182a9a265a165a9649864926491649254725491547492a4526152a05295426542504264514051954190415021a2654265216586a4869491649254725461547492a462a4526152654264514051502182a67495a2654265956492549154)) = box36647_14_gram268_run8 := by decide +kernel

private def box36647_14_gram268_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram268_run8.bind (run row36647Orientation.signs 8 0x2170712072107254715470547083879274928092984290a182a9a265a165a9649864926491649254725491547492a4526152a05295426542504264514051954190415021a2654265216586a4869491649254725461547492a462a4526152654264514051))).map Grid.toRows)
private def box36647_14_gram268_run16 : Option (Grid 11) := box36647_14_gram268_run16Rows.map Grid.ofRows
private theorem box36647_14_gram268_run16_eq : (box36647_14_gram268_run8.bind (run row36647Orientation.signs 8 0x2170712072107254715470547083879274928092984290a182a9a265a165a9649864926491649254725491547492a4526152a05295426542504264514051954190415021a2654265216586a4869491649254725461547492a462a4526152654264514051)) = box36647_14_gram268_run16 := by decide +kernel

private def box36647_14_gram268_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram268_run16.bind (run row36647Orientation.signs 8 0x2170712072107254715470547083879274928092984290a182a9a265a165a9649864926491649254725491547492a4526152a05295426542504264514051954190415021a2654265216586a48694916492547254))).map Grid.toRows)
private def box36647_14_gram268_run24 : Option (Grid 11) := box36647_14_gram268_run24Rows.map Grid.ofRows
private theorem box36647_14_gram268_run24_eq : (box36647_14_gram268_run16.bind (run row36647Orientation.signs 8 0x2170712072107254715470547083879274928092984290a182a9a265a165a9649864926491649254725491547492a4526152a05295426542504264514051954190415021a2654265216586a48694916492547254)) = box36647_14_gram268_run24 := by decide +kernel

private def box36647_14_gram268_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram268_run24.bind (run row36647Orientation.signs 8 0x2170712072107254715470547083879274928092984290a182a9a265a165a9649864926491649254725491547492a4526152a05295426542504264514051954190415021))).map Grid.toRows)
private def box36647_14_gram268_run32 : Option (Grid 11) := box36647_14_gram268_run32Rows.map Grid.ofRows
private theorem box36647_14_gram268_run32_eq : (box36647_14_gram268_run24.bind (run row36647Orientation.signs 8 0x2170712072107254715470547083879274928092984290a182a9a265a165a9649864926491649254725491547492a4526152a05295426542504264514051954190415021)) = box36647_14_gram268_run32 := by decide +kernel

private def box36647_14_gram268_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram268_run32.bind (run row36647Orientation.signs 8 0x2170712072107254715470547083879274928092984290a182a9a265a165a9649864926491649254725491547492a4526152a052))).map Grid.toRows)
private def box36647_14_gram268_run40 : Option (Grid 11) := box36647_14_gram268_run40Rows.map Grid.ofRows
private theorem box36647_14_gram268_run40_eq : (box36647_14_gram268_run32.bind (run row36647Orientation.signs 8 0x2170712072107254715470547083879274928092984290a182a9a265a165a9649864926491649254725491547492a4526152a052)) = box36647_14_gram268_run40 := by decide +kernel

private def box36647_14_gram268_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram268_run40.bind (run row36647Orientation.signs 8 0x2170712072107254715470547083879274928092984290a182a9a265a165a96498649264))).map Grid.toRows)
private def box36647_14_gram268_run48 : Option (Grid 11) := box36647_14_gram268_run48Rows.map Grid.ofRows
private theorem box36647_14_gram268_run48_eq : (box36647_14_gram268_run40.bind (run row36647Orientation.signs 8 0x2170712072107254715470547083879274928092984290a182a9a265a165a96498649264)) = box36647_14_gram268_run48 := by decide +kernel

private def box36647_14_gram268_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram268_run48.bind (run row36647Orientation.signs 8 0x2170712072107254715470547083879274928092))).map Grid.toRows)
private def box36647_14_gram268_run56 : Option (Grid 11) := box36647_14_gram268_run56Rows.map Grid.ofRows
private theorem box36647_14_gram268_run56_eq : (box36647_14_gram268_run48.bind (run row36647Orientation.signs 8 0x2170712072107254715470547083879274928092)) = box36647_14_gram268_run56 := by decide +kernel

private def box36647_14_gram268_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram268_run56.bind (run row36647Orientation.signs 2 0x21707120))).map Grid.toRows)
private def box36647_14_gram268_run64 : Option (Grid 11) := box36647_14_gram268_run64Rows.map Grid.ofRows
private theorem box36647_14_gram268_run64_eq : (box36647_14_gram268_run56.bind (run row36647Orientation.signs 2 0x21707120)) = box36647_14_gram268_run64 := by decide +kernel

private theorem box36647_14_gram268_run : box36647_14_gram264_right.bind (run row36647Orientation.signs 66 0x2170712072107254715470547083879274928092984290a182a9a265a165a9649864926491649254725491547492a4526152a05295426542504264514051954190415021a2654265216586a4869491649254725461547492a462a4526152654264514051502182a67495a265426595649254915461542154615265424265956465424251) = box36647_14_gram268_run64 :=
  run_from_eq row36647Orientation.signs 8 58 0x2170712072107254715470547083879274928092984290a182a9a265a165a9649864926491649254725491547492a4526152a05295426542504264514051954190415021a2654265216586a4869491649254725461547492a462a4526152654264514051502182a67495a265426595649254915461542154615265424265956465424251 box36647_14_gram268_run0_eq (run_from_eq row36647Orientation.signs 8 50 0x2170712072107254715470547083879274928092984290a182a9a265a165a9649864926491649254725491547492a4526152a05295426542504264514051954190415021a2654265216586a4869491649254725461547492a462a4526152654264514051502182a67495a2654265956492549154 box36647_14_gram268_run8_eq (run_from_eq row36647Orientation.signs 8 42 0x2170712072107254715470547083879274928092984290a182a9a265a165a9649864926491649254725491547492a4526152a05295426542504264514051954190415021a2654265216586a4869491649254725461547492a462a4526152654264514051 box36647_14_gram268_run16_eq (run_from_eq row36647Orientation.signs 8 34 0x2170712072107254715470547083879274928092984290a182a9a265a165a9649864926491649254725491547492a4526152a05295426542504264514051954190415021a2654265216586a48694916492547254 box36647_14_gram268_run24_eq (run_from_eq row36647Orientation.signs 8 26 0x2170712072107254715470547083879274928092984290a182a9a265a165a9649864926491649254725491547492a4526152a05295426542504264514051954190415021 box36647_14_gram268_run32_eq (run_from_eq row36647Orientation.signs 8 18 0x2170712072107254715470547083879274928092984290a182a9a265a165a9649864926491649254725491547492a4526152a052 box36647_14_gram268_run40_eq (run_from_eq row36647Orientation.signs 8 10 0x2170712072107254715470547083879274928092984290a182a9a265a165a96498649264 box36647_14_gram268_run48_eq (run_from_eq row36647Orientation.signs 8 2 0x2170712072107254715470547083879274928092 box36647_14_gram268_run56_eq (box36647_14_gram268_run64_eq))))))))

def box36647_14_gram268 : Tree 11 := .close 66 0x2170712072107254715470547083879274928092984290a182a9a265a165a9649864926491649254725491547492a4526152a05295426542504264514051954190415021a2654265216586a4869491649254725461547492a462a4526152654264514051502182a67495a265426595649254915461542154615265424265956465424251
private theorem box36647_14_gram268_checked : box36647_14_gram268.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram264_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram268_run (by decide +kernel)

def box36647_14_gram264 : Tree 11 := .split 2 0xa2654265 4 5 (65054350993799) box36647_14_gram265 box36647_14_gram268
private theorem box36647_14_gram264_checked : box36647_14_gram264.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram263_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram264_run box36647_14_gram264_left_eq box36647_14_gram264_right_eq box36647_14_gram265_checked box36647_14_gram268_checked

private def box36647_14_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram263_right.bind (run row36647Orientation.signs 8 0x546242515462645265425461426561546152))).map Grid.toRows)
private def box36647_14_gram269_run0 : Option (Grid 11) := box36647_14_gram269_run0Rows.map Grid.ofRows
private theorem box36647_14_gram269_run0_eq : (box36647_14_gram263_right.bind (run row36647Orientation.signs 8 0x546242515462645265425461426561546152)) = box36647_14_gram269_run0 := by decide +kernel

private def box36647_14_gram269_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram269_run0.bind (run row36647Orientation.signs 1 0x5462))).map Grid.toRows)
private def box36647_14_gram269_run8 : Option (Grid 11) := box36647_14_gram269_run8Rows.map Grid.ofRows
private theorem box36647_14_gram269_run8_eq : (box36647_14_gram269_run0.bind (run row36647Orientation.signs 1 0x5462)) = box36647_14_gram269_run8 := by decide +kernel

private theorem box36647_14_gram269_run : box36647_14_gram263_right.bind (run row36647Orientation.signs 9 0x546242515462645265425461426561546152) = box36647_14_gram269_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x546242515462645265425461426561546152 box36647_14_gram269_run0_eq (box36647_14_gram269_run8_eq)

def box36647_14_gram269 : Tree 11 := .close 9 0x546242515462645265425461426561546152
private theorem box36647_14_gram269_checked : box36647_14_gram269.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram263_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram269_run (by decide +kernel)

def box36647_14_gram263 : Tree 11 := .split 7 0x425121a661546194915442a69564 5 6 (77382656350752) box36647_14_gram264 box36647_14_gram269
theorem box36647_14_gram263_checked : box36647_14_gram263.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram211_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram263_run box36647_14_gram263_left_eq box36647_14_gram263_right_eq box36647_14_gram264_checked box36647_14_gram269_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
