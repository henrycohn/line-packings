module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box15.Bounds

/-! # Gram checks for row 13172 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box13172_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram34_right.bind (run row13172Orientation.signs 32 0xb3a8b3a753a7a574a8b3b783b3a787a3b78386b9a8b386b387a3548063b993b890b8b3a7a8b3b783b043b3a8b3a7a8b3b783a873b3a8b3a787a3b740a8b3b043b3a8b0a8b3a7a8b3b740b3a7b043b3a8a8b3a873a073))).map Grid.toRows)
private def box13172_15_gram48_run0 : Option (Grid 12) := box13172_15_gram48_run0Rows.map Grid.ofRows
private theorem box13172_15_gram48_run0_eq : (box13172_15_gram34_right.bind (run row13172Orientation.signs 32 0xb3a8b3a753a7a574a8b3b783b3a787a3b78386b9a8b386b387a3548063b993b890b8b3a7a8b3b783b043b3a8b3a7a8b3b783a873b3a8b3a787a3b740a8b3b043b3a8b0a8b3a7a8b3b740b3a7b043b3a8a8b3a873a073)) = box13172_15_gram48_run0 := by decide +kernel

private def box13172_15_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram48_run0.bind (run row13172Orientation.signs 11 0xb3a8b3a753a7a574a8b3b783b3a787a3b78386b9a8b3))).map Grid.toRows)
private def box13172_15_gram48_run32 : Option (Grid 12) := box13172_15_gram48_run32Rows.map Grid.ofRows
private theorem box13172_15_gram48_run32_eq : (box13172_15_gram48_run0.bind (run row13172Orientation.signs 11 0xb3a8b3a753a7a574a8b3b783b3a787a3b78386b9a8b3)) = box13172_15_gram48_run32 := by decide +kernel

private theorem box13172_15_gram48_run : box13172_15_gram34_right.bind (run row13172Orientation.signs 43 0xb3a8b3a753a7a574a8b3b783b3a787a3b78386b9a8b386b387a3548063b993b890b8b3a7a8b3b783b043b3a8b3a7a8b3b783a873b3a8b3a787a3b740a8b3b043b3a8b0a8b3a7a8b3b740b3a7b043b3a8a8b3a873a073) = box13172_15_gram48_run32 :=
  run_from_eq row13172Orientation.signs 32 11 0xb3a8b3a753a7a574a8b3b783b3a787a3b78386b9a8b386b387a3548063b993b890b8b3a7a8b3b783b043b3a8b3a7a8b3b783a873b3a8b3a787a3b740a8b3b043b3a8b0a8b3a7a8b3b740b3a7b043b3a8a8b3a873a073 box13172_15_gram48_run0_eq (box13172_15_gram48_run32_eq)

private def box13172_15_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram48_run32 0 0 3 4 (78840944725448) false).map Grid.toRows)
private def box13172_15_gram48_left : Option (Grid 12) := box13172_15_gram48_leftRows.map Grid.ofRows
private theorem box13172_15_gram48_left_eq : splitChild? row13172Orientation.signs box13172_15_gram48_run32 0 0 3 4 (78840944725448) false = box13172_15_gram48_left := by decide +kernel

private def box13172_15_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram48_run32 0 0 3 4 (78840944725448) true).map Grid.toRows)
private def box13172_15_gram48_right : Option (Grid 12) := box13172_15_gram48_rightRows.map Grid.ofRows
private theorem box13172_15_gram48_right_eq : splitChild? row13172Orientation.signs box13172_15_gram48_run32 0 0 3 4 (78840944725448) true = box13172_15_gram48_right := by decide +kernel

private def box13172_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram48_left.bind (run row13172Orientation.signs 31 0x537454b353a8a574537454b353a8a574537454b353a8a574537454b353a8a574537454b35374548042703270b3a75074b7a354838473b743704350434031))).map Grid.toRows)
private def box13172_15_gram49_run0 : Option (Grid 12) := box13172_15_gram49_run0Rows.map Grid.ofRows
private theorem box13172_15_gram49_run0_eq : (box13172_15_gram48_left.bind (run row13172Orientation.signs 31 0x537454b353a8a574537454b353a8a574537454b353a8a574537454b353a8a574537454b35374548042703270b3a75074b7a354838473b743704350434031)) = box13172_15_gram49_run0 := by decide +kernel

private theorem box13172_15_gram49_run : box13172_15_gram48_left.bind (run row13172Orientation.signs 31 0x537454b353a8a574537454b353a8a574537454b353a8a574537454b353a8a574537454b35374548042703270b3a75074b7a354838473b743704350434031) = box13172_15_gram49_run0 :=
  box13172_15_gram49_run0_eq

private def box13172_15_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram49_run0 0 0 3 10 (-114509227300970) false).map Grid.toRows)
private def box13172_15_gram49_left : Option (Grid 12) := box13172_15_gram49_leftRows.map Grid.ofRows
private theorem box13172_15_gram49_left_eq : splitChild? row13172Orientation.signs box13172_15_gram49_run0 0 0 3 10 (-114509227300970) false = box13172_15_gram49_left := by decide +kernel

private def box13172_15_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram49_run0 0 0 3 10 (-114509227300970) true).map Grid.toRows)
private def box13172_15_gram49_right : Option (Grid 12) := box13172_15_gram49_rightRows.map Grid.ofRows
private theorem box13172_15_gram49_right_eq : splitChild? row13172Orientation.signs box13172_15_gram49_run0 0 0 3 10 (-114509227300970) true = box13172_15_gram49_right := by decide +kernel

private def box13172_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram49_left.bind (run row13172Orientation.signs 32 0x429892a6a2b5b2a582a5a98492b3a5838473a8538453b253a54382a032a0427093b853a8b296a2965374a054a9b3a5b354b392b374a3a573b943804370435043324074baa9b893b8b3a853a853a74296a0b4b254a8b3a5b384b364b354b3b8a3b7a34253b9439243b043324093b863b853a8b3a4a5745374a8b354b34253b3a853a8b3a7a873))).map Grid.toRows)
private def box13172_15_gram50_run0 : Option (Grid 12) := box13172_15_gram50_run0Rows.map Grid.ofRows
private theorem box13172_15_gram50_run0_eq : (box13172_15_gram49_left.bind (run row13172Orientation.signs 32 0x429892a6a2b5b2a582a5a98492b3a5838473a8538453b253a54382a032a0427093b853a8b296a2965374a054a9b3a5b354b392b374a3a573b943804370435043324074baa9b893b8b3a853a853a74296a0b4b254a8b3a5b384b364b354b3b8a3b7a34253b9439243b043324093b863b853a8b3a4a5745374a8b354b34253b3a853a8b3a7a873)) = box13172_15_gram50_run0 := by decide +kernel

private def box13172_15_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram50_run0.bind (run row13172Orientation.signs 32 0x429892a6a2b5b2a582a5a98492b3a5838473a8538453b253a54382a032a0427093b853a8b296a2965374a054a9b3a5b354b392b374a3a573b943804370435043324074baa9b8))).map Grid.toRows)
private def box13172_15_gram50_run32 : Option (Grid 12) := box13172_15_gram50_run32Rows.map Grid.ofRows
private theorem box13172_15_gram50_run32_eq : (box13172_15_gram50_run0.bind (run row13172Orientation.signs 32 0x429892a6a2b5b2a582a5a98492b3a5838473a8538453b253a54382a032a0427093b853a8b296a2965374a054a9b3a5b354b392b374a3a573b943804370435043324074baa9b8)) = box13172_15_gram50_run32 := by decide +kernel

private def box13172_15_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram50_run32.bind (run row13172Orientation.signs 3 0x429892a6a2b5))).map Grid.toRows)
private def box13172_15_gram50_run64 : Option (Grid 12) := box13172_15_gram50_run64Rows.map Grid.ofRows
private theorem box13172_15_gram50_run64_eq : (box13172_15_gram50_run32.bind (run row13172Orientation.signs 3 0x429892a6a2b5)) = box13172_15_gram50_run64 := by decide +kernel

private theorem box13172_15_gram50_run : box13172_15_gram49_left.bind (run row13172Orientation.signs 67 0x429892a6a2b5b2a582a5a98492b3a5838473a8538453b253a54382a032a0427093b853a8b296a2965374a054a9b3a5b354b392b374a3a573b943804370435043324074baa9b893b8b3a853a853a74296a0b4b254a8b3a5b384b364b354b3b8a3b7a34253b9439243b043324093b863b853a8b3a4a5745374a8b354b34253b3a853a8b3a7a873) = box13172_15_gram50_run64 :=
  run_from_eq row13172Orientation.signs 32 35 0x429892a6a2b5b2a582a5a98492b3a5838473a8538453b253a54382a032a0427093b853a8b296a2965374a054a9b3a5b354b392b374a3a573b943804370435043324074baa9b893b8b3a853a853a74296a0b4b254a8b3a5b384b364b354b3b8a3b7a34253b9439243b043324093b863b853a8b3a4a5745374a8b354b34253b3a853a8b3a7a873 box13172_15_gram50_run0_eq (run_from_eq row13172Orientation.signs 32 3 0x429892a6a2b5b2a582a5a98492b3a5838473a8538453b253a54382a032a0427093b853a8b296a2965374a054a9b3a5b354b392b374a3a573b943804370435043324074baa9b8 box13172_15_gram50_run32_eq (box13172_15_gram50_run64_eq))

def box13172_15_gram50 : Tree 12 := .close 67 0x429892a6a2b5b2a582a5a98492b3a5838473a8538453b253a54382a032a0427093b853a8b296a2965374a054a9b3a5b354b392b374a3a573b943804370435043324074baa9b893b8b3a853a853a74296a0b4b254a8b3a5b384b364b354b3b8a3b7a34253b9439243b043324093b863b853a8b3a4a5745374a8b354b34253b3a853a8b3a7a873
private theorem box13172_15_gram50_checked : box13172_15_gram50.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram49_left = true :=
  Tree.checkToFrom_close_eq box13172_15_gram50_run (by decide +kernel)

private def box13172_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram49_right.bind (run row13172Orientation.signs 9 0xa583a54354ba53a8a574537474a3a583a873))).map Grid.toRows)
private def box13172_15_gram51_run0 : Option (Grid 12) := box13172_15_gram51_run0Rows.map Grid.ofRows
private theorem box13172_15_gram51_run0_eq : (box13172_15_gram49_right.bind (run row13172Orientation.signs 9 0xa583a54354ba53a8a574537474a3a583a873)) = box13172_15_gram51_run0 := by decide +kernel

private theorem box13172_15_gram51_run : box13172_15_gram49_right.bind (run row13172Orientation.signs 9 0xa583a54354ba53a8a574537474a3a583a873) = box13172_15_gram51_run0 :=
  box13172_15_gram51_run0_eq

def box13172_15_gram51 : Tree 12 := .close 9 0xa583a54354ba53a8a574537474a3a583a873
private theorem box13172_15_gram51_checked : box13172_15_gram51.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram49_right = true :=
  Tree.checkToFrom_close_eq box13172_15_gram51_run (by decide +kernel)

def box13172_15_gram49 : Tree 12 := .split 31 0x537454b353a8a574537454b353a8a574537454b353a8a574537454b353a8a574537454b35374548042703270b3a75074b7a354838473b743704350434031 3 10 (-114509227300970) box13172_15_gram50 box13172_15_gram51
private theorem box13172_15_gram49_checked : box13172_15_gram49.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram48_left = true :=
  Tree.checkToFrom_split_eq box13172_15_gram49_run box13172_15_gram49_left_eq box13172_15_gram49_right_eq box13172_15_gram50_checked box13172_15_gram51_checked

private def box13172_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram48_right.bind (run row13172Orientation.signs 12 0x548053a7a57450748043548084b3b783847350434031b140))).map Grid.toRows)
private def box13172_15_gram52_run0 : Option (Grid 12) := box13172_15_gram52_run0Rows.map Grid.ofRows
private theorem box13172_15_gram52_run0_eq : (box13172_15_gram48_right.bind (run row13172Orientation.signs 12 0x548053a7a57450748043548084b3b783847350434031b140)) = box13172_15_gram52_run0 := by decide +kernel

private theorem box13172_15_gram52_run : box13172_15_gram48_right.bind (run row13172Orientation.signs 12 0x548053a7a57450748043548084b3b783847350434031b140) = box13172_15_gram52_run0 :=
  box13172_15_gram52_run0_eq

private def box13172_15_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram52_run0 0 0 3 10 (-114509227300970) false).map Grid.toRows)
private def box13172_15_gram52_left : Option (Grid 12) := box13172_15_gram52_leftRows.map Grid.ofRows
private theorem box13172_15_gram52_left_eq : splitChild? row13172Orientation.signs box13172_15_gram52_run0 0 0 3 10 (-114509227300970) false = box13172_15_gram52_left := by decide +kernel

private def box13172_15_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram52_run0 0 0 3 10 (-114509227300970) true).map Grid.toRows)
private def box13172_15_gram52_right : Option (Grid 12) := box13172_15_gram52_rightRows.map Grid.ofRows
private theorem box13172_15_gram52_right_eq : splitChild? row13172Orientation.signs box13172_15_gram52_run0 0 0 3 10 (-114509227300970) true = box13172_15_gram52_right := by decide +kernel

private def box13172_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram52_left.bind (run row13172Orientation.signs 21 0x425353a8a574537454b3537474baa276a8b3b7a376a3a9b893b863b8b3a853a8b3a7a8b3b7a3a873a943))).map Grid.toRows)
private def box13172_15_gram53_run0 : Option (Grid 12) := box13172_15_gram53_run0Rows.map Grid.ofRows
private theorem box13172_15_gram53_run0_eq : (box13172_15_gram52_left.bind (run row13172Orientation.signs 21 0x425353a8a574537454b3537474baa276a8b3b7a376a3a9b893b863b8b3a853a8b3a7a8b3b7a3a873a943)) = box13172_15_gram53_run0 := by decide +kernel

private theorem box13172_15_gram53_run : box13172_15_gram52_left.bind (run row13172Orientation.signs 21 0x425353a8a574537454b3537474baa276a8b3b7a376a3a9b893b863b8b3a853a8b3a7a8b3b7a3a873a943) = box13172_15_gram53_run0 :=
  box13172_15_gram53_run0_eq

private def box13172_15_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram53_run0 0 0 3 4 (83737402002632) false).map Grid.toRows)
private def box13172_15_gram53_left : Option (Grid 12) := box13172_15_gram53_leftRows.map Grid.ofRows
private theorem box13172_15_gram53_left_eq : splitChild? row13172Orientation.signs box13172_15_gram53_run0 0 0 3 4 (83737402002632) false = box13172_15_gram53_left := by decide +kernel

private def box13172_15_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram53_run0 0 0 3 4 (83737402002632) true).map Grid.toRows)
private def box13172_15_gram53_right : Option (Grid 12) := box13172_15_gram53_rightRows.map Grid.ofRows
private theorem box13172_15_gram53_right_eq : splitChild? row13172Orientation.signs box13172_15_gram53_run0 0 0 3 4 (83737402002632) true = box13172_15_gram53_right := by decide +kernel

private def box13172_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram53_left.bind (run row13172Orientation.signs 32 0xa296a08642b5728582a3a873874382438043704390628490a9804270a940324086b9b296a296a0867285b9a482a37483a87387439243824390438043704390628490a9804270a940a296a0867285938482a3a873874392438243904380438490a980a940a296a086938480438490a98080438490804390628490a940924380439062324042b5845392433240b29642b5537454b39243324053a860a8b29642b5924332a0b296a296a5744253924332a04270a0b4537454b374a38473b043a043904370434031))).map Grid.toRows)
private def box13172_15_gram54_run0 : Option (Grid 12) := box13172_15_gram54_run0Rows.map Grid.ofRows
private theorem box13172_15_gram54_run0_eq : (box13172_15_gram53_left.bind (run row13172Orientation.signs 32 0xa296a08642b5728582a3a873874382438043704390628490a9804270a940324086b9b296a296a0867285b9a482a37483a87387439243824390438043704390628490a9804270a940a296a0867285938482a3a873874392438243904380438490a980a940a296a086938480438490a98080438490804390628490a940924380439062324042b5845392433240b29642b5537454b39243324053a860a8b29642b5924332a0b296a296a5744253924332a04270a0b4537454b374a38473b043a043904370434031)) = box13172_15_gram54_run0 := by decide +kernel

private def box13172_15_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram54_run0.bind (run row13172Orientation.signs 32 0xa296a08642b5728582a3a873874382438043704390628490a9804270a940324086b9b296a296a0867285b9a482a37483a87387439243824390438043704390628490a9804270a940a296a0867285938482a3a873874392438243904380438490a980a940a296a086938480438490a98080438490804390628490a940924380439062324042b5))).map Grid.toRows)
private def box13172_15_gram54_run32 : Option (Grid 12) := box13172_15_gram54_run32Rows.map Grid.ofRows
private theorem box13172_15_gram54_run32_eq : (box13172_15_gram54_run0.bind (run row13172Orientation.signs 32 0xa296a08642b5728582a3a873874382438043704390628490a9804270a940324086b9b296a296a0867285b9a482a37483a87387439243824390438043704390628490a9804270a940a296a0867285938482a3a873874392438243904380438490a980a940a296a086938480438490a98080438490804390628490a940924380439062324042b5)) = box13172_15_gram54_run32 := by decide +kernel

private def box13172_15_gram54_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram54_run32.bind (run row13172Orientation.signs 32 0xa296a08642b5728582a3a873874382438043704390628490a9804270a940324086b9b296a296a0867285b9a482a37483a87387439243824390438043704390628490a9804270))).map Grid.toRows)
private def box13172_15_gram54_run64 : Option (Grid 12) := box13172_15_gram54_run64Rows.map Grid.ofRows
private theorem box13172_15_gram54_run64_eq : (box13172_15_gram54_run32.bind (run row13172Orientation.signs 32 0xa296a08642b5728582a3a873874382438043704390628490a9804270a940324086b9b296a296a0867285b9a482a37483a87387439243824390438043704390628490a9804270)) = box13172_15_gram54_run64 := by decide +kernel

private def box13172_15_gram54_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram54_run64.bind (run row13172Orientation.signs 3 0xa296a08642b5))).map Grid.toRows)
private def box13172_15_gram54_run96 : Option (Grid 12) := box13172_15_gram54_run96Rows.map Grid.ofRows
private theorem box13172_15_gram54_run96_eq : (box13172_15_gram54_run64.bind (run row13172Orientation.signs 3 0xa296a08642b5)) = box13172_15_gram54_run96 := by decide +kernel

private theorem box13172_15_gram54_run : box13172_15_gram53_left.bind (run row13172Orientation.signs 99 0xa296a08642b5728582a3a873874382438043704390628490a9804270a940324086b9b296a296a0867285b9a482a37483a87387439243824390438043704390628490a9804270a940a296a0867285938482a3a873874392438243904380438490a980a940a296a086938480438490a98080438490804390628490a940924380439062324042b5845392433240b29642b5537454b39243324053a860a8b29642b5924332a0b296a296a5744253924332a04270a0b4537454b374a38473b043a043904370434031) = box13172_15_gram54_run96 :=
  run_from_eq row13172Orientation.signs 32 67 0xa296a08642b5728582a3a873874382438043704390628490a9804270a940324086b9b296a296a0867285b9a482a37483a87387439243824390438043704390628490a9804270a940a296a0867285938482a3a873874392438243904380438490a980a940a296a086938480438490a98080438490804390628490a940924380439062324042b5845392433240b29642b5537454b39243324053a860a8b29642b5924332a0b296a296a5744253924332a04270a0b4537454b374a38473b043a043904370434031 box13172_15_gram54_run0_eq (run_from_eq row13172Orientation.signs 32 35 0xa296a08642b5728582a3a873874382438043704390628490a9804270a940324086b9b296a296a0867285b9a482a37483a87387439243824390438043704390628490a9804270a940a296a0867285938482a3a873874392438243904380438490a980a940a296a086938480438490a98080438490804390628490a940924380439062324042b5 box13172_15_gram54_run32_eq (run_from_eq row13172Orientation.signs 32 3 0xa296a08642b5728582a3a873874382438043704390628490a9804270a940324086b9b296a296a0867285b9a482a37483a87387439243824390438043704390628490a9804270 box13172_15_gram54_run64_eq (box13172_15_gram54_run96_eq)))

private def box13172_15_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram54_run96 0 0 3 10 (-117014217573298) false).map Grid.toRows)
private def box13172_15_gram54_left : Option (Grid 12) := box13172_15_gram54_leftRows.map Grid.ofRows
private theorem box13172_15_gram54_left_eq : splitChild? row13172Orientation.signs box13172_15_gram54_run96 0 0 3 10 (-117014217573298) false = box13172_15_gram54_left := by decide +kernel

private def box13172_15_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram54_run96 0 0 3 10 (-117014217573298) true).map Grid.toRows)
private def box13172_15_gram54_right : Option (Grid 12) := box13172_15_gram54_rightRows.map Grid.ofRows
private theorem box13172_15_gram54_right_eq : splitChild? row13172Orientation.signs box13172_15_gram54_run96 0 0 3 10 (-117014217573298) true = box13172_15_gram54_right := by decide +kernel

private def box13172_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram54_left.bind (run row13172Orientation.signs 14 0x312032a721a77285827582a372a3a1837183a8738743814384903240))).map Grid.toRows)
private def box13172_15_gram55_run0 : Option (Grid 12) := box13172_15_gram55_run0Rows.map Grid.ofRows
private theorem box13172_15_gram55_run0_eq : (box13172_15_gram54_left.bind (run row13172Orientation.signs 14 0x312032a721a77285827582a372a3a1837183a8738743814384903240)) = box13172_15_gram55_run0 := by decide +kernel

private theorem box13172_15_gram55_run : box13172_15_gram54_left.bind (run row13172Orientation.signs 14 0x312032a721a77285827582a372a3a1837183a8738743814384903240) = box13172_15_gram55_run0 :=
  box13172_15_gram55_run0_eq

def box13172_15_gram55 : Tree 12 := .close 14 0x312032a721a77285827582a372a3a1837183a8738743814384903240
private theorem box13172_15_gram55_checked : box13172_15_gram55.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram54_left = true :=
  Tree.checkToFrom_close_eq box13172_15_gram55_run (by decide +kernel)

private def box13172_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram54_right.bind (run row13172Orientation.signs 18 0x312032a721a7a2967285827582a372a3a1837183a87387438243814384904270a9403240))).map Grid.toRows)
private def box13172_15_gram56_run0 : Option (Grid 12) := box13172_15_gram56_run0Rows.map Grid.ofRows
private theorem box13172_15_gram56_run0_eq : (box13172_15_gram54_right.bind (run row13172Orientation.signs 18 0x312032a721a7a2967285827582a372a3a1837183a87387438243814384904270a9403240)) = box13172_15_gram56_run0 := by decide +kernel

private theorem box13172_15_gram56_run : box13172_15_gram54_right.bind (run row13172Orientation.signs 18 0x312032a721a7a2967285827582a372a3a1837183a87387438243814384904270a9403240) = box13172_15_gram56_run0 :=
  box13172_15_gram56_run0_eq

def box13172_15_gram56 : Tree 12 := .close 18 0x312032a721a7a2967285827582a372a3a1837183a87387438243814384904270a9403240
private theorem box13172_15_gram56_checked : box13172_15_gram56.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram54_right = true :=
  Tree.checkToFrom_close_eq box13172_15_gram56_run (by decide +kernel)

def box13172_15_gram54 : Tree 12 := .split 99 0xa296a08642b5728582a3a873874382438043704390628490a9804270a940324086b9b296a296a0867285b9a482a37483a87387439243824390438043704390628490a9804270a940a296a0867285938482a3a873874392438243904380438490a980a940a296a086938480438490a98080438490804390628490a940924380439062324042b5845392433240b29642b5537454b39243324053a860a8b29642b5924332a0b296a296a5744253924332a04270a0b4537454b374a38473b043a043904370434031 3 10 (-117014217573298) box13172_15_gram55 box13172_15_gram56
private theorem box13172_15_gram54_checked : box13172_15_gram54.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram53_left = true :=
  Tree.checkToFrom_split_eq box13172_15_gram54_run box13172_15_gram54_left_eq box13172_15_gram54_right_eq box13172_15_gram55_checked box13172_15_gram56_checked

private def box13172_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram53_right.bind (run row13172Orientation.signs 32 0x312032a721a7a2967285827582a372a37183a87387438243814342318490a980a9403240213090a6a296a086728582a342a3a87387438243804342318490a980a94032402130a296a08642a3a87387438043906242318490a980a9403240213090a6a296a0869243804342318490a980a94032402130a08642b580434231849032402130b29642b59243804332a08490427090a6b296a296429664a3a943924390438043704363a032a0427093b860a88475a0b4b3a454b374a384734253a143b043a04370434031))).map Grid.toRows)
private def box13172_15_gram57_run0 : Option (Grid 12) := box13172_15_gram57_run0Rows.map Grid.ofRows
private theorem box13172_15_gram57_run0_eq : (box13172_15_gram53_right.bind (run row13172Orientation.signs 32 0x312032a721a7a2967285827582a372a37183a87387438243814342318490a980a9403240213090a6a296a086728582a342a3a87387438243804342318490a980a94032402130a296a08642a3a87387438043906242318490a980a9403240213090a6a296a0869243804342318490a980a94032402130a08642b580434231849032402130b29642b59243804332a08490427090a6b296a296429664a3a943924390438043704363a032a0427093b860a88475a0b4b3a454b374a384734253a143b043a04370434031)) = box13172_15_gram57_run0 := by decide +kernel

private def box13172_15_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram57_run0.bind (run row13172Orientation.signs 32 0x312032a721a7a2967285827582a372a37183a87387438243814342318490a980a9403240213090a6a296a086728582a342a3a87387438243804342318490a980a94032402130a296a08642a3a87387438043906242318490a980a9403240213090a6a296a0869243804342318490a980a94032402130a08642b580434231849032402130b29642b5))).map Grid.toRows)
private def box13172_15_gram57_run32 : Option (Grid 12) := box13172_15_gram57_run32Rows.map Grid.ofRows
private theorem box13172_15_gram57_run32_eq : (box13172_15_gram57_run0.bind (run row13172Orientation.signs 32 0x312032a721a7a2967285827582a372a37183a87387438243814342318490a980a9403240213090a6a296a086728582a342a3a87387438243804342318490a980a94032402130a296a08642a3a87387438043906242318490a980a9403240213090a6a296a0869243804342318490a980a94032402130a08642b580434231849032402130b29642b5)) = box13172_15_gram57_run32 := by decide +kernel

private def box13172_15_gram57_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram57_run32.bind (run row13172Orientation.signs 32 0x312032a721a7a2967285827582a372a37183a87387438243814342318490a980a9403240213090a6a296a086728582a342a3a87387438243804342318490a980a94032402130a296))).map Grid.toRows)
private def box13172_15_gram57_run64 : Option (Grid 12) := box13172_15_gram57_run64Rows.map Grid.ofRows
private theorem box13172_15_gram57_run64_eq : (box13172_15_gram57_run32.bind (run row13172Orientation.signs 32 0x312032a721a7a2967285827582a372a37183a87387438243814342318490a980a9403240213090a6a296a086728582a342a3a87387438243804342318490a980a94032402130a296)) = box13172_15_gram57_run64 := by decide +kernel

private def box13172_15_gram57_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram57_run64.bind (run row13172Orientation.signs 4 0x312032a721a7a296))).map Grid.toRows)
private def box13172_15_gram57_run96 : Option (Grid 12) := box13172_15_gram57_run96Rows.map Grid.ofRows
private theorem box13172_15_gram57_run96_eq : (box13172_15_gram57_run64.bind (run row13172Orientation.signs 4 0x312032a721a7a296)) = box13172_15_gram57_run96 := by decide +kernel

private theorem box13172_15_gram57_run : box13172_15_gram53_right.bind (run row13172Orientation.signs 100 0x312032a721a7a2967285827582a372a37183a87387438243814342318490a980a9403240213090a6a296a086728582a342a3a87387438243804342318490a980a94032402130a296a08642a3a87387438043906242318490a980a9403240213090a6a296a0869243804342318490a980a94032402130a08642b580434231849032402130b29642b59243804332a08490427090a6b296a296429664a3a943924390438043704363a032a0427093b860a88475a0b4b3a454b374a384734253a143b043a04370434031) = box13172_15_gram57_run96 :=
  run_from_eq row13172Orientation.signs 32 68 0x312032a721a7a2967285827582a372a37183a87387438243814342318490a980a9403240213090a6a296a086728582a342a3a87387438243804342318490a980a94032402130a296a08642a3a87387438043906242318490a980a9403240213090a6a296a0869243804342318490a980a94032402130a08642b580434231849032402130b29642b59243804332a08490427090a6b296a296429664a3a943924390438043704363a032a0427093b860a88475a0b4b3a454b374a384734253a143b043a04370434031 box13172_15_gram57_run0_eq (run_from_eq row13172Orientation.signs 32 36 0x312032a721a7a2967285827582a372a37183a87387438243814342318490a980a9403240213090a6a296a086728582a342a3a87387438243804342318490a980a94032402130a296a08642a3a87387438043906242318490a980a9403240213090a6a296a0869243804342318490a980a94032402130a08642b580434231849032402130b29642b5 box13172_15_gram57_run32_eq (run_from_eq row13172Orientation.signs 32 4 0x312032a721a7a2967285827582a372a37183a87387438243814342318490a980a9403240213090a6a296a086728582a342a3a87387438243804342318490a980a94032402130a296 box13172_15_gram57_run64_eq (box13172_15_gram57_run96_eq)))

def box13172_15_gram57 : Tree 12 := .close 100 0x312032a721a7a2967285827582a372a37183a87387438243814342318490a980a9403240213090a6a296a086728582a342a3a87387438243804342318490a980a94032402130a296a08642a3a87387438043906242318490a980a9403240213090a6a296a0869243804342318490a980a94032402130a08642b580434231849032402130b29642b59243804332a08490427090a6b296a296429664a3a943924390438043704363a032a0427093b860a88475a0b4b3a454b374a384734253a143b043a04370434031
private theorem box13172_15_gram57_checked : box13172_15_gram57.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram53_right = true :=
  Tree.checkToFrom_close_eq box13172_15_gram57_run (by decide +kernel)

def box13172_15_gram53 : Tree 12 := .split 21 0x425353a8a574537454b3537474baa276a8b3b7a376a3a9b893b863b8b3a853a8b3a7a8b3b7a3a873a943 3 4 (83737402002632) box13172_15_gram54 box13172_15_gram57
private theorem box13172_15_gram53_checked : box13172_15_gram53.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram52_left = true :=
  Tree.checkToFrom_split_eq box13172_15_gram53_run box13172_15_gram53_left_eq box13172_15_gram53_right_eq box13172_15_gram54_checked box13172_15_gram57_checked

private def box13172_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram52_right.bind (run row13172Orientation.signs 17 0x53a8a574537454b3537474ba53a8a8b3b7a393b8b3a8b3a7a276a8b3b7a376a3a873))).map Grid.toRows)
private def box13172_15_gram58_run0 : Option (Grid 12) := box13172_15_gram58_run0Rows.map Grid.ofRows
private theorem box13172_15_gram58_run0_eq : (box13172_15_gram52_right.bind (run row13172Orientation.signs 17 0x53a8a574537454b3537474ba53a8a8b3b7a393b8b3a8b3a7a276a8b3b7a376a3a873)) = box13172_15_gram58_run0 := by decide +kernel

private theorem box13172_15_gram58_run : box13172_15_gram52_right.bind (run row13172Orientation.signs 17 0x53a8a574537454b3537474ba53a8a8b3b7a393b8b3a8b3a7a276a8b3b7a376a3a873) = box13172_15_gram58_run0 :=
  box13172_15_gram58_run0_eq

private def box13172_15_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram58_run0 0 0 3 4 (83737402002632) false).map Grid.toRows)
private def box13172_15_gram58_left : Option (Grid 12) := box13172_15_gram58_leftRows.map Grid.ofRows
private theorem box13172_15_gram58_left_eq : splitChild? row13172Orientation.signs box13172_15_gram58_run0 0 0 3 4 (83737402002632) false = box13172_15_gram58_left := by decide +kernel

private def box13172_15_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram58_run0 0 0 3 4 (83737402002632) true).map Grid.toRows)
private def box13172_15_gram58_right : Option (Grid 12) := box13172_15_gram58_rightRows.map Grid.ofRows
private theorem box13172_15_gram58_right_eq : splitChild? row13172Orientation.signs box13172_15_gram58_run0 0 0 3 4 (83737402002632) true = box13172_15_gram58_right := by decide +kernel

private def box13172_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram58_left.bind (run row13172Orientation.signs 32 0xa062a052a251217060a85198a2967285a5b451b4a0b4b1a491a450748254a5b395b354b374a370a38473b9439243a143914381437143b043a04380437043504382a04270324084ba74ba86b9a9b895b893b8b6a8b3a853a853a742b5a1b4a0b4a9b3a8b3a5b3b8a3b7a3b253b943b143b04342703270b3a470434031))).map Grid.toRows)
private def box13172_15_gram59_run0 : Option (Grid 12) := box13172_15_gram59_run0Rows.map Grid.ofRows
private theorem box13172_15_gram59_run0_eq : (box13172_15_gram58_left.bind (run row13172Orientation.signs 32 0xa062a052a251217060a85198a2967285a5b451b4a0b4b1a491a450748254a5b395b354b374a370a38473b9439243a143914381437143b043a04380437043504382a04270324084ba74ba86b9a9b895b893b8b6a8b3a853a853a742b5a1b4a0b4a9b3a8b3a5b3b8a3b7a3b253b943b143b04342703270b3a470434031)) = box13172_15_gram59_run0 := by decide +kernel

private def box13172_15_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram59_run0.bind (run row13172Orientation.signs 30 0xa062a052a251217060a85198a2967285a5b451b4a0b4b1a491a450748254a5b395b354b374a370a38473b9439243a143914381437143b043a0438043))).map Grid.toRows)
private def box13172_15_gram59_run32 : Option (Grid 12) := box13172_15_gram59_run32Rows.map Grid.ofRows
private theorem box13172_15_gram59_run32_eq : (box13172_15_gram59_run0.bind (run row13172Orientation.signs 30 0xa062a052a251217060a85198a2967285a5b451b4a0b4b1a491a450748254a5b395b354b374a370a38473b9439243a143914381437143b043a0438043)) = box13172_15_gram59_run32 := by decide +kernel

private theorem box13172_15_gram59_run : box13172_15_gram58_left.bind (run row13172Orientation.signs 62 0xa062a052a251217060a85198a2967285a5b451b4a0b4b1a491a450748254a5b395b354b374a370a38473b9439243a143914381437143b043a04380437043504382a04270324084ba74ba86b9a9b895b893b8b6a8b3a853a853a742b5a1b4a0b4a9b3a8b3a5b3b8a3b7a3b253b943b143b04342703270b3a470434031) = box13172_15_gram59_run32 :=
  run_from_eq row13172Orientation.signs 32 30 0xa062a052a251217060a85198a2967285a5b451b4a0b4b1a491a450748254a5b395b354b374a370a38473b9439243a143914381437143b043a04380437043504382a04270324084ba74ba86b9a9b895b893b8b6a8b3a853a853a742b5a1b4a0b4a9b3a8b3a5b3b8a3b7a3b253b943b143b04342703270b3a470434031 box13172_15_gram59_run0_eq (box13172_15_gram59_run32_eq)

def box13172_15_gram59 : Tree 12 := .close 62 0xa062a052a251217060a85198a2967285a5b451b4a0b4b1a491a450748254a5b395b354b374a370a38473b9439243a143914381437143b043a04380437043504382a04270324084ba74ba86b9a9b895b893b8b6a8b3a853a853a742b5a1b4a0b4a9b3a8b3a5b3b8a3b7a3b253b943b143b04342703270b3a470434031
private theorem box13172_15_gram59_checked : box13172_15_gram59.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram58_left = true :=
  Tree.checkToFrom_close_eq box13172_15_gram59_run (by decide +kernel)

private def box13172_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram58_right.bind (run row13172Orientation.signs 32 0x92438043906242318490324021309243804390624231849032402130924380439062423184903240213042b59243906242313240213060a8b29642b5924380433240b29642b5847592433240b29642b592433240b29642b5924332a0b296a29642b5924332a0b296a2964253924332a053a8a296a574537454b34253924332a04270a9b853a8a0b4a574537454b374a384734253a943b043a043904370434031))).map Grid.toRows)
private def box13172_15_gram60_run0 : Option (Grid 12) := box13172_15_gram60_run0Rows.map Grid.ofRows
private theorem box13172_15_gram60_run0_eq : (box13172_15_gram58_right.bind (run row13172Orientation.signs 32 0x92438043906242318490324021309243804390624231849032402130924380439062423184903240213042b59243906242313240213060a8b29642b5924380433240b29642b5847592433240b29642b592433240b29642b5924332a0b296a29642b5924332a0b296a2964253924332a053a8a296a574537454b34253924332a04270a9b853a8a0b4a574537454b374a384734253a943b043a043904370434031)) = box13172_15_gram60_run0 := by decide +kernel

private def box13172_15_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram60_run0.bind (run row13172Orientation.signs 32 0x92438043906242318490324021309243804390624231849032402130924380439062423184903240213042b59243906242313240213060a8b29642b5924380433240b29642b5847592433240b29642b592433240b29642b5924332a0b296a296))).map Grid.toRows)
private def box13172_15_gram60_run32 : Option (Grid 12) := box13172_15_gram60_run32Rows.map Grid.ofRows
private theorem box13172_15_gram60_run32_eq : (box13172_15_gram60_run0.bind (run row13172Orientation.signs 32 0x92438043906242318490324021309243804390624231849032402130924380439062423184903240213042b59243906242313240213060a8b29642b5924380433240b29642b5847592433240b29642b592433240b29642b5924332a0b296a296)) = box13172_15_gram60_run32 := by decide +kernel

private def box13172_15_gram60_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram60_run32.bind (run row13172Orientation.signs 16 0x9243804390624231849032402130924380439062423184903240213092438043))).map Grid.toRows)
private def box13172_15_gram60_run64 : Option (Grid 12) := box13172_15_gram60_run64Rows.map Grid.ofRows
private theorem box13172_15_gram60_run64_eq : (box13172_15_gram60_run32.bind (run row13172Orientation.signs 16 0x9243804390624231849032402130924380439062423184903240213092438043)) = box13172_15_gram60_run64 := by decide +kernel

private theorem box13172_15_gram60_run : box13172_15_gram58_right.bind (run row13172Orientation.signs 80 0x92438043906242318490324021309243804390624231849032402130924380439062423184903240213042b59243906242313240213060a8b29642b5924380433240b29642b5847592433240b29642b592433240b29642b5924332a0b296a29642b5924332a0b296a2964253924332a053a8a296a574537454b34253924332a04270a9b853a8a0b4a574537454b374a384734253a943b043a043904370434031) = box13172_15_gram60_run64 :=
  run_from_eq row13172Orientation.signs 32 48 0x92438043906242318490324021309243804390624231849032402130924380439062423184903240213042b59243906242313240213060a8b29642b5924380433240b29642b5847592433240b29642b592433240b29642b5924332a0b296a29642b5924332a0b296a2964253924332a053a8a296a574537454b34253924332a04270a9b853a8a0b4a574537454b374a384734253a943b043a043904370434031 box13172_15_gram60_run0_eq (run_from_eq row13172Orientation.signs 32 16 0x92438043906242318490324021309243804390624231849032402130924380439062423184903240213042b59243906242313240213060a8b29642b5924380433240b29642b5847592433240b29642b592433240b29642b5924332a0b296a296 box13172_15_gram60_run32_eq (box13172_15_gram60_run64_eq))

private def box13172_15_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram60_run64 0 0 3 10 (-112004237028642) false).map Grid.toRows)
private def box13172_15_gram60_left : Option (Grid 12) := box13172_15_gram60_leftRows.map Grid.ofRows
private theorem box13172_15_gram60_left_eq : splitChild? row13172Orientation.signs box13172_15_gram60_run64 0 0 3 10 (-112004237028642) false = box13172_15_gram60_left := by decide +kernel

private def box13172_15_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram60_run64 0 0 3 10 (-112004237028642) true).map Grid.toRows)
private def box13172_15_gram60_right : Option (Grid 12) := box13172_15_gram60_rightRows.map Grid.ofRows
private theorem box13172_15_gram60_right_eq : splitChild? row13172Orientation.signs box13172_15_gram60_run64 0 0 3 10 (-112004237028642) true = box13172_15_gram60_right := by decide +kernel

private def box13172_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram60_left.bind (run row13172Orientation.signs 32 0x312032a721a7a2967285827582a372a37183a87387439243814382a08490a980a940324093b8a296a08642b5728582a3a873874380439062423182a08490a980a940213086b9b296a296a086b9a4a8738743924390438043906242318490a980a9403240213093b8b3a8a086a87387439243a043804390624231849032402130))).map Grid.toRows)
private def box13172_15_gram61_run0 : Option (Grid 12) := box13172_15_gram61_run0Rows.map Grid.ofRows
private theorem box13172_15_gram61_run0_eq : (box13172_15_gram60_left.bind (run row13172Orientation.signs 32 0x312032a721a7a2967285827582a372a37183a87387439243814382a08490a980a940324093b8a296a08642b5728582a3a873874380439062423182a08490a980a940213086b9b296a296a086b9a4a8738743924390438043906242318490a980a9403240213093b8b3a8a086a87387439243a043804390624231849032402130)) = box13172_15_gram61_run0 := by decide +kernel

private def box13172_15_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram61_run0.bind (run row13172Orientation.signs 32 0x312032a721a7a2967285827582a372a37183a87387439243814382a08490a980a940324093b8a296a08642b5728582a3a873874380439062423182a08490a980))).map Grid.toRows)
private def box13172_15_gram61_run32 : Option (Grid 12) := box13172_15_gram61_run32Rows.map Grid.ofRows
private theorem box13172_15_gram61_run32_eq : (box13172_15_gram61_run0.bind (run row13172Orientation.signs 32 0x312032a721a7a2967285827582a372a37183a87387439243814382a08490a980a940324093b8a296a08642b5728582a3a873874380439062423182a08490a980)) = box13172_15_gram61_run32 := by decide +kernel

private theorem box13172_15_gram61_run : box13172_15_gram60_left.bind (run row13172Orientation.signs 64 0x312032a721a7a2967285827582a372a37183a87387439243814382a08490a980a940324093b8a296a08642b5728582a3a873874380439062423182a08490a980a940213086b9b296a296a086b9a4a8738743924390438043906242318490a980a9403240213093b8b3a8a086a87387439243a043804390624231849032402130) = box13172_15_gram61_run32 :=
  run_from_eq row13172Orientation.signs 32 32 0x312032a721a7a2967285827582a372a37183a87387439243814382a08490a980a940324093b8a296a08642b5728582a3a873874380439062423182a08490a980a940213086b9b296a296a086b9a4a8738743924390438043906242318490a980a9403240213093b8b3a8a086a87387439243a043804390624231849032402130 box13172_15_gram61_run0_eq (box13172_15_gram61_run32_eq)

def box13172_15_gram61 : Tree 12 := .close 64 0x312032a721a7a2967285827582a372a37183a87387439243814382a08490a980a940324093b8a296a08642b5728582a3a873874380439062423182a08490a980a940213086b9b296a296a086b9a4a8738743924390438043906242318490a980a9403240213093b8b3a8a086a87387439243a043804390624231849032402130
private theorem box13172_15_gram61_checked : box13172_15_gram61.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram60_left = true :=
  Tree.checkToFrom_close_eq box13172_15_gram61_run (by decide +kernel)

private def box13172_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram60_right.bind (run row13172Orientation.signs 32 0x312032a721a7a2967285827582a372a37183874392438143423182a08490a980a940a8403240213093b8a296a08642b57285b9a482a39243904380439062423182a08490a980a9403240213086b9b296a296a08642b5b9a49384a873874392439043804342318490a980a9403240213086b9b296a086b9a4938480438490a980a940a086a8738743804390628490))).map Grid.toRows)
private def box13172_15_gram62_run0 : Option (Grid 12) := box13172_15_gram62_run0Rows.map Grid.ofRows
private theorem box13172_15_gram62_run0_eq : (box13172_15_gram60_right.bind (run row13172Orientation.signs 32 0x312032a721a7a2967285827582a372a37183874392438143423182a08490a980a940a8403240213093b8a296a08642b57285b9a482a39243904380439062423182a08490a980a9403240213086b9b296a296a08642b5b9a49384a873874392439043804342318490a980a9403240213086b9b296a086b9a4938480438490a980a940a086a8738743804390628490)) = box13172_15_gram62_run0 := by decide +kernel

private def box13172_15_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram62_run0.bind (run row13172Orientation.signs 32 0x312032a721a7a2967285827582a372a37183874392438143423182a08490a980a940a8403240213093b8a296a08642b57285b9a482a39243904380439062423182a08490a980a9403240213086b9))).map Grid.toRows)
private def box13172_15_gram62_run32 : Option (Grid 12) := box13172_15_gram62_run32Rows.map Grid.ofRows
private theorem box13172_15_gram62_run32_eq : (box13172_15_gram62_run0.bind (run row13172Orientation.signs 32 0x312032a721a7a2967285827582a372a37183874392438143423182a08490a980a940a8403240213093b8a296a08642b57285b9a482a39243904380439062423182a08490a980a9403240213086b9)) = box13172_15_gram62_run32 := by decide +kernel

private def box13172_15_gram62_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram62_run32.bind (run row13172Orientation.signs 7 0x312032a721a7a2967285827582a3))).map Grid.toRows)
private def box13172_15_gram62_run64 : Option (Grid 12) := box13172_15_gram62_run64Rows.map Grid.ofRows
private theorem box13172_15_gram62_run64_eq : (box13172_15_gram62_run32.bind (run row13172Orientation.signs 7 0x312032a721a7a2967285827582a3)) = box13172_15_gram62_run64 := by decide +kernel

private theorem box13172_15_gram62_run : box13172_15_gram60_right.bind (run row13172Orientation.signs 71 0x312032a721a7a2967285827582a372a37183874392438143423182a08490a980a940a8403240213093b8a296a08642b57285b9a482a39243904380439062423182a08490a980a9403240213086b9b296a296a08642b5b9a49384a873874392439043804342318490a980a9403240213086b9b296a086b9a4938480438490a980a940a086a8738743804390628490) = box13172_15_gram62_run64 :=
  run_from_eq row13172Orientation.signs 32 39 0x312032a721a7a2967285827582a372a37183874392438143423182a08490a980a940a8403240213093b8a296a08642b57285b9a482a39243904380439062423182a08490a980a9403240213086b9b296a296a08642b5b9a49384a873874392439043804342318490a980a9403240213086b9b296a086b9a4938480438490a980a940a086a8738743804390628490 box13172_15_gram62_run0_eq (run_from_eq row13172Orientation.signs 32 7 0x312032a721a7a2967285827582a372a37183874392438143423182a08490a980a940a8403240213093b8a296a08642b57285b9a482a39243904380439062423182a08490a980a9403240213086b9 box13172_15_gram62_run32_eq (box13172_15_gram62_run64_eq))

def box13172_15_gram62 : Tree 12 := .close 71 0x312032a721a7a2967285827582a372a37183874392438143423182a08490a980a940a8403240213093b8a296a08642b57285b9a482a39243904380439062423182a08490a980a9403240213086b9b296a296a08642b5b9a49384a873874392439043804342318490a980a9403240213086b9b296a086b9a4938480438490a980a940a086a8738743804390628490
private theorem box13172_15_gram62_checked : box13172_15_gram62.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram60_right = true :=
  Tree.checkToFrom_close_eq box13172_15_gram62_run (by decide +kernel)

def box13172_15_gram60 : Tree 12 := .split 80 0x92438043906242318490324021309243804390624231849032402130924380439062423184903240213042b59243906242313240213060a8b29642b5924380433240b29642b5847592433240b29642b592433240b29642b5924332a0b296a29642b5924332a0b296a2964253924332a053a8a296a574537454b34253924332a04270a9b853a8a0b4a574537454b374a384734253a943b043a043904370434031 3 10 (-112004237028642) box13172_15_gram61 box13172_15_gram62
private theorem box13172_15_gram60_checked : box13172_15_gram60.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram58_right = true :=
  Tree.checkToFrom_split_eq box13172_15_gram60_run box13172_15_gram60_left_eq box13172_15_gram60_right_eq box13172_15_gram61_checked box13172_15_gram62_checked

def box13172_15_gram58 : Tree 12 := .split 17 0x53a8a574537454b3537474ba53a8a8b3b7a393b8b3a8b3a7a276a8b3b7a376a3a873 3 4 (83737402002632) box13172_15_gram59 box13172_15_gram60
private theorem box13172_15_gram58_checked : box13172_15_gram58.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram52_right = true :=
  Tree.checkToFrom_split_eq box13172_15_gram58_run box13172_15_gram58_left_eq box13172_15_gram58_right_eq box13172_15_gram59_checked box13172_15_gram60_checked

def box13172_15_gram52 : Tree 12 := .split 12 0x548053a7a57450748043548084b3b783847350434031b140 3 10 (-114509227300970) box13172_15_gram53 box13172_15_gram58
private theorem box13172_15_gram52_checked : box13172_15_gram52.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram48_right = true :=
  Tree.checkToFrom_split_eq box13172_15_gram52_run box13172_15_gram52_left_eq box13172_15_gram52_right_eq box13172_15_gram53_checked box13172_15_gram58_checked

def box13172_15_gram48 : Tree 12 := .split 43 0xb3a8b3a753a7a574a8b3b783b3a787a3b78386b9a8b386b387a3548063b993b890b8b3a7a8b3b783b043b3a8b3a7a8b3b783a873b3a8b3a787a3b740a8b3b043b3a8b0a8b3a7a8b3b740b3a7b043b3a8a8b3a873a073 3 4 (78840944725448) box13172_15_gram49 box13172_15_gram52
theorem box13172_15_gram48_checked : box13172_15_gram48.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram34_right = true :=
  Tree.checkToFrom_split_eq box13172_15_gram48_run box13172_15_gram48_left_eq box13172_15_gram48_right_eq box13172_15_gram49_checked box13172_15_gram52_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
