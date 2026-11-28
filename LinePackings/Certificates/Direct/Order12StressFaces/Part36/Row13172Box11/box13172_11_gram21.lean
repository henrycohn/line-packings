module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box11.Bounds

/-! # Gram checks for row 13172 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box13172_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_11_gram15_right.bind (run row13172Orientation.signs 1 0x4031))).map Grid.toRows)
private def box13172_11_gram21_run0 : Option (Grid 12) := box13172_11_gram21_run0Rows.map Grid.ofRows
private theorem box13172_11_gram21_run0_eq : (box13172_11_gram15_right.bind (run row13172Orientation.signs 1 0x4031)) = box13172_11_gram21_run0 := by decide +kernel

private theorem box13172_11_gram21_run : box13172_11_gram15_right.bind (run row13172Orientation.signs 1 0x4031) = box13172_11_gram21_run0 :=
  box13172_11_gram21_run0_eq

private def box13172_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_11_gram21_run0 0 0 3 10 (-81733044905105) false).map Grid.toRows)
private def box13172_11_gram21_left : Option (Grid 12) := box13172_11_gram21_leftRows.map Grid.ofRows
private theorem box13172_11_gram21_left_eq : splitChild? row13172Orientation.signs box13172_11_gram21_run0 0 0 3 10 (-81733044905105) false = box13172_11_gram21_left := by decide +kernel

private def box13172_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_11_gram21_run0 0 0 3 10 (-81733044905105) true).map Grid.toRows)
private def box13172_11_gram21_right : Option (Grid 12) := box13172_11_gram21_rightRows.map Grid.ofRows
private theorem box13172_11_gram21_right_eq : splitChild? row13172Orientation.signs box13172_11_gram21_run0 0 0 3 10 (-81733044905105) true = box13172_11_gram21_right := by decide +kernel

private def box13172_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_11_gram21_left.bind (run row13172Orientation.signs 3 0x427121303270))).map Grid.toRows)
private def box13172_11_gram22_run0 : Option (Grid 12) := box13172_11_gram22_run0Rows.map Grid.ofRows
private theorem box13172_11_gram22_run0_eq : (box13172_11_gram21_left.bind (run row13172Orientation.signs 3 0x427121303270)) = box13172_11_gram22_run0 := by decide +kernel

private theorem box13172_11_gram22_run : box13172_11_gram21_left.bind (run row13172Orientation.signs 3 0x427121303270) = box13172_11_gram22_run0 :=
  box13172_11_gram22_run0_eq

private def box13172_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_11_gram22_run0 0 0 3 4 (88946181465623) false).map Grid.toRows)
private def box13172_11_gram22_left : Option (Grid 12) := box13172_11_gram22_leftRows.map Grid.ofRows
private theorem box13172_11_gram22_left_eq : splitChild? row13172Orientation.signs box13172_11_gram22_run0 0 0 3 4 (88946181465623) false = box13172_11_gram22_left := by decide +kernel

private def box13172_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_11_gram22_run0 0 0 3 4 (88946181465623) true).map Grid.toRows)
private def box13172_11_gram22_right : Option (Grid 12) := box13172_11_gram22_rightRows.map Grid.ofRows
private theorem box13172_11_gram22_right_eq : splitChild? row13172Orientation.signs box13172_11_gram22_run0 0 0 3 4 (88946181465623) true = box13172_11_gram22_right := by decide +kernel

private def box13172_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_11_gram22_left.bind (run row13172Orientation.signs 32 0x609490626094906232406420a29642b5b2969243324042b5b29692439043324042b590318170b29692439143b7413240b14093b893b642b563b860b8b3a7b296928682548473b043b741b34184704270b7408740b1407043b041a0414031))).map Grid.toRows)
private def box13172_11_gram23_run0 : Option (Grid 12) := box13172_11_gram23_run0Rows.map Grid.ofRows
private theorem box13172_11_gram23_run0_eq : (box13172_11_gram22_left.bind (run row13172Orientation.signs 32 0x609490626094906232406420a29642b5b2969243324042b5b29692439043324042b590318170b29692439143b7413240b14093b893b642b563b860b8b3a7b296928682548473b043b741b34184704270b7408740b1407043b041a0414031)) = box13172_11_gram23_run0 := by decide +kernel

private def box13172_11_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_11_gram23_run0.bind (run row13172Orientation.signs 15 0x609490626094906232406420a29642b5b2969243324042b5b29692439043))).map Grid.toRows)
private def box13172_11_gram23_run32 : Option (Grid 12) := box13172_11_gram23_run32Rows.map Grid.ofRows
private theorem box13172_11_gram23_run32_eq : (box13172_11_gram23_run0.bind (run row13172Orientation.signs 15 0x609490626094906232406420a29642b5b2969243324042b5b29692439043)) = box13172_11_gram23_run32 := by decide +kernel

private theorem box13172_11_gram23_run : box13172_11_gram22_left.bind (run row13172Orientation.signs 47 0x609490626094906232406420a29642b5b2969243324042b5b29692439043324042b590318170b29692439143b7413240b14093b893b642b563b860b8b3a7b296928682548473b043b741b34184704270b7408740b1407043b041a0414031) = box13172_11_gram23_run32 :=
  run_from_eq row13172Orientation.signs 32 15 0x609490626094906232406420a29642b5b2969243324042b5b29692439043324042b590318170b29692439143b7413240b14093b893b642b563b860b8b3a7b296928682548473b043b741b34184704270b7408740b1407043b041a0414031 box13172_11_gram23_run0_eq (box13172_11_gram23_run32_eq)

private def box13172_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_11_gram23_run32 0 0 3 10 (-102814389757872) false).map Grid.toRows)
private def box13172_11_gram23_left : Option (Grid 12) := box13172_11_gram23_leftRows.map Grid.ofRows
private theorem box13172_11_gram23_left_eq : splitChild? row13172Orientation.signs box13172_11_gram23_run32 0 0 3 10 (-102814389757872) false = box13172_11_gram23_left := by decide +kernel

private def box13172_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_11_gram23_run32 0 0 3 10 (-102814389757872) true).map Grid.toRows)
private def box13172_11_gram23_right : Option (Grid 12) := box13172_11_gram23_rightRows.map Grid.ofRows
private theorem box13172_11_gram23_right_eq : splitChild? row13172Orientation.signs box13172_11_gram23_run32 0 0 3 10 (-102814389757872) true = box13172_11_gram23_right := by decide +kernel

private def box13172_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_11_gram23_left.bind (run row13172Orientation.signs 32 0xa086537454b3748390438043704390628490427093b8537454b374839243804370439062b341849093b860a8b1a7a0b4537474837183a873874392438143b043804390626132b3418490548093b8b3a7b1a7b78371839243814380439062b341849093b853a7b1a7a5745074b783718387439243814380439062b34184905480817093b8b3a7b1a7b78371838473874392438143804350439062b3418490b14093b850749243b04390439062b341b14093b8b3a760949243b0439062b741b341b14093b8b3a760949243b0439043b741b3415480b14093b8b3a7b043b741b341b140b04390626420b3a760949062a0316420))).map Grid.toRows)
private def box13172_11_gram24_run0 : Option (Grid 12) := box13172_11_gram24_run0Rows.map Grid.ofRows
private theorem box13172_11_gram24_run0_eq : (box13172_11_gram23_left.bind (run row13172Orientation.signs 32 0xa086537454b3748390438043704390628490427093b8537454b374839243804370439062b341849093b860a8b1a7a0b4537474837183a873874392438143b043804390626132b3418490548093b8b3a7b1a7b78371839243814380439062b341849093b853a7b1a7a5745074b783718387439243814380439062b34184905480817093b8b3a7b1a7b78371838473874392438143804350439062b3418490b14093b850749243b04390439062b341b14093b8b3a760949243b0439062b741b341b14093b8b3a760949243b0439043b741b3415480b14093b8b3a7b043b741b341b140b04390626420b3a760949062a0316420)) = box13172_11_gram24_run0 := by decide +kernel

private def box13172_11_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_11_gram24_run0.bind (run row13172Orientation.signs 32 0xa086537454b3748390438043704390628490427093b8537454b374839243804370439062b341849093b860a8b1a7a0b4537474837183a873874392438143b043804390626132b3418490548093b8b3a7b1a7b78371839243814380439062b341849093b853a7b1a7a5745074b783718387439243814380439062b34184905480817093b8b3a7b1a7b78371838473874392438143804350439062b3418490b14093b850749243b04390439062b341b14093b8))).map Grid.toRows)
private def box13172_11_gram24_run32 : Option (Grid 12) := box13172_11_gram24_run32Rows.map Grid.ofRows
private theorem box13172_11_gram24_run32_eq : (box13172_11_gram24_run0.bind (run row13172Orientation.signs 32 0xa086537454b3748390438043704390628490427093b8537454b374839243804370439062b341849093b860a8b1a7a0b4537474837183a873874392438143b043804390626132b3418490548093b8b3a7b1a7b78371839243814380439062b341849093b853a7b1a7a5745074b783718387439243814380439062b34184905480817093b8b3a7b1a7b78371838473874392438143804350439062b3418490b14093b850749243b04390439062b341b14093b8)) = box13172_11_gram24_run32 := by decide +kernel

private def box13172_11_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_11_gram24_run32.bind (run row13172Orientation.signs 32 0xa086537454b3748390438043704390628490427093b8537454b374839243804370439062b341849093b860a8b1a7a0b4537474837183a873874392438143b043804390626132b3418490548093b8b3a7b1a7b78371839243814380439062b341849093b853a7b1a7a5745074b78371838743))).map Grid.toRows)
private def box13172_11_gram24_run64 : Option (Grid 12) := box13172_11_gram24_run64Rows.map Grid.ofRows
private theorem box13172_11_gram24_run64_eq : (box13172_11_gram24_run32.bind (run row13172Orientation.signs 32 0xa086537454b3748390438043704390628490427093b8537454b374839243804370439062b341849093b860a8b1a7a0b4537474837183a873874392438143b043804390626132b3418490548093b8b3a7b1a7b78371839243814380439062b341849093b853a7b1a7a5745074b78371838743)) = box13172_11_gram24_run64 := by decide +kernel

private def box13172_11_gram24_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_11_gram24_run64.bind (run row13172Orientation.signs 25 0xa086537454b3748390438043704390628490427093b8537454b374839243804370439062b341849093b860a8b1a7a0b45374))).map Grid.toRows)
private def box13172_11_gram24_run96 : Option (Grid 12) := box13172_11_gram24_run96Rows.map Grid.ofRows
private theorem box13172_11_gram24_run96_eq : (box13172_11_gram24_run64.bind (run row13172Orientation.signs 25 0xa086537454b3748390438043704390628490427093b8537454b374839243804370439062b341849093b860a8b1a7a0b45374)) = box13172_11_gram24_run96 := by decide +kernel

private theorem box13172_11_gram24_run : box13172_11_gram23_left.bind (run row13172Orientation.signs 121 0xa086537454b3748390438043704390628490427093b8537454b374839243804370439062b341849093b860a8b1a7a0b4537474837183a873874392438143b043804390626132b3418490548093b8b3a7b1a7b78371839243814380439062b341849093b853a7b1a7a5745074b783718387439243814380439062b34184905480817093b8b3a7b1a7b78371838473874392438143804350439062b3418490b14093b850749243b04390439062b341b14093b8b3a760949243b0439062b741b341b14093b8b3a760949243b0439043b741b3415480b14093b8b3a7b043b741b341b140b04390626420b3a760949062a0316420) = box13172_11_gram24_run96 :=
  run_from_eq row13172Orientation.signs 32 89 0xa086537454b3748390438043704390628490427093b8537454b374839243804370439062b341849093b860a8b1a7a0b4537474837183a873874392438143b043804390626132b3418490548093b8b3a7b1a7b78371839243814380439062b341849093b853a7b1a7a5745074b783718387439243814380439062b34184905480817093b8b3a7b1a7b78371838473874392438143804350439062b3418490b14093b850749243b04390439062b341b14093b8b3a760949243b0439062b741b341b14093b8b3a760949243b0439043b741b3415480b14093b8b3a7b043b741b341b140b04390626420b3a760949062a0316420 box13172_11_gram24_run0_eq (run_from_eq row13172Orientation.signs 32 57 0xa086537454b3748390438043704390628490427093b8537454b374839243804370439062b341849093b860a8b1a7a0b4537474837183a873874392438143b043804390626132b3418490548093b8b3a7b1a7b78371839243814380439062b341849093b853a7b1a7a5745074b783718387439243814380439062b34184905480817093b8b3a7b1a7b78371838473874392438143804350439062b3418490b14093b850749243b04390439062b341b14093b8 box13172_11_gram24_run32_eq (run_from_eq row13172Orientation.signs 32 25 0xa086537454b3748390438043704390628490427093b8537454b374839243804370439062b341849093b860a8b1a7a0b4537474837183a873874392438143b043804390626132b3418490548093b8b3a7b1a7b78371839243814380439062b341849093b853a7b1a7a5745074b78371838743 box13172_11_gram24_run64_eq (box13172_11_gram24_run96_eq)))

private def box13172_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_11_gram24_run96 0 0 3 4 (78371146288869) false).map Grid.toRows)
private def box13172_11_gram24_left : Option (Grid 12) := box13172_11_gram24_leftRows.map Grid.ofRows
private theorem box13172_11_gram24_left_eq : splitChild? row13172Orientation.signs box13172_11_gram24_run96 0 0 3 4 (78371146288869) false = box13172_11_gram24_left := by decide +kernel

private def box13172_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_11_gram24_run96 0 0 3 4 (78371146288869) true).map Grid.toRows)
private def box13172_11_gram24_right : Option (Grid 12) := box13172_11_gram24_rightRows.map Grid.ofRows
private theorem box13172_11_gram24_right_eq : splitChild? row13172Orientation.signs box13172_11_gram24_run96 0 0 3 4 (78371146288869) true = box13172_11_gram24_right := by decide +kernel

private def box13172_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_11_gram24_left.bind (run row13172Orientation.signs 27 0x93424231324042302130432042a732a721a7a29672b5b7a49384748371838473b25392438143b34140318490a9804270a940a8403240))).map Grid.toRows)
private def box13172_11_gram25_run0 : Option (Grid 12) := box13172_11_gram25_run0Rows.map Grid.ofRows
private theorem box13172_11_gram25_run0_eq : (box13172_11_gram24_left.bind (run row13172Orientation.signs 27 0x93424231324042302130432042a732a721a7a29672b5b7a49384748371838473b25392438143b34140318490a9804270a940a8403240)) = box13172_11_gram25_run0 := by decide +kernel

private theorem box13172_11_gram25_run : box13172_11_gram24_left.bind (run row13172Orientation.signs 27 0x93424231324042302130432042a732a721a7a29672b5b7a49384748371838473b25392438143b34140318490a9804270a940a8403240) = box13172_11_gram25_run0 :=
  box13172_11_gram25_run0_eq

def box13172_11_gram25 : Tree 12 := .close 27 0x93424231324042302130432042a732a721a7a29672b5b7a49384748371838473b25392438143b34140318490a9804270a940a8403240
private theorem box13172_11_gram25_checked : box13172_11_gram25.checkToFrom row13172Orientation.signs (fun _ => false) box13172_11_gram24_left = true :=
  Tree.checkToFrom_close_eq box13172_11_gram25_run (by decide +kernel)

private def box13172_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_11_gram24_right.bind (run row13172Orientation.signs 27 0xa362a2716321324042302130612061a832a7a29672b5b7a4639474837183b253874392438143214340318490a9804270a940a8409340))).map Grid.toRows)
private def box13172_11_gram26_run0 : Option (Grid 12) := box13172_11_gram26_run0Rows.map Grid.ofRows
private theorem box13172_11_gram26_run0_eq : (box13172_11_gram24_right.bind (run row13172Orientation.signs 27 0xa362a2716321324042302130612061a832a7a29672b5b7a4639474837183b253874392438143214340318490a9804270a940a8409340)) = box13172_11_gram26_run0 := by decide +kernel

private theorem box13172_11_gram26_run : box13172_11_gram24_right.bind (run row13172Orientation.signs 27 0xa362a2716321324042302130612061a832a7a29672b5b7a4639474837183b253874392438143214340318490a9804270a940a8409340) = box13172_11_gram26_run0 :=
  box13172_11_gram26_run0_eq

def box13172_11_gram26 : Tree 12 := .close 27 0xa362a2716321324042302130612061a832a7a29672b5b7a4639474837183b253874392438143214340318490a9804270a940a8409340
private theorem box13172_11_gram26_checked : box13172_11_gram26.checkToFrom row13172Orientation.signs (fun _ => false) box13172_11_gram24_right = true :=
  Tree.checkToFrom_close_eq box13172_11_gram26_run (by decide +kernel)

def box13172_11_gram24 : Tree 12 := .split 121 0xa086537454b3748390438043704390628490427093b8537454b374839243804370439062b341849093b860a8b1a7a0b4537474837183a873874392438143b043804390626132b3418490548093b8b3a7b1a7b78371839243814380439062b341849093b853a7b1a7a5745074b783718387439243814380439062b34184905480817093b8b3a7b1a7b78371838473874392438143804350439062b3418490b14093b850749243b04390439062b341b14093b8b3a760949243b0439062b741b341b14093b8b3a760949243b0439043b741b3415480b14093b8b3a7b043b741b341b140b04390626420b3a760949062a0316420 3 4 (78371146288869) box13172_11_gram25 box13172_11_gram26
private theorem box13172_11_gram24_checked : box13172_11_gram24.checkToFrom row13172Orientation.signs (fun _ => false) box13172_11_gram23_left = true :=
  Tree.checkToFrom_split_eq box13172_11_gram24_run box13172_11_gram24_left_eq box13172_11_gram24_right_eq box13172_11_gram25_checked box13172_11_gram26_checked

private def box13172_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_11_gram23_right.bind (run row13172Orientation.signs 7 0xa36263a032a0a230a073a043a031))).map Grid.toRows)
private def box13172_11_gram27_run0 : Option (Grid 12) := box13172_11_gram27_run0Rows.map Grid.ofRows
private theorem box13172_11_gram27_run0_eq : (box13172_11_gram23_right.bind (run row13172Orientation.signs 7 0xa36263a032a0a230a073a043a031)) = box13172_11_gram27_run0 := by decide +kernel

private theorem box13172_11_gram27_run : box13172_11_gram23_right.bind (run row13172Orientation.signs 7 0xa36263a032a0a230a073a043a031) = box13172_11_gram27_run0 :=
  box13172_11_gram27_run0_eq

def box13172_11_gram27 : Tree 12 := .close 7 0xa36263a032a0a230a073a043a031
private theorem box13172_11_gram27_checked : box13172_11_gram27.checkToFrom row13172Orientation.signs (fun _ => false) box13172_11_gram23_right = true :=
  Tree.checkToFrom_close_eq box13172_11_gram27_run (by decide +kernel)

def box13172_11_gram23 : Tree 12 := .split 47 0x609490626094906232406420a29642b5b2969243324042b5b29692439043324042b590318170b29692439143b7413240b14093b893b642b563b860b8b3a7b296928682548473b043b741b34184704270b7408740b1407043b041a0414031 3 10 (-102814389757872) box13172_11_gram24 box13172_11_gram27
private theorem box13172_11_gram23_checked : box13172_11_gram23.checkToFrom row13172Orientation.signs (fun _ => false) box13172_11_gram22_left = true :=
  Tree.checkToFrom_split_eq box13172_11_gram23_run box13172_11_gram23_left_eq box13172_11_gram23_right_eq box13172_11_gram24_checked box13172_11_gram27_checked

private def box13172_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_11_gram22_right.bind (run row13172Orientation.signs 12 0x403143107043403143104031431090b8a0b4b04190414031))).map Grid.toRows)
private def box13172_11_gram28_run0 : Option (Grid 12) := box13172_11_gram28_run0Rows.map Grid.ofRows
private theorem box13172_11_gram28_run0_eq : (box13172_11_gram22_right.bind (run row13172Orientation.signs 12 0x403143107043403143104031431090b8a0b4b04190414031)) = box13172_11_gram28_run0 := by decide +kernel

private theorem box13172_11_gram28_run : box13172_11_gram22_right.bind (run row13172Orientation.signs 12 0x403143107043403143104031431090b8a0b4b04190414031) = box13172_11_gram28_run0 :=
  box13172_11_gram28_run0_eq

private def box13172_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_11_gram28_run0 0 0 3 10 (-102814389757872) false).map Grid.toRows)
private def box13172_11_gram28_left : Option (Grid 12) := box13172_11_gram28_leftRows.map Grid.ofRows
private theorem box13172_11_gram28_left_eq : splitChild? row13172Orientation.signs box13172_11_gram28_run0 0 0 3 10 (-102814389757872) false = box13172_11_gram28_left := by decide +kernel

private def box13172_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_11_gram28_run0 0 0 3 10 (-102814389757872) true).map Grid.toRows)
private def box13172_11_gram28_right : Option (Grid 12) := box13172_11_gram28_rightRows.map Grid.ofRows
private theorem box13172_11_gram28_right_eq : splitChild? row13172Orientation.signs box13172_11_gram28_run0 0 0 3 10 (-102814389757872) true = box13172_11_gram28_right := by decide +kernel

private def box13172_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_11_gram28_left.bind (run row13172Orientation.signs 11 0x9043874063b993b863b8b3a7b741b3418470b1404310))).map Grid.toRows)
private def box13172_11_gram29_run0 : Option (Grid 12) := box13172_11_gram29_run0Rows.map Grid.ofRows
private theorem box13172_11_gram29_run0_eq : (box13172_11_gram28_left.bind (run row13172Orientation.signs 11 0x9043874063b993b863b8b3a7b741b3418470b1404310)) = box13172_11_gram29_run0 := by decide +kernel

private theorem box13172_11_gram29_run : box13172_11_gram28_left.bind (run row13172Orientation.signs 11 0x9043874063b993b863b8b3a7b741b3418470b1404310) = box13172_11_gram29_run0 :=
  box13172_11_gram29_run0_eq

private def box13172_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_11_gram29_run0 0 0 3 10 (-113355062184256) false).map Grid.toRows)
private def box13172_11_gram29_left : Option (Grid 12) := box13172_11_gram29_leftRows.map Grid.ofRows
private theorem box13172_11_gram29_left_eq : splitChild? row13172Orientation.signs box13172_11_gram29_run0 0 0 3 10 (-113355062184256) false = box13172_11_gram29_left := by decide +kernel

private def box13172_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_11_gram29_run0 0 0 3 10 (-113355062184256) true).map Grid.toRows)
private def box13172_11_gram29_right : Option (Grid 12) := box13172_11_gram29_rightRows.map Grid.ofRows
private theorem box13172_11_gram29_right_eq : splitChild? row13172Orientation.signs box13172_11_gram29_run0 0 0 3 10 (-113355062184256) true = box13172_11_gram29_right := by decide +kernel

private def box13172_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_11_gram29_left.bind (run row13172Orientation.signs 22 0x807470a3849090a680a6a086a873a94380438490874093b860a890a6b3a4a8b384a370a360a3a873a943a043))).map Grid.toRows)
private def box13172_11_gram30_run0 : Option (Grid 12) := box13172_11_gram30_run0Rows.map Grid.ofRows
private theorem box13172_11_gram30_run0_eq : (box13172_11_gram29_left.bind (run row13172Orientation.signs 22 0x807470a3849090a680a6a086a873a94380438490874093b860a890a6b3a4a8b384a370a360a3a873a943a043)) = box13172_11_gram30_run0 := by decide +kernel

private theorem box13172_11_gram30_run : box13172_11_gram29_left.bind (run row13172Orientation.signs 22 0x807470a3849090a680a6a086a873a94380438490874093b860a890a6b3a4a8b384a370a360a3a873a943a043) = box13172_11_gram30_run0 :=
  box13172_11_gram30_run0_eq

def box13172_11_gram30 : Tree 12 := .close 22 0x807470a3849090a680a6a086a873a94380438490874093b860a890a6b3a4a8b384a370a360a3a873a943a043
private theorem box13172_11_gram30_checked : box13172_11_gram30.checkToFrom row13172Orientation.signs (fun _ => false) box13172_11_gram29_left = true :=
  Tree.checkToFrom_close_eq box13172_11_gram30_run (by decide +kernel)

private def box13172_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_11_gram29_right.bind (run row13172Orientation.signs 32 0x93b863a860a842a6a276a8b3b341b140b3a7a0b4b7a376a3b783b043b341a940b14063b8b3a7b783b043b341b140b3a787a3b783a873b043a8b387a3b3a7a8b3b741b3a771a3a873a031))).map Grid.toRows)
private def box13172_11_gram31_run0 : Option (Grid 12) := box13172_11_gram31_run0Rows.map Grid.ofRows
private theorem box13172_11_gram31_run0_eq : (box13172_11_gram29_right.bind (run row13172Orientation.signs 32 0x93b863a860a842a6a276a8b3b341b140b3a7a0b4b7a376a3b783b043b341a940b14063b8b3a7b783b043b341b140b3a787a3b783a873b043a8b387a3b3a7a8b3b741b3a771a3a873a031)) = box13172_11_gram31_run0 := by decide +kernel

private def box13172_11_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_11_gram31_run0.bind (run row13172Orientation.signs 5 0x93b863a860a842a6a276))).map Grid.toRows)
private def box13172_11_gram31_run32 : Option (Grid 12) := box13172_11_gram31_run32Rows.map Grid.ofRows
private theorem box13172_11_gram31_run32_eq : (box13172_11_gram31_run0.bind (run row13172Orientation.signs 5 0x93b863a860a842a6a276)) = box13172_11_gram31_run32 := by decide +kernel

private theorem box13172_11_gram31_run : box13172_11_gram29_right.bind (run row13172Orientation.signs 37 0x93b863a860a842a6a276a8b3b341b140b3a7a0b4b7a376a3b783b043b341a940b14063b8b3a7b783b043b341b140b3a787a3b783a873b043a8b387a3b3a7a8b3b741b3a771a3a873a031) = box13172_11_gram31_run32 :=
  run_from_eq row13172Orientation.signs 32 5 0x93b863a860a842a6a276a8b3b341b140b3a7a0b4b7a376a3b783b043b341a940b14063b8b3a7b783b043b341b140b3a787a3b783a873b043a8b387a3b3a7a8b3b741b3a771a3a873a031 box13172_11_gram31_run0_eq (box13172_11_gram31_run32_eq)

private def box13172_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_11_gram31_run32 0 0 3 4 (98656359956200) false).map Grid.toRows)
private def box13172_11_gram31_left : Option (Grid 12) := box13172_11_gram31_leftRows.map Grid.ofRows
private theorem box13172_11_gram31_left_eq : splitChild? row13172Orientation.signs box13172_11_gram31_run32 0 0 3 4 (98656359956200) false = box13172_11_gram31_left := by decide +kernel

private def box13172_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_11_gram31_run32 0 0 3 4 (98656359956200) true).map Grid.toRows)
private def box13172_11_gram31_right : Option (Grid 12) := box13172_11_gram31_rightRows.map Grid.ofRows
private theorem box13172_11_gram31_right_eq : splitChild? row13172Orientation.signs box13172_11_gram31_run32 0 0 3 4 (98656359956200) true = box13172_11_gram31_right := by decide +kernel

private def box13172_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_11_gram31_left.bind (run row13172Orientation.signs 32 0x32a7a29672b5b7a47483b253924342318490a980a940a84032402130b296a086b9a4537454b38043906242318490a94092403240213053a8a08642b5a574537454b3924380439062423132a02130b296a296537492439043423154b032a0213074ba93b853a742a6a296a086a0b4b0a4a57484b3b7a39243b04380435043b34132a054804270a9b893b853a89286a086a0b4a574a8b384b354838473b143b04370435043b3414031))).map Grid.toRows)
private def box13172_11_gram32_run0 : Option (Grid 12) := box13172_11_gram32_run0Rows.map Grid.ofRows
private theorem box13172_11_gram32_run0_eq : (box13172_11_gram31_left.bind (run row13172Orientation.signs 32 0x32a7a29672b5b7a47483b253924342318490a980a940a84032402130b296a086b9a4537454b38043906242318490a94092403240213053a8a08642b5a574537454b3924380439062423132a02130b296a296537492439043423154b032a0213074ba93b853a742a6a296a086a0b4b0a4a57484b3b7a39243b04380435043b34132a054804270a9b893b853a89286a086a0b4a574a8b384b354838473b143b04370435043b3414031)) = box13172_11_gram32_run0 := by decide +kernel

private def box13172_11_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_11_gram32_run0.bind (run row13172Orientation.signs 32 0x32a7a29672b5b7a47483b253924342318490a980a940a84032402130b296a086b9a4537454b38043906242318490a94092403240213053a8a08642b5a574537454b3924380439062423132a02130b296a296537492439043423154b032a0213074ba93b853a742a6))).map Grid.toRows)
private def box13172_11_gram32_run32 : Option (Grid 12) := box13172_11_gram32_run32Rows.map Grid.ofRows
private theorem box13172_11_gram32_run32_eq : (box13172_11_gram32_run0.bind (run row13172Orientation.signs 32 0x32a7a29672b5b7a47483b253924342318490a980a940a84032402130b296a086b9a4537454b38043906242318490a94092403240213053a8a08642b5a574537454b3924380439062423132a02130b296a296537492439043423154b032a0213074ba93b853a742a6)) = box13172_11_gram32_run32 := by decide +kernel

private def box13172_11_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_11_gram32_run32.bind (run row13172Orientation.signs 20 0x32a7a29672b5b7a47483b253924342318490a980a940a84032402130b296a086b9a4537454b38043))).map Grid.toRows)
private def box13172_11_gram32_run64 : Option (Grid 12) := box13172_11_gram32_run64Rows.map Grid.ofRows
private theorem box13172_11_gram32_run64_eq : (box13172_11_gram32_run32.bind (run row13172Orientation.signs 20 0x32a7a29672b5b7a47483b253924342318490a980a940a84032402130b296a086b9a4537454b38043)) = box13172_11_gram32_run64 := by decide +kernel

private theorem box13172_11_gram32_run : box13172_11_gram31_left.bind (run row13172Orientation.signs 84 0x32a7a29672b5b7a47483b253924342318490a980a940a84032402130b296a086b9a4537454b38043906242318490a94092403240213053a8a08642b5a574537454b3924380439062423132a02130b296a296537492439043423154b032a0213074ba93b853a742a6a296a086a0b4b0a4a57484b3b7a39243b04380435043b34132a054804270a9b893b853a89286a086a0b4a574a8b384b354838473b143b04370435043b3414031) = box13172_11_gram32_run64 :=
  run_from_eq row13172Orientation.signs 32 52 0x32a7a29672b5b7a47483b253924342318490a980a940a84032402130b296a086b9a4537454b38043906242318490a94092403240213053a8a08642b5a574537454b3924380439062423132a02130b296a296537492439043423154b032a0213074ba93b853a742a6a296a086a0b4b0a4a57484b3b7a39243b04380435043b34132a054804270a9b893b853a89286a086a0b4a574a8b384b354838473b143b04370435043b3414031 box13172_11_gram32_run0_eq (run_from_eq row13172Orientation.signs 32 20 0x32a7a29672b5b7a47483b253924342318490a980a940a84032402130b296a086b9a4537454b38043906242318490a94092403240213053a8a08642b5a574537454b3924380439062423132a02130b296a296537492439043423154b032a0213074ba93b853a742a6 box13172_11_gram32_run32_eq (box13172_11_gram32_run64_eq))

def box13172_11_gram32 : Tree 12 := .close 84 0x32a7a29672b5b7a47483b253924342318490a980a940a84032402130b296a086b9a4537454b38043906242318490a94092403240213053a8a08642b5a574537454b3924380439062423132a02130b296a296537492439043423154b032a0213074ba93b853a742a6a296a086a0b4b0a4a57484b3b7a39243b04380435043b34132a054804270a9b893b853a89286a086a0b4a574a8b384b354838473b143b04370435043b3414031
private theorem box13172_11_gram32_checked : box13172_11_gram32.checkToFrom row13172Orientation.signs (fun _ => false) box13172_11_gram31_left = true :=
  Tree.checkToFrom_close_eq box13172_11_gram32_run (by decide +kernel)

private def box13172_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_11_gram31_right.bind (run row13172Orientation.signs 17 0xba848493a84384909340431093b890a6a0b4b3a484a360a3a943b043a04390434031))).map Grid.toRows)
private def box13172_11_gram33_run0 : Option (Grid 12) := box13172_11_gram33_run0Rows.map Grid.ofRows
private theorem box13172_11_gram33_run0_eq : (box13172_11_gram31_right.bind (run row13172Orientation.signs 17 0xba848493a84384909340431093b890a6a0b4b3a484a360a3a943b043a04390434031)) = box13172_11_gram33_run0 := by decide +kernel

private theorem box13172_11_gram33_run : box13172_11_gram31_right.bind (run row13172Orientation.signs 17 0xba848493a84384909340431093b890a6a0b4b3a484a360a3a943b043a04390434031) = box13172_11_gram33_run0 :=
  box13172_11_gram33_run0_eq

def box13172_11_gram33 : Tree 12 := .close 17 0xba848493a84384909340431093b890a6a0b4b3a484a360a3a943b043a04390434031
private theorem box13172_11_gram33_checked : box13172_11_gram33.checkToFrom row13172Orientation.signs (fun _ => false) box13172_11_gram31_right = true :=
  Tree.checkToFrom_close_eq box13172_11_gram33_run (by decide +kernel)

def box13172_11_gram31 : Tree 12 := .split 37 0x93b863a860a842a6a276a8b3b341b140b3a7a0b4b7a376a3b783b043b341a940b14063b8b3a7b783b043b341b140b3a787a3b783a873b043a8b387a3b3a7a8b3b741b3a771a3a873a031 3 4 (98656359956200) box13172_11_gram32 box13172_11_gram33
private theorem box13172_11_gram31_checked : box13172_11_gram31.checkToFrom row13172Orientation.signs (fun _ => false) box13172_11_gram29_right = true :=
  Tree.checkToFrom_split_eq box13172_11_gram31_run box13172_11_gram31_left_eq box13172_11_gram31_right_eq box13172_11_gram32_checked box13172_11_gram33_checked

def box13172_11_gram29 : Tree 12 := .split 11 0x9043874063b993b863b8b3a7b741b3418470b1404310 3 10 (-113355062184256) box13172_11_gram30 box13172_11_gram31
private theorem box13172_11_gram29_checked : box13172_11_gram29.checkToFrom row13172Orientation.signs (fun _ => false) box13172_11_gram28_left = true :=
  Tree.checkToFrom_split_eq box13172_11_gram29_run box13172_11_gram29_left_eq box13172_11_gram29_right_eq box13172_11_gram30_checked box13172_11_gram31_checked

private def box13172_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_11_gram28_right.bind (run row13172Orientation.signs 5 0x63b8b3a7b741b341b140))).map Grid.toRows)
private def box13172_11_gram34_run0 : Option (Grid 12) := box13172_11_gram34_run0Rows.map Grid.ofRows
private theorem box13172_11_gram34_run0_eq : (box13172_11_gram28_right.bind (run row13172Orientation.signs 5 0x63b8b3a7b741b341b140)) = box13172_11_gram34_run0 := by decide +kernel

private theorem box13172_11_gram34_run : box13172_11_gram28_right.bind (run row13172Orientation.signs 5 0x63b8b3a7b741b341b140) = box13172_11_gram34_run0 :=
  box13172_11_gram34_run0_eq

private def box13172_11_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_11_gram34_run0 0 0 3 10 (-92273717331489) false).map Grid.toRows)
private def box13172_11_gram34_left : Option (Grid 12) := box13172_11_gram34_leftRows.map Grid.ofRows
private theorem box13172_11_gram34_left_eq : splitChild? row13172Orientation.signs box13172_11_gram34_run0 0 0 3 10 (-92273717331489) false = box13172_11_gram34_left := by decide +kernel

private def box13172_11_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_11_gram34_run0 0 0 3 10 (-92273717331489) true).map Grid.toRows)
private def box13172_11_gram34_right : Option (Grid 12) := box13172_11_gram34_rightRows.map Grid.ofRows
private theorem box13172_11_gram34_right_eq : splitChild? row13172Orientation.signs box13172_11_gram34_run0 0 0 3 10 (-92273717331489) true = box13172_11_gram34_right := by decide +kernel

private def box13172_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_11_gram34_left.bind (run row13172Orientation.signs 32 0x924380439062a132423184909340324021303210a29642b521a3924390624231324021303210b296a29642b5a9b321a3924342313240213093b8b296a29642b5a9b392439043b34142313240b140213093b8b29642b59243b043b341423132402130b3a7b1a7b29642b5b7a3b783a87384739243423132a0213093b8b296a29642b5a0b4a9b387a3a8739243b043b341423132a08740b140213093b8b3a7b296a27642b5a0b4a8b384b376a39243b043b741b341423163a032a0b140213063b993b8b3a742a6b296a276a0b476a39243b043b741b341423163a032a0b140213063b993b860a8b3a742a69286a276a0b48254a8b376a3b043b741b341423163a032a0213063b993b860a8b3a7b1a7a276a8b376a3a873b741b34163a032a0548084708740b140a276b0a471a370a360a3a031))).map Grid.toRows)
private def box13172_11_gram35_run0 : Option (Grid 12) := box13172_11_gram35_run0Rows.map Grid.ofRows
private theorem box13172_11_gram35_run0_eq : (box13172_11_gram34_left.bind (run row13172Orientation.signs 32 0x924380439062a132423184909340324021303210a29642b521a3924390624231324021303210b296a29642b5a9b321a3924342313240213093b8b296a29642b5a9b392439043b34142313240b140213093b8b29642b59243b043b341423132402130b3a7b1a7b29642b5b7a3b783a87384739243423132a0213093b8b296a29642b5a0b4a9b387a3a8739243b043b341423132a08740b140213093b8b3a7b296a27642b5a0b4a8b384b376a39243b043b741b341423163a032a0b140213063b993b8b3a742a6b296a276a0b476a39243b043b741b341423163a032a0b140213063b993b860a8b3a742a69286a276a0b48254a8b376a3b043b741b341423163a032a0213063b993b860a8b3a7b1a7a276a8b376a3a873b741b34163a032a0548084708740b140a276b0a471a370a360a3a031)) = box13172_11_gram35_run0 := by decide +kernel

private def box13172_11_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_11_gram35_run0.bind (run row13172Orientation.signs 32 0x924380439062a132423184909340324021303210a29642b521a3924390624231324021303210b296a29642b5a9b321a3924342313240213093b8b296a29642b5a9b392439043b34142313240b140213093b8b29642b59243b043b341423132402130b3a7b1a7b29642b5b7a3b783a87384739243423132a0213093b8b296a29642b5a0b4a9b387a3a8739243b043b341423132a08740b140213093b8b3a7b296a27642b5a0b4a8b384b376a39243b043b741b341423163a032a0b140213063b993b8b3a742a6b296a276a0b476a39243b043b741b341423163a032a0b140213063b993b860a8b3a742a69286a276a0b48254))).map Grid.toRows)
private def box13172_11_gram35_run32 : Option (Grid 12) := box13172_11_gram35_run32Rows.map Grid.ofRows
private theorem box13172_11_gram35_run32_eq : (box13172_11_gram35_run0.bind (run row13172Orientation.signs 32 0x924380439062a132423184909340324021303210a29642b521a3924390624231324021303210b296a29642b5a9b321a3924342313240213093b8b296a29642b5a9b392439043b34142313240b140213093b8b29642b59243b043b341423132402130b3a7b1a7b29642b5b7a3b783a87384739243423132a0213093b8b296a29642b5a0b4a9b387a3a8739243b043b341423132a08740b140213093b8b3a7b296a27642b5a0b4a8b384b376a39243b043b741b341423163a032a0b140213063b993b8b3a742a6b296a276a0b476a39243b043b741b341423163a032a0b140213063b993b860a8b3a742a69286a276a0b48254)) = box13172_11_gram35_run32 := by decide +kernel

private def box13172_11_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_11_gram35_run32.bind (run row13172Orientation.signs 32 0x924380439062a132423184909340324021303210a29642b521a3924390624231324021303210b296a29642b5a9b321a3924342313240213093b8b296a29642b5a9b392439043b34142313240b140213093b8b29642b59243b043b341423132402130b3a7b1a7b29642b5b7a3b783a87384739243423132a0213093b8b296a29642b5a0b4a9b387a3a8739243b043b341423132a08740b140213093b8b3a7b296a27642b5a0b4a8b384b376a39243b043b741))).map Grid.toRows)
private def box13172_11_gram35_run64 : Option (Grid 12) := box13172_11_gram35_run64Rows.map Grid.ofRows
private theorem box13172_11_gram35_run64_eq : (box13172_11_gram35_run32.bind (run row13172Orientation.signs 32 0x924380439062a132423184909340324021303210a29642b521a3924390624231324021303210b296a29642b5a9b321a3924342313240213093b8b296a29642b5a9b392439043b34142313240b140213093b8b29642b59243b043b341423132402130b3a7b1a7b29642b5b7a3b783a87384739243423132a0213093b8b296a29642b5a0b4a9b387a3a8739243b043b341423132a08740b140213093b8b3a7b296a27642b5a0b4a8b384b376a39243b043b741)) = box13172_11_gram35_run64 := by decide +kernel

private def box13172_11_gram35_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_11_gram35_run64.bind (run row13172Orientation.signs 32 0x924380439062a132423184909340324021303210a29642b521a3924390624231324021303210b296a29642b5a9b321a3924342313240213093b8b296a29642b5a9b392439043b34142313240b140213093b8b29642b59243b043b341423132402130b3a7b1a7b29642b5b7a3b783a8738473))).map Grid.toRows)
private def box13172_11_gram35_run96 : Option (Grid 12) := box13172_11_gram35_run96Rows.map Grid.ofRows
private theorem box13172_11_gram35_run96_eq : (box13172_11_gram35_run64.bind (run row13172Orientation.signs 32 0x924380439062a132423184909340324021303210a29642b521a3924390624231324021303210b296a29642b5a9b321a3924342313240213093b8b296a29642b5a9b392439043b34142313240b140213093b8b29642b59243b043b341423132402130b3a7b1a7b29642b5b7a3b783a8738473)) = box13172_11_gram35_run96 := by decide +kernel

private def box13172_11_gram35_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_11_gram35_run96.bind (run row13172Orientation.signs 25 0x924380439062a132423184909340324021303210a29642b521a3924390624231324021303210b296a29642b5a9b321a39243))).map Grid.toRows)
private def box13172_11_gram35_run128 : Option (Grid 12) := box13172_11_gram35_run128Rows.map Grid.ofRows
private theorem box13172_11_gram35_run128_eq : (box13172_11_gram35_run96.bind (run row13172Orientation.signs 25 0x924380439062a132423184909340324021303210a29642b521a3924390624231324021303210b296a29642b5a9b321a39243)) = box13172_11_gram35_run128 := by decide +kernel

private theorem box13172_11_gram35_run : box13172_11_gram34_left.bind (run row13172Orientation.signs 153 0x924380439062a132423184909340324021303210a29642b521a3924390624231324021303210b296a29642b5a9b321a3924342313240213093b8b296a29642b5a9b392439043b34142313240b140213093b8b29642b59243b043b341423132402130b3a7b1a7b29642b5b7a3b783a87384739243423132a0213093b8b296a29642b5a0b4a9b387a3a8739243b043b341423132a08740b140213093b8b3a7b296a27642b5a0b4a8b384b376a39243b043b741b341423163a032a0b140213063b993b8b3a742a6b296a276a0b476a39243b043b741b341423163a032a0b140213063b993b860a8b3a742a69286a276a0b48254a8b376a3b043b741b341423163a032a0213063b993b860a8b3a7b1a7a276a8b376a3a873b741b34163a032a0548084708740b140a276b0a471a370a360a3a031) = box13172_11_gram35_run128 :=
  run_from_eq row13172Orientation.signs 32 121 0x924380439062a132423184909340324021303210a29642b521a3924390624231324021303210b296a29642b5a9b321a3924342313240213093b8b296a29642b5a9b392439043b34142313240b140213093b8b29642b59243b043b341423132402130b3a7b1a7b29642b5b7a3b783a87384739243423132a0213093b8b296a29642b5a0b4a9b387a3a8739243b043b341423132a08740b140213093b8b3a7b296a27642b5a0b4a8b384b376a39243b043b741b341423163a032a0b140213063b993b8b3a742a6b296a276a0b476a39243b043b741b341423163a032a0b140213063b993b860a8b3a742a69286a276a0b48254a8b376a3b043b741b341423163a032a0213063b993b860a8b3a7b1a7a276a8b376a3a873b741b34163a032a0548084708740b140a276b0a471a370a360a3a031 box13172_11_gram35_run0_eq (run_from_eq row13172Orientation.signs 32 89 0x924380439062a132423184909340324021303210a29642b521a3924390624231324021303210b296a29642b5a9b321a3924342313240213093b8b296a29642b5a9b392439043b34142313240b140213093b8b29642b59243b043b341423132402130b3a7b1a7b29642b5b7a3b783a87384739243423132a0213093b8b296a29642b5a0b4a9b387a3a8739243b043b341423132a08740b140213093b8b3a7b296a27642b5a0b4a8b384b376a39243b043b741b341423163a032a0b140213063b993b8b3a742a6b296a276a0b476a39243b043b741b341423163a032a0b140213063b993b860a8b3a742a69286a276a0b48254 box13172_11_gram35_run32_eq (run_from_eq row13172Orientation.signs 32 57 0x924380439062a132423184909340324021303210a29642b521a3924390624231324021303210b296a29642b5a9b321a3924342313240213093b8b296a29642b5a9b392439043b34142313240b140213093b8b29642b59243b043b341423132402130b3a7b1a7b29642b5b7a3b783a87384739243423132a0213093b8b296a29642b5a0b4a9b387a3a8739243b043b341423132a08740b140213093b8b3a7b296a27642b5a0b4a8b384b376a39243b043b741 box13172_11_gram35_run64_eq (run_from_eq row13172Orientation.signs 32 25 0x924380439062a132423184909340324021303210a29642b521a3924390624231324021303210b296a29642b5a9b321a3924342313240213093b8b296a29642b5a9b392439043b34142313240b140213093b8b29642b59243b043b341423132402130b3a7b1a7b29642b5b7a3b783a8738473 box13172_11_gram35_run96_eq (box13172_11_gram35_run128_eq))))

private def box13172_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_11_gram35_run128 0 0 3 4 (98656359956200) false).map Grid.toRows)
private def box13172_11_gram35_left : Option (Grid 12) := box13172_11_gram35_leftRows.map Grid.ofRows
private theorem box13172_11_gram35_left_eq : splitChild? row13172Orientation.signs box13172_11_gram35_run128 0 0 3 4 (98656359956200) false = box13172_11_gram35_left := by decide +kernel

private def box13172_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_11_gram35_run128 0 0 3 4 (98656359956200) true).map Grid.toRows)
private def box13172_11_gram35_right : Option (Grid 12) := box13172_11_gram35_rightRows.map Grid.ofRows
private theorem box13172_11_gram35_right_eq : splitChild? row13172Orientation.signs box13172_11_gram35_run128 0 0 3 4 (98656359956200) true = box13172_11_gram35_right := by decide +kernel

private def box13172_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_11_gram35_left.bind (run row13172Orientation.signs 23 0xa09690a4a094a984906284a0a8908490a980a940a086a073924390438043704390624231a0314031849032402130))).map Grid.toRows)
private def box13172_11_gram36_run0 : Option (Grid 12) := box13172_11_gram36_run0Rows.map Grid.ofRows
private theorem box13172_11_gram36_run0_eq : (box13172_11_gram35_left.bind (run row13172Orientation.signs 23 0xa09690a4a094a984906284a0a8908490a980a940a086a073924390438043704390624231a0314031849032402130)) = box13172_11_gram36_run0 := by decide +kernel

private theorem box13172_11_gram36_run : box13172_11_gram35_left.bind (run row13172Orientation.signs 23 0xa09690a4a094a984906284a0a8908490a980a940a086a073924390438043704390624231a0314031849032402130) = box13172_11_gram36_run0 :=
  box13172_11_gram36_run0_eq

def box13172_11_gram36 : Tree 12 := .close 23 0xa09690a4a094a984906284a0a8908490a980a940a086a073924390438043704390624231a0314031849032402130
private theorem box13172_11_gram36_checked : box13172_11_gram36.checkToFrom row13172Orientation.signs (fun _ => false) box13172_11_gram35_left = true :=
  Tree.checkToFrom_close_eq box13172_11_gram36_run (by decide +kernel)

private def box13172_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_11_gram35_right.bind (run row13172Orientation.signs 19 0xa09690a4a094a984403184a0a8908490a980a9404310a086a0b4904380439062a03140318490))).map Grid.toRows)
private def box13172_11_gram37_run0 : Option (Grid 12) := box13172_11_gram37_run0Rows.map Grid.ofRows
private theorem box13172_11_gram37_run0_eq : (box13172_11_gram35_right.bind (run row13172Orientation.signs 19 0xa09690a4a094a984403184a0a8908490a980a9404310a086a0b4904380439062a03140318490)) = box13172_11_gram37_run0 := by decide +kernel

private theorem box13172_11_gram37_run : box13172_11_gram35_right.bind (run row13172Orientation.signs 19 0xa09690a4a094a984403184a0a8908490a980a9404310a086a0b4904380439062a03140318490) = box13172_11_gram37_run0 :=
  box13172_11_gram37_run0_eq

def box13172_11_gram37 : Tree 12 := .close 19 0xa09690a4a094a984403184a0a8908490a980a9404310a086a0b4904380439062a03140318490
private theorem box13172_11_gram37_checked : box13172_11_gram37.checkToFrom row13172Orientation.signs (fun _ => false) box13172_11_gram35_right = true :=
  Tree.checkToFrom_close_eq box13172_11_gram37_run (by decide +kernel)

def box13172_11_gram35 : Tree 12 := .split 153 0x924380439062a132423184909340324021303210a29642b521a3924390624231324021303210b296a29642b5a9b321a3924342313240213093b8b296a29642b5a9b392439043b34142313240b140213093b8b29642b59243b043b341423132402130b3a7b1a7b29642b5b7a3b783a87384739243423132a0213093b8b296a29642b5a0b4a9b387a3a8739243b043b341423132a08740b140213093b8b3a7b296a27642b5a0b4a8b384b376a39243b043b741b341423163a032a0b140213063b993b8b3a742a6b296a276a0b476a39243b043b741b341423163a032a0b140213063b993b860a8b3a742a69286a276a0b48254a8b376a3b043b741b341423163a032a0213063b993b860a8b3a7b1a7a276a8b376a3a873b741b34163a032a0548084708740b140a276b0a471a370a360a3a031 3 4 (98656359956200) box13172_11_gram36 box13172_11_gram37
private theorem box13172_11_gram35_checked : box13172_11_gram35.checkToFrom row13172Orientation.signs (fun _ => false) box13172_11_gram34_left = true :=
  Tree.checkToFrom_split_eq box13172_11_gram35_run box13172_11_gram35_left_eq box13172_11_gram35_right_eq box13172_11_gram36_checked box13172_11_gram37_checked

private def box13172_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_11_gram34_right.bind (run row13172Orientation.signs 10 0x312032a621a3a26363a032a0a230a276a073a031))).map Grid.toRows)
private def box13172_11_gram38_run0 : Option (Grid 12) := box13172_11_gram38_run0Rows.map Grid.ofRows
private theorem box13172_11_gram38_run0_eq : (box13172_11_gram34_right.bind (run row13172Orientation.signs 10 0x312032a621a3a26363a032a0a230a276a073a031)) = box13172_11_gram38_run0 := by decide +kernel

private theorem box13172_11_gram38_run : box13172_11_gram34_right.bind (run row13172Orientation.signs 10 0x312032a621a3a26363a032a0a230a276a073a031) = box13172_11_gram38_run0 :=
  box13172_11_gram38_run0_eq

def box13172_11_gram38 : Tree 12 := .close 10 0x312032a621a3a26363a032a0a230a276a073a031
private theorem box13172_11_gram38_checked : box13172_11_gram38.checkToFrom row13172Orientation.signs (fun _ => false) box13172_11_gram34_right = true :=
  Tree.checkToFrom_close_eq box13172_11_gram38_run (by decide +kernel)

def box13172_11_gram34 : Tree 12 := .split 5 0x63b8b3a7b741b341b140 3 10 (-92273717331489) box13172_11_gram35 box13172_11_gram38
private theorem box13172_11_gram34_checked : box13172_11_gram34.checkToFrom row13172Orientation.signs (fun _ => false) box13172_11_gram28_right = true :=
  Tree.checkToFrom_split_eq box13172_11_gram34_run box13172_11_gram34_left_eq box13172_11_gram34_right_eq box13172_11_gram35_checked box13172_11_gram38_checked

def box13172_11_gram28 : Tree 12 := .split 12 0x403143107043403143104031431090b8a0b4b04190414031 3 10 (-102814389757872) box13172_11_gram29 box13172_11_gram34
private theorem box13172_11_gram28_checked : box13172_11_gram28.checkToFrom row13172Orientation.signs (fun _ => false) box13172_11_gram22_right = true :=
  Tree.checkToFrom_split_eq box13172_11_gram28_run box13172_11_gram28_left_eq box13172_11_gram28_right_eq box13172_11_gram29_checked box13172_11_gram34_checked

def box13172_11_gram22 : Tree 12 := .split 3 0x427121303270 3 4 (88946181465623) box13172_11_gram23 box13172_11_gram28
private theorem box13172_11_gram22_checked : box13172_11_gram22.checkToFrom row13172Orientation.signs (fun _ => false) box13172_11_gram21_left = true :=
  Tree.checkToFrom_split_eq box13172_11_gram22_run box13172_11_gram22_left_eq box13172_11_gram22_right_eq box13172_11_gram23_checked box13172_11_gram28_checked

private def box13172_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_11_gram21_right.bind (run row13172Orientation.signs 22 0x312032a621a3a263a372a23163a02130321063b8b3a721a3a273a07370437032b341b140213032a7b0a4a031))).map Grid.toRows)
private def box13172_11_gram39_run0 : Option (Grid 12) := box13172_11_gram39_run0Rows.map Grid.ofRows
private theorem box13172_11_gram39_run0_eq : (box13172_11_gram21_right.bind (run row13172Orientation.signs 22 0x312032a621a3a263a372a23163a02130321063b8b3a721a3a273a07370437032b341b140213032a7b0a4a031)) = box13172_11_gram39_run0 := by decide +kernel

private theorem box13172_11_gram39_run : box13172_11_gram21_right.bind (run row13172Orientation.signs 22 0x312032a621a3a263a372a23163a02130321063b8b3a721a3a273a07370437032b341b140213032a7b0a4a031) = box13172_11_gram39_run0 :=
  box13172_11_gram39_run0_eq

def box13172_11_gram39 : Tree 12 := .close 22 0x312032a621a3a263a372a23163a02130321063b8b3a721a3a273a07370437032b341b140213032a7b0a4a031
private theorem box13172_11_gram39_checked : box13172_11_gram39.checkToFrom row13172Orientation.signs (fun _ => false) box13172_11_gram21_right = true :=
  Tree.checkToFrom_close_eq box13172_11_gram39_run (by decide +kernel)

def box13172_11_gram21 : Tree 12 := .split 1 0x4031 3 10 (-81733044905105) box13172_11_gram22 box13172_11_gram39
theorem box13172_11_gram21_checked : box13172_11_gram21.checkToFrom row13172Orientation.signs (fun _ => false) box13172_11_gram15_right = true :=
  Tree.checkToFrom_split_eq box13172_11_gram21_run box13172_11_gram21_left_eq box13172_11_gram21_right_eq box13172_11_gram22_checked box13172_11_gram39_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
