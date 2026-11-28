module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

/-! # Gram checks for row 27686 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_12_gram1127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1126_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_12_gram1127_run0 : Option (Grid 12) := box27686_12_gram1127_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1127_run0_eq : (box27686_12_gram1126_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_12_gram1127_run0 := by decide +kernel

private theorem box27686_12_gram1127_run : box27686_12_gram1126_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_12_gram1127_run0 :=
  box27686_12_gram1127_run0_eq

private def box27686_12_gram1127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1127_run0 0 0 1 10 (136392300865726) false).map Grid.toRows)
private def box27686_12_gram1127_left : Option (Grid 12) := box27686_12_gram1127_leftRows.map Grid.ofRows
private theorem box27686_12_gram1127_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1127_run0 0 0 1 10 (136392300865726) false = box27686_12_gram1127_left := by decide +kernel

private def box27686_12_gram1127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1127_run0 0 0 1 10 (136392300865726) true).map Grid.toRows)
private def box27686_12_gram1127_right : Option (Grid 12) := box27686_12_gram1127_rightRows.map Grid.ofRows
private theorem box27686_12_gram1127_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1127_run0 0 0 1 10 (136392300865726) true = box27686_12_gram1127_right := by decide +kernel

private def box27686_12_gram1128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1127_left.bind (run row27686Orientation.signs 4 0xa051507375a1a471))).map Grid.toRows)
private def box27686_12_gram1128_run0 : Option (Grid 12) := box27686_12_gram1128_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1128_run0_eq : (box27686_12_gram1127_left.bind (run row27686Orientation.signs 4 0xa051507375a1a471)) = box27686_12_gram1128_run0 := by decide +kernel

private theorem box27686_12_gram1128_run : box27686_12_gram1127_left.bind (run row27686Orientation.signs 4 0xa051507375a1a471) = box27686_12_gram1128_run0 :=
  box27686_12_gram1128_run0_eq

private def box27686_12_gram1128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1128_run0 0 0 3 7 (98244370150290) false).map Grid.toRows)
private def box27686_12_gram1128_left : Option (Grid 12) := box27686_12_gram1128_leftRows.map Grid.ofRows
private theorem box27686_12_gram1128_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1128_run0 0 0 3 7 (98244370150290) false = box27686_12_gram1128_left := by decide +kernel

private def box27686_12_gram1128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1128_run0 0 0 3 7 (98244370150290) true).map Grid.toRows)
private def box27686_12_gram1128_right : Option (Grid 12) := box27686_12_gram1128_rightRows.map Grid.ofRows
private theorem box27686_12_gram1128_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1128_run0 0 0 3 7 (98244370150290) true = box27686_12_gram1128_right := by decide +kernel

private def box27686_12_gram1129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1128_left.bind (run row27686Orientation.signs 3 0x923043a7a371))).map Grid.toRows)
private def box27686_12_gram1129_run0 : Option (Grid 12) := box27686_12_gram1129_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1129_run0_eq : (box27686_12_gram1128_left.bind (run row27686Orientation.signs 3 0x923043a7a371)) = box27686_12_gram1129_run0 := by decide +kernel

private theorem box27686_12_gram1129_run : box27686_12_gram1128_left.bind (run row27686Orientation.signs 3 0x923043a7a371) = box27686_12_gram1129_run0 :=
  box27686_12_gram1129_run0_eq

private def box27686_12_gram1129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1129_run0 0 0 1 7 (-54962565919903) false).map Grid.toRows)
private def box27686_12_gram1129_left : Option (Grid 12) := box27686_12_gram1129_leftRows.map Grid.ofRows
private theorem box27686_12_gram1129_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1129_run0 0 0 1 7 (-54962565919903) false = box27686_12_gram1129_left := by decide +kernel

private def box27686_12_gram1129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1129_run0 0 0 1 7 (-54962565919903) true).map Grid.toRows)
private def box27686_12_gram1129_right : Option (Grid 12) := box27686_12_gram1129_rightRows.map Grid.ofRows
private theorem box27686_12_gram1129_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1129_run0 0 0 1 7 (-54962565919903) true = box27686_12_gram1129_right := by decide +kernel

private def box27686_12_gram1130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1129_left.bind (run row27686Orientation.signs 12 0x819398a0a9408073403187a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_12_gram1130_run0 : Option (Grid 12) := box27686_12_gram1130_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1130_run0_eq : (box27686_12_gram1129_left.bind (run row27686Orientation.signs 12 0x819398a0a9408073403187a3a0739143a471a37143717031)) = box27686_12_gram1130_run0 := by decide +kernel

private theorem box27686_12_gram1130_run : box27686_12_gram1129_left.bind (run row27686Orientation.signs 12 0x819398a0a9408073403187a3a0739143a471a37143717031) = box27686_12_gram1130_run0 :=
  box27686_12_gram1130_run0_eq

private def box27686_12_gram1130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1130_run0 0 0 1 10 (124759481587751) false).map Grid.toRows)
private def box27686_12_gram1130_left : Option (Grid 12) := box27686_12_gram1130_leftRows.map Grid.ofRows
private theorem box27686_12_gram1130_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1130_run0 0 0 1 10 (124759481587751) false = box27686_12_gram1130_left := by decide +kernel

private def box27686_12_gram1130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1130_run0 0 0 1 10 (124759481587751) true).map Grid.toRows)
private def box27686_12_gram1130_right : Option (Grid 12) := box27686_12_gram1130_rightRows.map Grid.ofRows
private theorem box27686_12_gram1130_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1130_run0 0 0 1 10 (124759481587751) true = box27686_12_gram1130_right := by decide +kernel

private def box27686_12_gram1131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1130_left.bind (run row27686Orientation.signs 11 0x87a1873181939173984084a791749783807387a184a1))).map Grid.toRows)
private def box27686_12_gram1131_run0 : Option (Grid 12) := box27686_12_gram1131_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1131_run0_eq : (box27686_12_gram1130_left.bind (run row27686Orientation.signs 11 0x87a1873181939173984084a791749783807387a184a1)) = box27686_12_gram1131_run0 := by decide +kernel

private theorem box27686_12_gram1131_run : box27686_12_gram1130_left.bind (run row27686Orientation.signs 11 0x87a1873181939173984084a791749783807387a184a1) = box27686_12_gram1131_run0 :=
  box27686_12_gram1131_run0_eq

def box27686_12_gram1131 : Tree 12 := .close 11 0x87a1873181939173984084a791749783807387a184a1
private theorem box27686_12_gram1131_checked : box27686_12_gram1131.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1130_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1131_run (by decide +kernel)

private def box27686_12_gram1132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1130_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b792b562b281973192a0a980b398b19882a752b6b265b1849174b2a397838273807387a1ba81b5718741903184909840b398b198b18481939173b781903184a09840b1989174b7939783b183807387a19840b398819384a021a0a9409840b18491749783a2735273807387a1a0518741503184a032708493819391435371403143a732a7807387a175a1a471a371))).map Grid.toRows)
private def box27686_12_gram1132_run0 : Option (Grid 12) := box27686_12_gram1132_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1132_run0_eq : (box27686_12_gram1130_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b792b562b281973192a0a980b398b19882a752b6b265b1849174b2a397838273807387a1ba81b5718741903184909840b398b198b18481939173b781903184a09840b1989174b7939783b183807387a19840b398819384a021a0a9409840b18491749783a2735273807387a1a0518741503184a032708493819391435371403143a732a7807387a175a1a471a371)) = box27686_12_gram1132_run0 := by decide +kernel

private def box27686_12_gram1132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1132_run0.bind (run row27686Orientation.signs 32 0xb265b573b273b753b792b562b281973192a0a980b398b19882a752b6b265b1849174b2a397838273807387a1ba81b5718741903184909840b398b198b18481939173b781903184a09840b1989174b7939783b1838073))).map Grid.toRows)
private def box27686_12_gram1132_run32 : Option (Grid 12) := box27686_12_gram1132_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1132_run32_eq : (box27686_12_gram1132_run0.bind (run row27686Orientation.signs 32 0xb265b573b273b753b792b562b281973192a0a980b398b19882a752b6b265b1849174b2a397838273807387a1ba81b5718741903184909840b398b198b18481939173b781903184a09840b1989174b7939783b1838073)) = box27686_12_gram1132_run32 := by decide +kernel

private def box27686_12_gram1132_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1132_run32.bind (run row27686Orientation.signs 11 0xb265b573b273b753b792b562b281973192a0a980b398))).map Grid.toRows)
private def box27686_12_gram1132_run64 : Option (Grid 12) := box27686_12_gram1132_run64Rows.map Grid.ofRows
private theorem box27686_12_gram1132_run64_eq : (box27686_12_gram1132_run32.bind (run row27686Orientation.signs 11 0xb265b573b273b753b792b562b281973192a0a980b398)) = box27686_12_gram1132_run64 := by decide +kernel

private theorem box27686_12_gram1132_run : box27686_12_gram1130_right.bind (run row27686Orientation.signs 75 0xb265b573b273b753b792b562b281973192a0a980b398b19882a752b6b265b1849174b2a397838273807387a1ba81b5718741903184909840b398b198b18481939173b781903184a09840b1989174b7939783b183807387a19840b398819384a021a0a9409840b18491749783a2735273807387a1a0518741503184a032708493819391435371403143a732a7807387a175a1a471a371) = box27686_12_gram1132_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0xb265b573b273b753b792b562b281973192a0a980b398b19882a752b6b265b1849174b2a397838273807387a1ba81b5718741903184909840b398b198b18481939173b781903184a09840b1989174b7939783b183807387a19840b398819384a021a0a9409840b18491749783a2735273807387a1a0518741503184a032708493819391435371403143a732a7807387a175a1a471a371 box27686_12_gram1132_run0_eq (run_from_eq row27686Orientation.signs 32 11 0xb265b573b273b753b792b562b281973192a0a980b398b19882a752b6b265b1849174b2a397838273807387a1ba81b5718741903184909840b398b198b18481939173b781903184a09840b1989174b7939783b1838073 box27686_12_gram1132_run32_eq (box27686_12_gram1132_run64_eq))

def box27686_12_gram1132 : Tree 12 := .close 75 0xb265b573b273b753b792b562b281973192a0a980b398b19882a752b6b265b1849174b2a397838273807387a1ba81b5718741903184909840b398b198b18481939173b781903184a09840b1989174b7939783b183807387a19840b398819384a021a0a9409840b18491749783a2735273807387a1a0518741503184a032708493819391435371403143a732a7807387a175a1a471a371
private theorem box27686_12_gram1132_checked : box27686_12_gram1132.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1130_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1132_run (by decide +kernel)

def box27686_12_gram1130 : Tree 12 := .split 12 0x819398a0a9408073403187a3a0739143a471a37143717031 1 10 (124759481587751) box27686_12_gram1131 box27686_12_gram1132
private theorem box27686_12_gram1130_checked : box27686_12_gram1130.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1129_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1130_run box27686_12_gram1130_left_eq box27686_12_gram1130_right_eq box27686_12_gram1131_checked box27686_12_gram1132_checked

private def box27686_12_gram1133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1129_right.bind (run row27686Orientation.signs 18 0x8493819398a084a0a940807391434031327084a743a787a3a073a072a471a37143717031))).map Grid.toRows)
private def box27686_12_gram1133_run0 : Option (Grid 12) := box27686_12_gram1133_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1133_run0_eq : (box27686_12_gram1129_right.bind (run row27686Orientation.signs 18 0x8493819398a084a0a940807391434031327084a743a787a3a073a072a471a37143717031)) = box27686_12_gram1133_run0 := by decide +kernel

private theorem box27686_12_gram1133_run : box27686_12_gram1129_right.bind (run row27686Orientation.signs 18 0x8493819398a084a0a940807391434031327084a743a787a3a073a072a471a37143717031) = box27686_12_gram1133_run0 :=
  box27686_12_gram1133_run0_eq

private def box27686_12_gram1133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1133_run0 0 0 1 10 (124759481587751) false).map Grid.toRows)
private def box27686_12_gram1133_left : Option (Grid 12) := box27686_12_gram1133_leftRows.map Grid.ofRows
private theorem box27686_12_gram1133_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1133_run0 0 0 1 10 (124759481587751) false = box27686_12_gram1133_left := by decide +kernel

private def box27686_12_gram1133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1133_run0 0 0 1 10 (124759481587751) true).map Grid.toRows)
private def box27686_12_gram1133_right : Option (Grid 12) := box27686_12_gram1133_rightRows.map Grid.ofRows
private theorem box27686_12_gram1133_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1133_run0 0 0 1 10 (124759481587751) true = box27686_12_gram1133_right := by decide +kernel

private def box27686_12_gram1134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1133_left.bind (run row27686Orientation.signs 32 0xb562b28182b9b198b597b19752b6b2658193b2739173b792b7819571973192a0a980a9409840b398b597b297b265b184917497838273807387a1b781957184718731903192a08490a9809840b198b597b19781939173b7819571847187419731903121a0b1849174b7939783b183807387a18471a0515031b3988193527391435371984043a791749783a273807387a175a184a1a471a371))).map Grid.toRows)
private def box27686_12_gram1134_run0 : Option (Grid 12) := box27686_12_gram1134_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1134_run0_eq : (box27686_12_gram1133_left.bind (run row27686Orientation.signs 32 0xb562b28182b9b198b597b19752b6b2658193b2739173b792b7819571973192a0a980a9409840b398b597b297b265b184917497838273807387a1b781957184718731903192a08490a9809840b198b597b19781939173b7819571847187419731903121a0b1849174b7939783b183807387a18471a0515031b3988193527391435371984043a791749783a273807387a175a184a1a471a371)) = box27686_12_gram1134_run0 := by decide +kernel

private def box27686_12_gram1134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1134_run0.bind (run row27686Orientation.signs 32 0xb562b28182b9b198b597b19752b6b2658193b2739173b792b7819571973192a0a980a9409840b398b597b297b265b184917497838273807387a1b781957184718731903192a08490a9809840b198b597b19781939173b781))).map Grid.toRows)
private def box27686_12_gram1134_run32 : Option (Grid 12) := box27686_12_gram1134_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1134_run32_eq : (box27686_12_gram1134_run0.bind (run row27686Orientation.signs 32 0xb562b28182b9b198b597b19752b6b2658193b2739173b792b7819571973192a0a980a9409840b398b597b297b265b184917497838273807387a1b781957184718731903192a08490a9809840b198b597b19781939173b781)) = box27686_12_gram1134_run32 := by decide +kernel

private def box27686_12_gram1134_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1134_run32.bind (run row27686Orientation.signs 12 0xb562b28182b9b198b597b19752b6b2658193b2739173b792))).map Grid.toRows)
private def box27686_12_gram1134_run64 : Option (Grid 12) := box27686_12_gram1134_run64Rows.map Grid.ofRows
private theorem box27686_12_gram1134_run64_eq : (box27686_12_gram1134_run32.bind (run row27686Orientation.signs 12 0xb562b28182b9b198b597b19752b6b2658193b2739173b792)) = box27686_12_gram1134_run64 := by decide +kernel

private theorem box27686_12_gram1134_run : box27686_12_gram1133_left.bind (run row27686Orientation.signs 76 0xb562b28182b9b198b597b19752b6b2658193b2739173b792b7819571973192a0a980a9409840b398b597b297b265b184917497838273807387a1b781957184718731903192a08490a9809840b198b597b19781939173b7819571847187419731903121a0b1849174b7939783b183807387a18471a0515031b3988193527391435371984043a791749783a273807387a175a184a1a471a371) = box27686_12_gram1134_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0xb562b28182b9b198b597b19752b6b2658193b2739173b792b7819571973192a0a980a9409840b398b597b297b265b184917497838273807387a1b781957184718731903192a08490a9809840b198b597b19781939173b7819571847187419731903121a0b1849174b7939783b183807387a18471a0515031b3988193527391435371984043a791749783a273807387a175a184a1a471a371 box27686_12_gram1134_run0_eq (run_from_eq row27686Orientation.signs 32 12 0xb562b28182b9b198b597b19752b6b2658193b2739173b792b7819571973192a0a980a9409840b398b597b297b265b184917497838273807387a1b781957184718731903192a08490a9809840b198b597b19781939173b781 box27686_12_gram1134_run32_eq (box27686_12_gram1134_run64_eq))

def box27686_12_gram1134 : Tree 12 := .close 76 0xb562b28182b9b198b597b19752b6b2658193b2739173b792b7819571973192a0a980a9409840b398b597b297b265b184917497838273807387a1b781957184718731903192a08490a9809840b198b597b19781939173b7819571847187419731903121a0b1849174b7939783b183807387a18471a0515031b3988193527391435371984043a791749783a273807387a175a184a1a471a371
private theorem box27686_12_gram1134_checked : box27686_12_gram1134.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1133_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1134_run (by decide +kernel)

private def box27686_12_gram1135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1133_right.bind (run row27686Orientation.signs 7 0x7653637287a1537132a775a1a371))).map Grid.toRows)
private def box27686_12_gram1135_run0 : Option (Grid 12) := box27686_12_gram1135_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1135_run0_eq : (box27686_12_gram1133_right.bind (run row27686Orientation.signs 7 0x7653637287a1537132a775a1a371)) = box27686_12_gram1135_run0 := by decide +kernel

private theorem box27686_12_gram1135_run : box27686_12_gram1133_right.bind (run row27686Orientation.signs 7 0x7653637287a1537132a775a1a371) = box27686_12_gram1135_run0 :=
  box27686_12_gram1135_run0_eq

private def box27686_12_gram1135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1135_run0 0 0 3 7 (92247434240107) false).map Grid.toRows)
private def box27686_12_gram1135_left : Option (Grid 12) := box27686_12_gram1135_leftRows.map Grid.ofRows
private theorem box27686_12_gram1135_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1135_run0 0 0 3 7 (92247434240107) false = box27686_12_gram1135_left := by decide +kernel

private def box27686_12_gram1135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1135_run0 0 0 3 7 (92247434240107) true).map Grid.toRows)
private def box27686_12_gram1135_right : Option (Grid 12) := box27686_12_gram1135_rightRows.map Grid.ofRows
private theorem box27686_12_gram1135_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1135_run0 0 0 3 7 (92247434240107) true = box27686_12_gram1135_right := by decide +kernel

private def box27686_12_gram1136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1135_left.bind (run row27686Orientation.signs 32 0x98b69675978386719571973176219840213021a761a5849381938073a653914390437692635287a184a092a0327043a732a78193a9839783a2735273807391436372a072a3715371437170313270))).map Grid.toRows)
private def box27686_12_gram1136_run0 : Option (Grid 12) := box27686_12_gram1136_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1136_run0_eq : (box27686_12_gram1135_left.bind (run row27686Orientation.signs 32 0x98b69675978386719571973176219840213021a761a5849381938073a653914390437692635287a184a092a0327043a732a78193a9839783a2735273807391436372a072a3715371437170313270)) = box27686_12_gram1136_run0 := by decide +kernel

private def box27686_12_gram1136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1136_run0.bind (run row27686Orientation.signs 7 0x98b6967597838671957197317621))).map Grid.toRows)
private def box27686_12_gram1136_run32 : Option (Grid 12) := box27686_12_gram1136_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1136_run32_eq : (box27686_12_gram1136_run0.bind (run row27686Orientation.signs 7 0x98b6967597838671957197317621)) = box27686_12_gram1136_run32 := by decide +kernel

private theorem box27686_12_gram1136_run : box27686_12_gram1135_left.bind (run row27686Orientation.signs 39 0x98b69675978386719571973176219840213021a761a5849381938073a653914390437692635287a184a092a0327043a732a78193a9839783a2735273807391436372a072a3715371437170313270) = box27686_12_gram1136_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x98b69675978386719571973176219840213021a761a5849381938073a653914390437692635287a184a092a0327043a732a78193a9839783a2735273807391436372a072a3715371437170313270 box27686_12_gram1136_run0_eq (box27686_12_gram1136_run32_eq)

def box27686_12_gram1136 : Tree 12 := .close 39 0x98b69675978386719571973176219840213021a761a5849381938073a653914390437692635287a184a092a0327043a732a78193a9839783a2735273807391436372a072a3715371437170313270
private theorem box27686_12_gram1136_checked : box27686_12_gram1136.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1135_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1136_run (by decide +kernel)

private def box27686_12_gram1137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1135_right.bind (run row27686Orientation.signs 32 0x98b686a596759783857387a195719731a621762121a761a58193a65398439143635252a1a27184a03270213043a732a721a7a2735273a07380736372a37153717031))).map Grid.toRows)
private def box27686_12_gram1137_run0 : Option (Grid 12) := box27686_12_gram1137_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1137_run0_eq : (box27686_12_gram1135_right.bind (run row27686Orientation.signs 32 0x98b686a596759783857387a195719731a621762121a761a58193a65398439143635252a1a27184a03270213043a732a721a7a2735273a07380736372a37153717031)) = box27686_12_gram1137_run0 := by decide +kernel

private def box27686_12_gram1137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1137_run0.bind (run row27686Orientation.signs 1 0x98b6))).map Grid.toRows)
private def box27686_12_gram1137_run32 : Option (Grid 12) := box27686_12_gram1137_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1137_run32_eq : (box27686_12_gram1137_run0.bind (run row27686Orientation.signs 1 0x98b6)) = box27686_12_gram1137_run32 := by decide +kernel

private theorem box27686_12_gram1137_run : box27686_12_gram1135_right.bind (run row27686Orientation.signs 33 0x98b686a596759783857387a195719731a621762121a761a58193a65398439143635252a1a27184a03270213043a732a721a7a2735273a07380736372a37153717031) = box27686_12_gram1137_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x98b686a596759783857387a195719731a621762121a761a58193a65398439143635252a1a27184a03270213043a732a721a7a2735273a07380736372a37153717031 box27686_12_gram1137_run0_eq (box27686_12_gram1137_run32_eq)

def box27686_12_gram1137 : Tree 12 := .close 33 0x98b686a596759783857387a195719731a621762121a761a58193a65398439143635252a1a27184a03270213043a732a721a7a2735273a07380736372a37153717031
private theorem box27686_12_gram1137_checked : box27686_12_gram1137.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1135_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1137_run (by decide +kernel)

def box27686_12_gram1135 : Tree 12 := .split 7 0x7653637287a1537132a775a1a371 3 7 (92247434240107) box27686_12_gram1136 box27686_12_gram1137
private theorem box27686_12_gram1135_checked : box27686_12_gram1135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1133_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1135_run box27686_12_gram1135_left_eq box27686_12_gram1135_right_eq box27686_12_gram1136_checked box27686_12_gram1137_checked

def box27686_12_gram1133 : Tree 12 := .split 18 0x8493819398a084a0a940807391434031327084a743a787a3a073a072a471a37143717031 1 10 (124759481587751) box27686_12_gram1134 box27686_12_gram1135
private theorem box27686_12_gram1133_checked : box27686_12_gram1133.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1129_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1133_run box27686_12_gram1133_left_eq box27686_12_gram1133_right_eq box27686_12_gram1134_checked box27686_12_gram1135_checked

def box27686_12_gram1129 : Tree 12 := .split 3 0x923043a7a371 1 7 (-54962565919903) box27686_12_gram1130 box27686_12_gram1133
private theorem box27686_12_gram1129_checked : box27686_12_gram1129.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1128_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1129_run box27686_12_gram1129_left_eq box27686_12_gram1129_right_eq box27686_12_gram1130_checked box27686_12_gram1133_checked

private def box27686_12_gram1138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1128_right.bind (run row27686Orientation.signs 4 0x92309541543143a7))).map Grid.toRows)
private def box27686_12_gram1138_run0 : Option (Grid 12) := box27686_12_gram1138_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1138_run0_eq : (box27686_12_gram1128_right.bind (run row27686Orientation.signs 4 0x92309541543143a7)) = box27686_12_gram1138_run0 := by decide +kernel

private theorem box27686_12_gram1138_run : box27686_12_gram1128_right.bind (run row27686Orientation.signs 4 0x92309541543143a7) = box27686_12_gram1138_run0 :=
  box27686_12_gram1138_run0_eq

private def box27686_12_gram1138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1138_run0 0 0 1 7 (-54962565919903) false).map Grid.toRows)
private def box27686_12_gram1138_left : Option (Grid 12) := box27686_12_gram1138_leftRows.map Grid.ofRows
private theorem box27686_12_gram1138_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1138_run0 0 0 1 7 (-54962565919903) false = box27686_12_gram1138_left := by decide +kernel

private def box27686_12_gram1138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1138_run0 0 0 1 7 (-54962565919903) true).map Grid.toRows)
private def box27686_12_gram1138_right : Option (Grid 12) := box27686_12_gram1138_rightRows.map Grid.ofRows
private theorem box27686_12_gram1138_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1138_run0 0 0 1 7 (-54962565919903) true = box27686_12_gram1138_right := by decide +kernel

private def box27686_12_gram1139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1138_left.bind (run row27686Orientation.signs 29 0x804384a0804384a0804384a0327021305371705150314031327084a743a787a3a273a073807375a1a471a3716371537143713271705175317031))).map Grid.toRows)
private def box27686_12_gram1139_run0 : Option (Grid 12) := box27686_12_gram1139_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1139_run0_eq : (box27686_12_gram1138_left.bind (run row27686Orientation.signs 29 0x804384a0804384a0804384a0327021305371705150314031327084a743a787a3a273a073807375a1a471a3716371537143713271705175317031)) = box27686_12_gram1139_run0 := by decide +kernel

private theorem box27686_12_gram1139_run : box27686_12_gram1138_left.bind (run row27686Orientation.signs 29 0x804384a0804384a0804384a0327021305371705150314031327084a743a787a3a273a073807375a1a471a3716371537143713271705175317031) = box27686_12_gram1139_run0 :=
  box27686_12_gram1139_run0_eq

private def box27686_12_gram1139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1139_run0 0 0 1 10 (124759481587751) false).map Grid.toRows)
private def box27686_12_gram1139_left : Option (Grid 12) := box27686_12_gram1139_leftRows.map Grid.ofRows
private theorem box27686_12_gram1139_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1139_run0 0 0 1 10 (124759481587751) false = box27686_12_gram1139_left := by decide +kernel

private def box27686_12_gram1139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1139_run0 0 0 1 10 (124759481587751) true).map Grid.toRows)
private def box27686_12_gram1139_right : Option (Grid 12) := box27686_12_gram1139_rightRows.map Grid.ofRows
private theorem box27686_12_gram1139_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1139_run0 0 0 1 10 (124759481587751) true = box27686_12_gram1139_right := by decide +kernel

private def box27686_12_gram1140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1139_left.bind (run row27686Orientation.signs 17 0x93a8a398a351a980a9409840a084537184a08490807387a175a1a471a05187a09840))).map Grid.toRows)
private def box27686_12_gram1140_run0 : Option (Grid 12) := box27686_12_gram1140_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1140_run0_eq : (box27686_12_gram1139_left.bind (run row27686Orientation.signs 17 0x93a8a398a351a980a9409840a084537184a08490807387a175a1a471a05187a09840)) = box27686_12_gram1140_run0 := by decide +kernel

private theorem box27686_12_gram1140_run : box27686_12_gram1139_left.bind (run row27686Orientation.signs 17 0x93a8a398a351a980a9409840a084537184a08490807387a175a1a471a05187a09840) = box27686_12_gram1140_run0 :=
  box27686_12_gram1140_run0_eq

def box27686_12_gram1140 : Tree 12 := .close 17 0x93a8a398a351a980a9409840a084537184a08490807387a175a1a471a05187a09840
private theorem box27686_12_gram1140_checked : box27686_12_gram1140.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1139_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1140_run (by decide +kernel)

private def box27686_12_gram1141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1139_right.bind (run row27686Orientation.signs 32 0x216552736182826182a0213086b996b832a761a596a38193a6539843914380436352a3514351862184a082a03270a940632043a781935273a073914380436072615254715371a271a4514351705154314031602184a032a09840a340213043a732a7a675a3755273a073804375a154a1a471a371a271a05184a0))).map Grid.toRows)
private def box27686_12_gram1141_run0 : Option (Grid 12) := box27686_12_gram1141_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1141_run0_eq : (box27686_12_gram1139_right.bind (run row27686Orientation.signs 32 0x216552736182826182a0213086b996b832a761a596a38193a6539843914380436352a3514351862184a082a03270a940632043a781935273a073914380436072615254715371a271a4514351705154314031602184a032a09840a340213043a732a7a675a3755273a073804375a154a1a471a371a271a05184a0)) = box27686_12_gram1141_run0 := by decide +kernel

private def box27686_12_gram1141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1141_run0.bind (run row27686Orientation.signs 29 0x216552736182826182a0213086b996b832a761a596a38193a6539843914380436352a3514351862184a082a03270a940632043a781935273a073))).map Grid.toRows)
private def box27686_12_gram1141_run32 : Option (Grid 12) := box27686_12_gram1141_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1141_run32_eq : (box27686_12_gram1141_run0.bind (run row27686Orientation.signs 29 0x216552736182826182a0213086b996b832a761a596a38193a6539843914380436352a3514351862184a082a03270a940632043a781935273a073)) = box27686_12_gram1141_run32 := by decide +kernel

private theorem box27686_12_gram1141_run : box27686_12_gram1139_right.bind (run row27686Orientation.signs 61 0x216552736182826182a0213086b996b832a761a596a38193a6539843914380436352a3514351862184a082a03270a940632043a781935273a073914380436072615254715371a271a4514351705154314031602184a032a09840a340213043a732a7a675a3755273a073804375a154a1a471a371a271a05184a0) = box27686_12_gram1141_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x216552736182826182a0213086b996b832a761a596a38193a6539843914380436352a3514351862184a082a03270a940632043a781935273a073914380436072615254715371a271a4514351705154314031602184a032a09840a340213043a732a7a675a3755273a073804375a154a1a471a371a271a05184a0 box27686_12_gram1141_run0_eq (box27686_12_gram1141_run32_eq)

def box27686_12_gram1141 : Tree 12 := .close 61 0x216552736182826182a0213086b996b832a761a596a38193a6539843914380436352a3514351862184a082a03270a940632043a781935273a073914380436072615254715371a271a4514351705154314031602184a032a09840a340213043a732a7a675a3755273a073804375a154a1a471a371a271a05184a0
private theorem box27686_12_gram1141_checked : box27686_12_gram1141.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1139_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1141_run (by decide +kernel)

def box27686_12_gram1139 : Tree 12 := .split 29 0x804384a0804384a0804384a0327021305371705150314031327084a743a787a3a273a073807375a1a471a3716371537143713271705175317031 1 10 (124759481587751) box27686_12_gram1140 box27686_12_gram1141
private theorem box27686_12_gram1139_checked : box27686_12_gram1139.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1138_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1139_run box27686_12_gram1139_left_eq box27686_12_gram1139_right_eq box27686_12_gram1140_checked box27686_12_gram1141_checked

private def box27686_12_gram1142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1138_right.bind (run row27686Orientation.signs 8 0x327084a732a787a3a2738073a3717031))).map Grid.toRows)
private def box27686_12_gram1142_run0 : Option (Grid 12) := box27686_12_gram1142_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1142_run0_eq : (box27686_12_gram1138_right.bind (run row27686Orientation.signs 8 0x327084a732a787a3a2738073a3717031)) = box27686_12_gram1142_run0 := by decide +kernel

private theorem box27686_12_gram1142_run : box27686_12_gram1138_right.bind (run row27686Orientation.signs 8 0x327084a732a787a3a2738073a3717031) = box27686_12_gram1142_run0 :=
  box27686_12_gram1142_run0_eq

private def box27686_12_gram1142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1142_run0 0 0 1 10 (124759481587751) false).map Grid.toRows)
private def box27686_12_gram1142_left : Option (Grid 12) := box27686_12_gram1142_leftRows.map Grid.ofRows
private theorem box27686_12_gram1142_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1142_run0 0 0 1 10 (124759481587751) false = box27686_12_gram1142_left := by decide +kernel

private def box27686_12_gram1142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1142_run0 0 0 1 10 (124759481587751) true).map Grid.toRows)
private def box27686_12_gram1142_right : Option (Grid 12) := box27686_12_gram1142_rightRows.map Grid.ofRows
private theorem box27686_12_gram1142_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1142_run0 0 0 1 10 (124759481587751) true = box27686_12_gram1142_right := by decide +kernel

private def box27686_12_gram1143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1142_left.bind (run row27686Orientation.signs 14 0xa2719840213084a0327091437051403143a7a07387a175a1a471a051))).map Grid.toRows)
private def box27686_12_gram1143_run0 : Option (Grid 12) := box27686_12_gram1143_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1143_run0_eq : (box27686_12_gram1142_left.bind (run row27686Orientation.signs 14 0xa2719840213084a0327091437051403143a7a07387a175a1a471a051)) = box27686_12_gram1143_run0 := by decide +kernel

private theorem box27686_12_gram1143_run : box27686_12_gram1142_left.bind (run row27686Orientation.signs 14 0xa2719840213084a0327091437051403143a7a07387a175a1a471a051) = box27686_12_gram1143_run0 :=
  box27686_12_gram1143_run0_eq

private def box27686_12_gram1143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1143_run0 0 0 3 7 (104241306060472) false).map Grid.toRows)
private def box27686_12_gram1143_left : Option (Grid 12) := box27686_12_gram1143_leftRows.map Grid.ofRows
private theorem box27686_12_gram1143_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1143_run0 0 0 3 7 (104241306060472) false = box27686_12_gram1143_left := by decide +kernel

private def box27686_12_gram1143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1143_run0 0 0 3 7 (104241306060472) true).map Grid.toRows)
private def box27686_12_gram1143_right : Option (Grid 12) := box27686_12_gram1143_rightRows.map Grid.ofRows
private theorem box27686_12_gram1143_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1143_run0 0 0 3 7 (104241306060472) true = box27686_12_gram1143_right := by decide +kernel

private def box27686_12_gram1144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1143_left.bind (run row27686Orientation.signs 32 0x8642428164718261762184a0648086b996b842a761a58193a65376929672647263529731862192a082a0a980a480984021306320917484939783a27382735273807390437692615287a152a197414031602184a092a042a03270a940213043a732a78193a9835273a07380739143a0726072a3715371437170313270))).map Grid.toRows)
private def box27686_12_gram1144_run0 : Option (Grid 12) := box27686_12_gram1144_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1144_run0_eq : (box27686_12_gram1143_left.bind (run row27686Orientation.signs 32 0x8642428164718261762184a0648086b996b842a761a58193a65376929672647263529731862192a082a0a980a480984021306320917484939783a27382735273807390437692615287a152a197414031602184a092a042a03270a940213043a732a78193a9835273a07380739143a0726072a3715371437170313270)) = box27686_12_gram1144_run0 := by decide +kernel

private def box27686_12_gram1144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1144_run0.bind (run row27686Orientation.signs 30 0x8642428164718261762184a0648086b996b842a761a58193a65376929672647263529731862192a082a0a980a480984021306320917484939783a273))).map Grid.toRows)
private def box27686_12_gram1144_run32 : Option (Grid 12) := box27686_12_gram1144_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1144_run32_eq : (box27686_12_gram1144_run0.bind (run row27686Orientation.signs 30 0x8642428164718261762184a0648086b996b842a761a58193a65376929672647263529731862192a082a0a980a480984021306320917484939783a273)) = box27686_12_gram1144_run32 := by decide +kernel

private theorem box27686_12_gram1144_run : box27686_12_gram1143_left.bind (run row27686Orientation.signs 62 0x8642428164718261762184a0648086b996b842a761a58193a65376929672647263529731862192a082a0a980a480984021306320917484939783a27382735273807390437692615287a152a197414031602184a092a042a03270a940213043a732a78193a9835273a07380739143a0726072a3715371437170313270) = box27686_12_gram1144_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x8642428164718261762184a0648086b996b842a761a58193a65376929672647263529731862192a082a0a980a480984021306320917484939783a27382735273807390437692615287a152a197414031602184a092a042a03270a940213043a732a78193a9835273a07380739143a0726072a3715371437170313270 box27686_12_gram1144_run0_eq (box27686_12_gram1144_run32_eq)

def box27686_12_gram1144 : Tree 12 := .close 62 0x8642428164718261762184a0648086b996b842a761a58193a65376929672647263529731862192a082a0a980a480984021306320917484939783a27382735273807390437692615287a152a197414031602184a092a042a03270a940213043a732a78193a9835273a07380739143a0726072a3715371437170313270
private theorem box27686_12_gram1144_checked : box27686_12_gram1144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1143_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1144_run (by decide +kernel)

private def box27686_12_gram1145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1143_right.bind (run row27686Orientation.signs 32 0x98b6967586759783857387a1873186217621213081939843914376929672615252a184a092a082a0a9803270a9409840213043a732a797835273a07380739571a371537197317031))).map Grid.toRows)
private def box27686_12_gram1145_run0 : Option (Grid 12) := box27686_12_gram1145_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1145_run0_eq : (box27686_12_gram1143_right.bind (run row27686Orientation.signs 32 0x98b6967586759783857387a1873186217621213081939843914376929672615252a184a092a082a0a9803270a9409840213043a732a797835273a07380739571a371537197317031)) = box27686_12_gram1145_run0 := by decide +kernel

private def box27686_12_gram1145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1145_run0.bind (run row27686Orientation.signs 4 0x98b6967586759783))).map Grid.toRows)
private def box27686_12_gram1145_run32 : Option (Grid 12) := box27686_12_gram1145_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1145_run32_eq : (box27686_12_gram1145_run0.bind (run row27686Orientation.signs 4 0x98b6967586759783)) = box27686_12_gram1145_run32 := by decide +kernel

private theorem box27686_12_gram1145_run : box27686_12_gram1143_right.bind (run row27686Orientation.signs 36 0x98b6967586759783857387a1873186217621213081939843914376929672615252a184a092a082a0a9803270a9409840213043a732a797835273a07380739571a371537197317031) = box27686_12_gram1145_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x98b6967586759783857387a1873186217621213081939843914376929672615252a184a092a082a0a9803270a9409840213043a732a797835273a07380739571a371537197317031 box27686_12_gram1145_run0_eq (box27686_12_gram1145_run32_eq)

def box27686_12_gram1145 : Tree 12 := .close 36 0x98b6967586759783857387a1873186217621213081939843914376929672615252a184a092a082a0a9803270a9409840213043a732a797835273a07380739571a371537197317031
private theorem box27686_12_gram1145_checked : box27686_12_gram1145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1143_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1145_run (by decide +kernel)

def box27686_12_gram1143 : Tree 12 := .split 14 0xa2719840213084a0327091437051403143a7a07387a175a1a471a051 3 7 (104241306060472) box27686_12_gram1144 box27686_12_gram1145
private theorem box27686_12_gram1143_checked : box27686_12_gram1143.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1142_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1143_run box27686_12_gram1143_left_eq box27686_12_gram1143_right_eq box27686_12_gram1144_checked box27686_12_gram1145_checked

private def box27686_12_gram1146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1142_right.bind (run row27686Orientation.signs 32 0x98b69675867598a397a387a385a3a98385739543a372867185717621a321a9402130321021a761a59571a271a62198402130321021a780739753914354715371a271403184a0213043a732a761a587a3a07375a1a471a371a051))).map Grid.toRows)
private def box27686_12_gram1146_run0 : Option (Grid 12) := box27686_12_gram1146_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1146_run0_eq : (box27686_12_gram1142_right.bind (run row27686Orientation.signs 32 0x98b69675867598a397a387a385a3a98385739543a372867185717621a321a9402130321021a761a59571a271a62198402130321021a780739753914354715371a271403184a0213043a732a761a587a3a07375a1a471a371a051)) = box27686_12_gram1146_run0 := by decide +kernel

private def box27686_12_gram1146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1146_run0.bind (run row27686Orientation.signs 13 0x98b69675867598a397a387a385a3a98385739543a37286718571))).map Grid.toRows)
private def box27686_12_gram1146_run32 : Option (Grid 12) := box27686_12_gram1146_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1146_run32_eq : (box27686_12_gram1146_run0.bind (run row27686Orientation.signs 13 0x98b69675867598a397a387a385a3a98385739543a37286718571)) = box27686_12_gram1146_run32 := by decide +kernel

private theorem box27686_12_gram1146_run : box27686_12_gram1142_right.bind (run row27686Orientation.signs 45 0x98b69675867598a397a387a385a3a98385739543a372867185717621a321a9402130321021a761a59571a271a62198402130321021a780739753914354715371a271403184a0213043a732a761a587a3a07375a1a471a371a051) = box27686_12_gram1146_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x98b69675867598a397a387a385a3a98385739543a372867185717621a321a9402130321021a761a59571a271a62198402130321021a780739753914354715371a271403184a0213043a732a761a587a3a07375a1a471a371a051 box27686_12_gram1146_run0_eq (box27686_12_gram1146_run32_eq)

def box27686_12_gram1146 : Tree 12 := .close 45 0x98b69675867598a397a387a385a3a98385739543a372867185717621a321a9402130321021a761a59571a271a62198402130321021a780739753914354715371a271403184a0213043a732a761a587a3a07375a1a471a371a051
private theorem box27686_12_gram1146_checked : box27686_12_gram1146.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1142_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1146_run (by decide +kernel)

def box27686_12_gram1142 : Tree 12 := .split 8 0x327084a732a787a3a2738073a3717031 1 10 (124759481587751) box27686_12_gram1143 box27686_12_gram1146
private theorem box27686_12_gram1142_checked : box27686_12_gram1142.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1138_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1142_run box27686_12_gram1142_left_eq box27686_12_gram1142_right_eq box27686_12_gram1143_checked box27686_12_gram1146_checked

def box27686_12_gram1138 : Tree 12 := .split 4 0x92309541543143a7 1 7 (-54962565919903) box27686_12_gram1139 box27686_12_gram1142
private theorem box27686_12_gram1138_checked : box27686_12_gram1138.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1128_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1138_run box27686_12_gram1138_left_eq box27686_12_gram1138_right_eq box27686_12_gram1139_checked box27686_12_gram1142_checked

def box27686_12_gram1128 : Tree 12 := .split 4 0xa051507375a1a471 3 7 (98244370150290) box27686_12_gram1129 box27686_12_gram1138
private theorem box27686_12_gram1128_checked : box27686_12_gram1128.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1127_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1128_run box27686_12_gram1128_left_eq box27686_12_gram1128_right_eq box27686_12_gram1129_checked box27686_12_gram1138_checked

private def box27686_12_gram1147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1127_right.bind (run row27686Orientation.signs 2 0x61a575a1))).map Grid.toRows)
private def box27686_12_gram1147_run0 : Option (Grid 12) := box27686_12_gram1147_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1147_run0_eq : (box27686_12_gram1127_right.bind (run row27686Orientation.signs 2 0x61a575a1)) = box27686_12_gram1147_run0 := by decide +kernel

private theorem box27686_12_gram1147_run : box27686_12_gram1127_right.bind (run row27686Orientation.signs 2 0x61a575a1) = box27686_12_gram1147_run0 :=
  box27686_12_gram1147_run0_eq

private def box27686_12_gram1147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1147_run0 0 0 3 7 (98244370150290) false).map Grid.toRows)
private def box27686_12_gram1147_left : Option (Grid 12) := box27686_12_gram1147_leftRows.map Grid.ofRows
private theorem box27686_12_gram1147_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1147_run0 0 0 3 7 (98244370150290) false = box27686_12_gram1147_left := by decide +kernel

private def box27686_12_gram1147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1147_run0 0 0 3 7 (98244370150290) true).map Grid.toRows)
private def box27686_12_gram1147_right : Option (Grid 12) := box27686_12_gram1147_rightRows.map Grid.ofRows
private theorem box27686_12_gram1147_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1147_run0 0 0 3 7 (98244370150290) true = box27686_12_gram1147_right := by decide +kernel

private def box27686_12_gram1148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1147_left.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_12_gram1148_run0 : Option (Grid 12) := box27686_12_gram1148_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1148_run0_eq : (box27686_12_gram1147_left.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_12_gram1148_run0 := by decide +kernel

private theorem box27686_12_gram1148_run : box27686_12_gram1147_left.bind (run row27686Orientation.signs 2 0x32707031) = box27686_12_gram1148_run0 :=
  box27686_12_gram1148_run0_eq

private def box27686_12_gram1148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1148_run0 0 0 1 7 (-54962565919903) false).map Grid.toRows)
private def box27686_12_gram1148_left : Option (Grid 12) := box27686_12_gram1148_leftRows.map Grid.ofRows
private theorem box27686_12_gram1148_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1148_run0 0 0 1 7 (-54962565919903) false = box27686_12_gram1148_left := by decide +kernel

private def box27686_12_gram1148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1148_run0 0 0 1 7 (-54962565919903) true).map Grid.toRows)
private def box27686_12_gram1148_right : Option (Grid 12) := box27686_12_gram1148_rightRows.map Grid.ofRows
private theorem box27686_12_gram1148_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1148_run0 0 0 1 7 (-54962565919903) true = box27686_12_gram1148_right := by decide +kernel

private def box27686_12_gram1149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1148_left.bind (run row27686Orientation.signs 20 0xa273a3725031327021305371a2717051954197313270213032a7a273504375a15471a37143717031))).map Grid.toRows)
private def box27686_12_gram1149_run0 : Option (Grid 12) := box27686_12_gram1149_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1149_run0_eq : (box27686_12_gram1148_left.bind (run row27686Orientation.signs 20 0xa273a3725031327021305371a2717051954197313270213032a7a273504375a15471a37143717031)) = box27686_12_gram1149_run0 := by decide +kernel

private theorem box27686_12_gram1149_run : box27686_12_gram1148_left.bind (run row27686Orientation.signs 20 0xa273a3725031327021305371a2717051954197313270213032a7a273504375a15471a37143717031) = box27686_12_gram1149_run0 :=
  box27686_12_gram1149_run0_eq

private def box27686_12_gram1149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1149_run0 0 0 1 10 (148025120143701) false).map Grid.toRows)
private def box27686_12_gram1149_left : Option (Grid 12) := box27686_12_gram1149_leftRows.map Grid.ofRows
private theorem box27686_12_gram1149_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1149_run0 0 0 1 10 (148025120143701) false = box27686_12_gram1149_left := by decide +kernel

private def box27686_12_gram1149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1149_run0 0 0 1 10 (148025120143701) true).map Grid.toRows)
private def box27686_12_gram1149_right : Option (Grid 12) := box27686_12_gram1149_rightRows.map Grid.ofRows
private theorem box27686_12_gram1149_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1149_run0 0 0 1 10 (148025120143701) true = box27686_12_gram1149_right := by decide +kernel

private def box27686_12_gram1150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1149_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675984395718621762198a084a082a09740213061a584938193807395439143547153714031a62198a0a94043a761a587a380a375a182a1a471a371a271a051a621))).map Grid.toRows)
private def box27686_12_gram1150_run0 : Option (Grid 12) := box27686_12_gram1150_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1150_run0_eq : (box27686_12_gram1149_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675984395718621762198a084a082a09740213061a584938193807395439143547153714031a62198a0a94043a761a587a380a375a182a1a471a371a271a051a621)) = box27686_12_gram1150_run0 := by decide +kernel

private def box27686_12_gram1150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1150_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69675))).map Grid.toRows)
private def box27686_12_gram1150_run32 : Option (Grid 12) := box27686_12_gram1150_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1150_run32_eq : (box27686_12_gram1150_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69675)) = box27686_12_gram1150_run32 := by decide +kernel

private theorem box27686_12_gram1150_run : box27686_12_gram1149_left.bind (run row27686Orientation.signs 36 0x86b996b898b69675984395718621762198a084a082a09740213061a584938193807395439143547153714031a62198a0a94043a761a587a380a375a182a1a471a371a271a051a621) = box27686_12_gram1150_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x86b996b898b69675984395718621762198a084a082a09740213061a584938193807395439143547153714031a62198a0a94043a761a587a380a375a182a1a471a371a271a051a621 box27686_12_gram1150_run0_eq (box27686_12_gram1150_run32_eq)

def box27686_12_gram1150 : Tree 12 := .close 36 0x86b996b898b69675984395718621762198a084a082a09740213061a584938193807395439143547153714031a62198a0a94043a761a587a380a375a182a1a471a371a271a051a621
private theorem box27686_12_gram1150_checked : box27686_12_gram1150.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1149_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1150_run (by decide +kernel)

private def box27686_12_gram1151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1149_right.bind (run row27686Orientation.signs 11 0x724142312130321021744231213042a732a7a471a371))).map Grid.toRows)
private def box27686_12_gram1151_run0 : Option (Grid 12) := box27686_12_gram1151_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1151_run0_eq : (box27686_12_gram1149_right.bind (run row27686Orientation.signs 11 0x724142312130321021744231213042a732a7a471a371)) = box27686_12_gram1151_run0 := by decide +kernel

private theorem box27686_12_gram1151_run : box27686_12_gram1149_right.bind (run row27686Orientation.signs 11 0x724142312130321021744231213042a732a7a471a371) = box27686_12_gram1151_run0 :=
  box27686_12_gram1151_run0_eq

def box27686_12_gram1151 : Tree 12 := .close 11 0x724142312130321021744231213042a732a7a471a371
private theorem box27686_12_gram1151_checked : box27686_12_gram1151.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1149_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1151_run (by decide +kernel)

def box27686_12_gram1149 : Tree 12 := .split 20 0xa273a3725031327021305371a2717051954197313270213032a7a273504375a15471a37143717031 1 10 (148025120143701) box27686_12_gram1150 box27686_12_gram1151
private theorem box27686_12_gram1149_checked : box27686_12_gram1149.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1148_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1149_run box27686_12_gram1149_left_eq box27686_12_gram1149_right_eq box27686_12_gram1150_checked box27686_12_gram1151_checked

private def box27686_12_gram1152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1148_right.bind (run row27686Orientation.signs 22 0xa372a271a3212130321032a721a7a273a372a3212130321021a7a273a372a2713270213032a7a273a3717031))).map Grid.toRows)
private def box27686_12_gram1152_run0 : Option (Grid 12) := box27686_12_gram1152_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1152_run0_eq : (box27686_12_gram1148_right.bind (run row27686Orientation.signs 22 0xa372a271a3212130321032a721a7a273a372a3212130321021a7a273a372a2713270213032a7a273a3717031)) = box27686_12_gram1152_run0 := by decide +kernel

private theorem box27686_12_gram1152_run : box27686_12_gram1148_right.bind (run row27686Orientation.signs 22 0xa372a271a3212130321032a721a7a273a372a3212130321021a7a273a372a2713270213032a7a273a3717031) = box27686_12_gram1152_run0 :=
  box27686_12_gram1152_run0_eq

def box27686_12_gram1152 : Tree 12 := .close 22 0xa372a271a3212130321032a721a7a273a372a3212130321021a7a273a372a2713270213032a7a273a3717031
private theorem box27686_12_gram1152_checked : box27686_12_gram1152.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1148_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1152_run (by decide +kernel)

def box27686_12_gram1148 : Tree 12 := .split 2 0x32707031 1 7 (-54962565919903) box27686_12_gram1149 box27686_12_gram1152
private theorem box27686_12_gram1148_checked : box27686_12_gram1148.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1147_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1148_run box27686_12_gram1148_left_eq box27686_12_gram1148_right_eq box27686_12_gram1149_checked box27686_12_gram1152_checked

private def box27686_12_gram1153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1147_right.bind (run row27686Orientation.signs 7 0x21303210213032a7a2735073a371))).map Grid.toRows)
private def box27686_12_gram1153_run0 : Option (Grid 12) := box27686_12_gram1153_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1153_run0_eq : (box27686_12_gram1147_right.bind (run row27686Orientation.signs 7 0x21303210213032a7a2735073a371)) = box27686_12_gram1153_run0 := by decide +kernel

private theorem box27686_12_gram1153_run : box27686_12_gram1147_right.bind (run row27686Orientation.signs 7 0x21303210213032a7a2735073a371) = box27686_12_gram1153_run0 :=
  box27686_12_gram1153_run0_eq

private def box27686_12_gram1153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1153_run0 0 0 1 7 (-54962565919903) false).map Grid.toRows)
private def box27686_12_gram1153_left : Option (Grid 12) := box27686_12_gram1153_leftRows.map Grid.ofRows
private theorem box27686_12_gram1153_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1153_run0 0 0 1 7 (-54962565919903) false = box27686_12_gram1153_left := by decide +kernel

private def box27686_12_gram1153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1153_run0 0 0 1 7 (-54962565919903) true).map Grid.toRows)
private def box27686_12_gram1153_right : Option (Grid 12) := box27686_12_gram1153_rightRows.map Grid.ofRows
private theorem box27686_12_gram1153_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1153_run0 0 0 1 7 (-54962565919903) true = box27686_12_gram1153_right := by decide +kernel

private def box27686_12_gram1154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1153_left.bind (run row27686Orientation.signs 31 0x7241423143212130321043a742a732a721744271a451a3515431213043a742a7a37575a1a4715371a45154314231327032a7a17575a1a371437170517531))).map Grid.toRows)
private def box27686_12_gram1154_run0 : Option (Grid 12) := box27686_12_gram1154_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1154_run0_eq : (box27686_12_gram1153_left.bind (run row27686Orientation.signs 31 0x7241423143212130321043a742a732a721744271a451a3515431213043a742a7a37575a1a4715371a45154314231327032a7a17575a1a371437170517531)) = box27686_12_gram1154_run0 := by decide +kernel

private theorem box27686_12_gram1154_run : box27686_12_gram1153_left.bind (run row27686Orientation.signs 31 0x7241423143212130321043a742a732a721744271a451a3515431213043a742a7a37575a1a4715371a45154314231327032a7a17575a1a371437170517531) = box27686_12_gram1154_run0 :=
  box27686_12_gram1154_run0_eq

def box27686_12_gram1154 : Tree 12 := .close 31 0x7241423143212130321043a742a732a721744271a451a3515431213043a742a7a37575a1a4715371a45154314231327032a7a17575a1a371437170517531
private theorem box27686_12_gram1154_checked : box27686_12_gram1154.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1153_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1154_run (by decide +kernel)

private def box27686_12_gram1155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1153_right.bind (run row27686Orientation.signs 10 0x321021a7a273a3722130321032a721a7a371a271))).map Grid.toRows)
private def box27686_12_gram1155_run0 : Option (Grid 12) := box27686_12_gram1155_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1155_run0_eq : (box27686_12_gram1153_right.bind (run row27686Orientation.signs 10 0x321021a7a273a3722130321032a721a7a371a271)) = box27686_12_gram1155_run0 := by decide +kernel

private theorem box27686_12_gram1155_run : box27686_12_gram1153_right.bind (run row27686Orientation.signs 10 0x321021a7a273a3722130321032a721a7a371a271) = box27686_12_gram1155_run0 :=
  box27686_12_gram1155_run0_eq

def box27686_12_gram1155 : Tree 12 := .close 10 0x321021a7a273a3722130321032a721a7a371a271
private theorem box27686_12_gram1155_checked : box27686_12_gram1155.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1153_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1155_run (by decide +kernel)

def box27686_12_gram1153 : Tree 12 := .split 7 0x21303210213032a7a2735073a371 1 7 (-54962565919903) box27686_12_gram1154 box27686_12_gram1155
private theorem box27686_12_gram1153_checked : box27686_12_gram1153.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1147_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1153_run box27686_12_gram1153_left_eq box27686_12_gram1153_right_eq box27686_12_gram1154_checked box27686_12_gram1155_checked

def box27686_12_gram1147 : Tree 12 := .split 2 0x61a575a1 3 7 (98244370150290) box27686_12_gram1148 box27686_12_gram1153
private theorem box27686_12_gram1147_checked : box27686_12_gram1147.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1127_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1147_run box27686_12_gram1147_left_eq box27686_12_gram1147_right_eq box27686_12_gram1148_checked box27686_12_gram1153_checked

def box27686_12_gram1127 : Tree 12 := .split 1 0x7031 1 10 (136392300865726) box27686_12_gram1128 box27686_12_gram1147
theorem box27686_12_gram1127_checked : box27686_12_gram1127.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1126_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1127_run box27686_12_gram1127_left_eq box27686_12_gram1127_right_eq box27686_12_gram1128_checked box27686_12_gram1147_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
