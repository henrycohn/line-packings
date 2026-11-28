module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_16_gram1227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1226_left.bind (run row27686Orientation.signs 3 0xa051507375a1))).map Grid.toRows)
private def box27686_16_gram1227_run0 : Option (Grid 12) := box27686_16_gram1227_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1227_run0_eq : (box27686_16_gram1226_left.bind (run row27686Orientation.signs 3 0xa051507375a1)) = box27686_16_gram1227_run0 := by decide +kernel

private theorem box27686_16_gram1227_run : box27686_16_gram1226_left.bind (run row27686Orientation.signs 3 0xa051507375a1) = box27686_16_gram1227_run0 :=
  box27686_16_gram1227_run0_eq

private def box27686_16_gram1227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1227_run0 0 0 3 7 (75615993679327) false).map Grid.toRows)
private def box27686_16_gram1227_left : Option (Grid 12) := box27686_16_gram1227_leftRows.map Grid.ofRows
private theorem box27686_16_gram1227_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1227_run0 0 0 3 7 (75615993679327) false = box27686_16_gram1227_left := by decide +kernel

private def box27686_16_gram1227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1227_run0 0 0 3 7 (75615993679327) true).map Grid.toRows)
private def box27686_16_gram1227_right : Option (Grid 12) := box27686_16_gram1227_rightRows.map Grid.ofRows
private theorem box27686_16_gram1227_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1227_run0 0 0 3 7 (75615993679327) true = box27686_16_gram1227_right := by decide +kernel

private def box27686_16_gram1228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1227_left.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
private def box27686_16_gram1228_run0 : Option (Grid 12) := box27686_16_gram1228_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1228_run0_eq : (box27686_16_gram1227_left.bind (run row27686Orientation.signs 1 0x9230)) = box27686_16_gram1228_run0 := by decide +kernel

private theorem box27686_16_gram1228_run : box27686_16_gram1227_left.bind (run row27686Orientation.signs 1 0x9230) = box27686_16_gram1228_run0 :=
  box27686_16_gram1228_run0_eq

private def box27686_16_gram1228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1228_run0 0 0 1 7 (-79948863757265) false).map Grid.toRows)
private def box27686_16_gram1228_left : Option (Grid 12) := box27686_16_gram1228_leftRows.map Grid.ofRows
private theorem box27686_16_gram1228_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1228_run0 0 0 1 7 (-79948863757265) false = box27686_16_gram1228_left := by decide +kernel

private def box27686_16_gram1228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1228_run0 0 0 1 7 (-79948863757265) true).map Grid.toRows)
private def box27686_16_gram1228_right : Option (Grid 12) := box27686_16_gram1228_rightRows.map Grid.ofRows
private theorem box27686_16_gram1228_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1228_run0 0 0 1 7 (-79948863757265) true = box27686_16_gram1228_right := by decide +kernel

private def box27686_16_gram1229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1228_left.bind (run row27686Orientation.signs 22 0x849381939873807398a0a9409840974087a38493a0738073a341403184a787a391739143a471a37143717031))).map Grid.toRows)
private def box27686_16_gram1229_run0 : Option (Grid 12) := box27686_16_gram1229_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1229_run0_eq : (box27686_16_gram1228_left.bind (run row27686Orientation.signs 22 0x849381939873807398a0a9409840974087a38493a0738073a341403184a787a391739143a471a37143717031)) = box27686_16_gram1229_run0 := by decide +kernel

private theorem box27686_16_gram1229_run : box27686_16_gram1228_left.bind (run row27686Orientation.signs 22 0x849381939873807398a0a9409840974087a38493a0738073a341403184a787a391739143a471a37143717031) = box27686_16_gram1229_run0 :=
  box27686_16_gram1229_run0_eq

private def box27686_16_gram1229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1229_run0 0 0 1 10 (126123127244601) false).map Grid.toRows)
private def box27686_16_gram1229_left : Option (Grid 12) := box27686_16_gram1229_leftRows.map Grid.ofRows
private theorem box27686_16_gram1229_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1229_run0 0 0 1 10 (126123127244601) false = box27686_16_gram1229_left := by decide +kernel

private def box27686_16_gram1229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1229_run0 0 0 1 10 (126123127244601) true).map Grid.toRows)
private def box27686_16_gram1229_right : Option (Grid 12) := box27686_16_gram1229_rightRows.map Grid.ofRows
private theorem box27686_16_gram1229_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1229_run0 0 0 1 10 (126123127244601) true = box27686_16_gram1229_right := by decide +kernel

private def box27686_16_gram1230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1229_left.bind (run row27686Orientation.signs 6 0xa084807387a184a1a47184a0))).map Grid.toRows)
private def box27686_16_gram1230_run0 : Option (Grid 12) := box27686_16_gram1230_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1230_run0_eq : (box27686_16_gram1229_left.bind (run row27686Orientation.signs 6 0xa084807387a184a1a47184a0)) = box27686_16_gram1230_run0 := by decide +kernel

private theorem box27686_16_gram1230_run : box27686_16_gram1229_left.bind (run row27686Orientation.signs 6 0xa084807387a184a1a47184a0) = box27686_16_gram1230_run0 :=
  box27686_16_gram1230_run0_eq

def box27686_16_gram1230 : Tree 12 := .close 6 0xa084807387a184a1a47184a0
private theorem box27686_16_gram1230_checked : box27686_16_gram1230.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1229_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1230_run (by decide +kernel)

private def box27686_16_gram1231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1229_right.bind (run row27686Orientation.signs 15 0xa094908484a0a4908490a980984090a880a4a084807387a1a471a05184a0))).map Grid.toRows)
private def box27686_16_gram1231_run0 : Option (Grid 12) := box27686_16_gram1231_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1231_run0_eq : (box27686_16_gram1229_right.bind (run row27686Orientation.signs 15 0xa094908484a0a4908490a980984090a880a4a084807387a1a471a05184a0)) = box27686_16_gram1231_run0 := by decide +kernel

private theorem box27686_16_gram1231_run : box27686_16_gram1229_right.bind (run row27686Orientation.signs 15 0xa094908484a0a4908490a980984090a880a4a084807387a1a471a05184a0) = box27686_16_gram1231_run0 :=
  box27686_16_gram1231_run0_eq

def box27686_16_gram1231 : Tree 12 := .close 15 0xa094908484a0a4908490a980984090a880a4a084807387a1a471a05184a0
private theorem box27686_16_gram1231_checked : box27686_16_gram1231.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1229_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1231_run (by decide +kernel)

def box27686_16_gram1229 : Tree 12 := .split 22 0x849381939873807398a0a9409840974087a38493a0738073a341403184a787a391739143a471a37143717031 1 10 (126123127244601) box27686_16_gram1230 box27686_16_gram1231
private theorem box27686_16_gram1229_checked : box27686_16_gram1229.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1228_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1229_run box27686_16_gram1229_left_eq box27686_16_gram1229_right_eq box27686_16_gram1230_checked box27686_16_gram1231_checked

private def box27686_16_gram1232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1228_right.bind (run row27686Orientation.signs 25 0x819398408073874181939840849398a084a0a940974091409810217380734031327084a787a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_16_gram1232_run0 : Option (Grid 12) := box27686_16_gram1232_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1232_run0_eq : (box27686_16_gram1228_right.bind (run row27686Orientation.signs 25 0x819398408073874181939840849398a084a0a940974091409810217380734031327084a787a3a0739143a471a37143717031)) = box27686_16_gram1232_run0 := by decide +kernel

private theorem box27686_16_gram1232_run : box27686_16_gram1228_right.bind (run row27686Orientation.signs 25 0x819398408073874181939840849398a084a0a940974091409810217380734031327084a787a3a0739143a471a37143717031) = box27686_16_gram1232_run0 :=
  box27686_16_gram1232_run0_eq

private def box27686_16_gram1232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1232_run0 0 0 1 10 (126123127244601) false).map Grid.toRows)
private def box27686_16_gram1232_left : Option (Grid 12) := box27686_16_gram1232_leftRows.map Grid.ofRows
private theorem box27686_16_gram1232_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1232_run0 0 0 1 10 (126123127244601) false = box27686_16_gram1232_left := by decide +kernel

private def box27686_16_gram1232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1232_run0 0 0 1 10 (126123127244601) true).map Grid.toRows)
private def box27686_16_gram1232_right : Option (Grid 12) := box27686_16_gram1232_rightRows.map Grid.ofRows
private theorem box27686_16_gram1232_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1232_run0 0 0 1 10 (126123127244601) true = box27686_16_gram1232_right := by decide +kernel

private def box27686_16_gram1233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1232_left.bind (run row27686Orientation.signs 16 0x91749783917397a187a191a08190a980a084917497839873807387a1a471a051))).map Grid.toRows)
private def box27686_16_gram1233_run0 : Option (Grid 12) := box27686_16_gram1233_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1233_run0_eq : (box27686_16_gram1232_left.bind (run row27686Orientation.signs 16 0x91749783917397a187a191a08190a980a084917497839873807387a1a471a051)) = box27686_16_gram1233_run0 := by decide +kernel

private theorem box27686_16_gram1233_run : box27686_16_gram1232_left.bind (run row27686Orientation.signs 16 0x91749783917397a187a191a08190a980a084917497839873807387a1a471a051) = box27686_16_gram1233_run0 :=
  box27686_16_gram1233_run0_eq

def box27686_16_gram1233 : Tree 12 := .close 16 0x91749783917397a187a191a08190a980a084917497839873807387a1a471a051
private theorem box27686_16_gram1233_checked : box27686_16_gram1233.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1232_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1233_run (by decide +kernel)

private def box27686_16_gram1234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1232_right.bind (run row27686Orientation.signs 32 0xb794b75475b39783b453b792b56287a154a1b481a481b281973192a08490a980a9409840b398b19884a782a7b265b184917481939783b57382739173807387a18091b7818741903121a084909840b398b19884a79174b79381939783b183a27352739173807387a18741903132a09840b39884a7917498a3819397839173807387a1a0518741503184a0a9409174819397839173a073807387a1547153718741a34184a78193a9839783987387a175a1a471a051a341))).map Grid.toRows)
private def box27686_16_gram1234_run0 : Option (Grid 12) := box27686_16_gram1234_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1234_run0_eq : (box27686_16_gram1232_right.bind (run row27686Orientation.signs 32 0xb794b75475b39783b453b792b56287a154a1b481a481b281973192a08490a980a9409840b398b19884a782a7b265b184917481939783b57382739173807387a18091b7818741903121a084909840b398b19884a79174b79381939783b183a27352739173807387a18741903132a09840b39884a7917498a3819397839173807387a1a0518741503184a0a9409174819397839173a073807387a1547153718741a34184a78193a9839783987387a175a1a471a051a341)) = box27686_16_gram1234_run0 := by decide +kernel

private def box27686_16_gram1234_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1234_run0.bind (run row27686Orientation.signs 32 0xb794b75475b39783b453b792b56287a154a1b481a481b281973192a08490a980a9409840b398b19884a782a7b265b184917481939783b57382739173807387a18091b7818741903121a084909840b398b19884a79174b79381939783b183a27352739173807387a18741903132a09840b39884a79174))).map Grid.toRows)
private def box27686_16_gram1234_run32 : Option (Grid 12) := box27686_16_gram1234_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1234_run32_eq : (box27686_16_gram1234_run0.bind (run row27686Orientation.signs 32 0xb794b75475b39783b453b792b56287a154a1b481a481b281973192a08490a980a9409840b398b19884a782a7b265b184917481939783b57382739173807387a18091b7818741903121a084909840b398b19884a79174b79381939783b183a27352739173807387a18741903132a09840b39884a79174)) = box27686_16_gram1234_run32 := by decide +kernel

private def box27686_16_gram1234_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1234_run32.bind (run row27686Orientation.signs 27 0xb794b75475b39783b453b792b56287a154a1b481a481b281973192a08490a980a9409840b398b19884a782a7b265b184917481939783))).map Grid.toRows)
private def box27686_16_gram1234_run64 : Option (Grid 12) := box27686_16_gram1234_run64Rows.map Grid.ofRows
private theorem box27686_16_gram1234_run64_eq : (box27686_16_gram1234_run32.bind (run row27686Orientation.signs 27 0xb794b75475b39783b453b792b56287a154a1b481a481b281973192a08490a980a9409840b398b19884a782a7b265b184917481939783)) = box27686_16_gram1234_run64 := by decide +kernel

private theorem box27686_16_gram1234_run : box27686_16_gram1232_right.bind (run row27686Orientation.signs 91 0xb794b75475b39783b453b792b56287a154a1b481a481b281973192a08490a980a9409840b398b19884a782a7b265b184917481939783b57382739173807387a18091b7818741903121a084909840b398b19884a79174b79381939783b183a27352739173807387a18741903132a09840b39884a7917498a3819397839173807387a1a0518741503184a0a9409174819397839173a073807387a1547153718741a34184a78193a9839783987387a175a1a471a051a341) = box27686_16_gram1234_run64 :=
  run_from_eq row27686Orientation.signs 32 59 0xb794b75475b39783b453b792b56287a154a1b481a481b281973192a08490a980a9409840b398b19884a782a7b265b184917481939783b57382739173807387a18091b7818741903121a084909840b398b19884a79174b79381939783b183a27352739173807387a18741903132a09840b39884a7917498a3819397839173807387a1a0518741503184a0a9409174819397839173a073807387a1547153718741a34184a78193a9839783987387a175a1a471a051a341 box27686_16_gram1234_run0_eq (run_from_eq row27686Orientation.signs 32 27 0xb794b75475b39783b453b792b56287a154a1b481a481b281973192a08490a980a9409840b398b19884a782a7b265b184917481939783b57382739173807387a18091b7818741903121a084909840b398b19884a79174b79381939783b183a27352739173807387a18741903132a09840b39884a79174 box27686_16_gram1234_run32_eq (box27686_16_gram1234_run64_eq))

def box27686_16_gram1234 : Tree 12 := .close 91 0xb794b75475b39783b453b792b56287a154a1b481a481b281973192a08490a980a9409840b398b19884a782a7b265b184917481939783b57382739173807387a18091b7818741903121a084909840b398b19884a79174b79381939783b183a27352739173807387a18741903132a09840b39884a7917498a3819397839173807387a1a0518741503184a0a9409174819397839173a073807387a1547153718741a34184a78193a9839783987387a175a1a471a051a341
private theorem box27686_16_gram1234_checked : box27686_16_gram1234.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1232_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1234_run (by decide +kernel)

def box27686_16_gram1232 : Tree 12 := .split 25 0x819398408073874181939840849398a084a0a940974091409810217380734031327084a787a3a0739143a471a37143717031 1 10 (126123127244601) box27686_16_gram1233 box27686_16_gram1234
private theorem box27686_16_gram1232_checked : box27686_16_gram1232.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1228_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1232_run box27686_16_gram1232_left_eq box27686_16_gram1232_right_eq box27686_16_gram1233_checked box27686_16_gram1234_checked

def box27686_16_gram1228 : Tree 12 := .split 1 0x9230 1 7 (-79948863757265) box27686_16_gram1229 box27686_16_gram1232
private theorem box27686_16_gram1228_checked : box27686_16_gram1228.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1227_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1228_run box27686_16_gram1228_left_eq box27686_16_gram1228_right_eq box27686_16_gram1229_checked box27686_16_gram1232_checked

private theorem box27686_16_gram1235_run : box27686_16_gram1227_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram1227_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram1227_right

private def box27686_16_gram1235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1227_right 0 0 1 7 (-79948863757265) false).map Grid.toRows)
private def box27686_16_gram1235_left : Option (Grid 12) := box27686_16_gram1235_leftRows.map Grid.ofRows
private theorem box27686_16_gram1235_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1227_right 0 0 1 7 (-79948863757265) false = box27686_16_gram1235_left := by decide +kernel

private def box27686_16_gram1235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1227_right 0 0 1 7 (-79948863757265) true).map Grid.toRows)
private def box27686_16_gram1235_right : Option (Grid 12) := box27686_16_gram1235_rightRows.map Grid.ofRows
private theorem box27686_16_gram1235_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1227_right 0 0 1 7 (-79948863757265) true = box27686_16_gram1235_right := by decide +kernel

private def box27686_16_gram1236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1235_left.bind (run row27686Orientation.signs 32 0xa174a490a98090a880a4a0848073984387a187a084a0a940a084849381938073914398a084a0a940984087a3a0738073403184a7a3758493917375a1a471a37153714371873175317031))).map Grid.toRows)
private def box27686_16_gram1236_run0 : Option (Grid 12) := box27686_16_gram1236_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1236_run0_eq : (box27686_16_gram1235_left.bind (run row27686Orientation.signs 32 0xa174a490a98090a880a4a0848073984387a187a084a0a940a084849381938073914398a084a0a940984087a3a0738073403184a7a3758493917375a1a471a37153714371873175317031)) = box27686_16_gram1236_run0 := by decide +kernel

private def box27686_16_gram1236_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1236_run0.bind (run row27686Orientation.signs 5 0xa174a490a98090a880a4))).map Grid.toRows)
private def box27686_16_gram1236_run32 : Option (Grid 12) := box27686_16_gram1236_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1236_run32_eq : (box27686_16_gram1236_run0.bind (run row27686Orientation.signs 5 0xa174a490a98090a880a4)) = box27686_16_gram1236_run32 := by decide +kernel

private theorem box27686_16_gram1236_run : box27686_16_gram1235_left.bind (run row27686Orientation.signs 37 0xa174a490a98090a880a4a0848073984387a187a084a0a940a084849381938073914398a084a0a940984087a3a0738073403184a7a3758493917375a1a471a37153714371873175317031) = box27686_16_gram1236_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xa174a490a98090a880a4a0848073984387a187a084a0a940a084849381938073914398a084a0a940984087a3a0738073403184a7a3758493917375a1a471a37153714371873175317031 box27686_16_gram1236_run0_eq (box27686_16_gram1236_run32_eq)

def box27686_16_gram1236 : Tree 12 := .close 37 0xa174a490a98090a880a4a0848073984387a187a084a0a940a084849381938073914398a084a0a940984087a3a0738073403184a7a3758493917375a1a471a37153714371873175317031
private theorem box27686_16_gram1236_checked : box27686_16_gram1236.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1235_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1236_run (by decide +kernel)

private def box27686_16_gram1237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1235_right.bind (run row27686Orientation.signs 17 0x8493819398a084a0a94098408073403184a787a38493a0739143a471a37143717031))).map Grid.toRows)
private def box27686_16_gram1237_run0 : Option (Grid 12) := box27686_16_gram1237_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1237_run0_eq : (box27686_16_gram1235_right.bind (run row27686Orientation.signs 17 0x8493819398a084a0a94098408073403184a787a38493a0739143a471a37143717031)) = box27686_16_gram1237_run0 := by decide +kernel

private theorem box27686_16_gram1237_run : box27686_16_gram1235_right.bind (run row27686Orientation.signs 17 0x8493819398a084a0a94098408073403184a787a38493a0739143a471a37143717031) = box27686_16_gram1237_run0 :=
  box27686_16_gram1237_run0_eq

private def box27686_16_gram1237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1237_run0 0 0 1 10 (126123127244601) false).map Grid.toRows)
private def box27686_16_gram1237_left : Option (Grid 12) := box27686_16_gram1237_leftRows.map Grid.ofRows
private theorem box27686_16_gram1237_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1237_run0 0 0 1 10 (126123127244601) false = box27686_16_gram1237_left := by decide +kernel

private def box27686_16_gram1237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1237_run0 0 0 1 10 (126123127244601) true).map Grid.toRows)
private def box27686_16_gram1237_right : Option (Grid 12) := box27686_16_gram1237_rightRows.map Grid.ofRows
private theorem box27686_16_gram1237_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1237_run0 0 0 1 10 (126123127244601) true = box27686_16_gram1237_right := by decide +kernel

private def box27686_16_gram1238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1237_left.bind (run row27686Orientation.signs 10 0xa980a910a08491749783807387a184a1a471a051))).map Grid.toRows)
private def box27686_16_gram1238_run0 : Option (Grid 12) := box27686_16_gram1238_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1238_run0_eq : (box27686_16_gram1237_left.bind (run row27686Orientation.signs 10 0xa980a910a08491749783807387a184a1a471a051)) = box27686_16_gram1238_run0 := by decide +kernel

private theorem box27686_16_gram1238_run : box27686_16_gram1237_left.bind (run row27686Orientation.signs 10 0xa980a910a08491749783807387a184a1a471a051) = box27686_16_gram1238_run0 :=
  box27686_16_gram1238_run0_eq

def box27686_16_gram1238 : Tree 12 := .close 10 0xa980a910a08491749783807387a184a1a471a051
private theorem box27686_16_gram1238_checked : box27686_16_gram1238.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1237_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1238_run (by decide +kernel)

private def box27686_16_gram1239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1237_right.bind (run row27686Orientation.signs 30 0xa78487a184a1a48187418490984081939173903184a091749783807387a1874184a0984081939173917497838073984387a1874184a087a3a471a371))).map Grid.toRows)
private def box27686_16_gram1239_run0 : Option (Grid 12) := box27686_16_gram1239_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1239_run0_eq : (box27686_16_gram1237_right.bind (run row27686Orientation.signs 30 0xa78487a184a1a48187418490984081939173903184a091749783807387a1874184a0984081939173917497838073984387a1874184a087a3a471a371)) = box27686_16_gram1239_run0 := by decide +kernel

private theorem box27686_16_gram1239_run : box27686_16_gram1237_right.bind (run row27686Orientation.signs 30 0xa78487a184a1a48187418490984081939173903184a091749783807387a1874184a0984081939173917497838073984387a1874184a087a3a471a371) = box27686_16_gram1239_run0 :=
  box27686_16_gram1239_run0_eq

def box27686_16_gram1239 : Tree 12 := .close 30 0xa78487a184a1a48187418490984081939173903184a091749783807387a1874184a0984081939173917497838073984387a1874184a087a3a471a371
private theorem box27686_16_gram1239_checked : box27686_16_gram1239.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1237_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1239_run (by decide +kernel)

def box27686_16_gram1237 : Tree 12 := .split 17 0x8493819398a084a0a94098408073403184a787a38493a0739143a471a37143717031 1 10 (126123127244601) box27686_16_gram1238 box27686_16_gram1239
private theorem box27686_16_gram1237_checked : box27686_16_gram1237.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1235_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1237_run box27686_16_gram1237_left_eq box27686_16_gram1237_right_eq box27686_16_gram1238_checked box27686_16_gram1239_checked

def box27686_16_gram1235 : Tree 12 := .split 0 0x0 1 7 (-79948863757265) box27686_16_gram1236 box27686_16_gram1237
private theorem box27686_16_gram1235_checked : box27686_16_gram1235.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1227_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1235_run box27686_16_gram1235_left_eq box27686_16_gram1235_right_eq box27686_16_gram1236_checked box27686_16_gram1237_checked

def box27686_16_gram1227 : Tree 12 := .split 3 0xa051507375a1 3 7 (75615993679327) box27686_16_gram1228 box27686_16_gram1235
theorem box27686_16_gram1227_checked : box27686_16_gram1227.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1226_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1227_run box27686_16_gram1227_left_eq box27686_16_gram1227_right_eq box27686_16_gram1228_checked box27686_16_gram1235_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
