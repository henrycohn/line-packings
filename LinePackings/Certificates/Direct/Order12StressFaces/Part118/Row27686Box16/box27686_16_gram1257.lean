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
private def box27686_16_gram1257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1219_right.bind (run row27686Orientation.signs 2 0x32717531))).map Grid.toRows)
private def box27686_16_gram1257_run0 : Option (Grid 12) := box27686_16_gram1257_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1257_run0_eq : (box27686_16_gram1219_right.bind (run row27686Orientation.signs 2 0x32717531)) = box27686_16_gram1257_run0 := by decide +kernel

private theorem box27686_16_gram1257_run : box27686_16_gram1219_right.bind (run row27686Orientation.signs 2 0x32717531) = box27686_16_gram1257_run0 :=
  box27686_16_gram1257_run0_eq

private def box27686_16_gram1257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1257_run0 0 0 1 7 (-91492429629099) false).map Grid.toRows)
private def box27686_16_gram1257_left : Option (Grid 12) := box27686_16_gram1257_leftRows.map Grid.ofRows
private theorem box27686_16_gram1257_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1257_run0 0 0 1 7 (-91492429629099) false = box27686_16_gram1257_left := by decide +kernel

private def box27686_16_gram1257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1257_run0 0 0 1 7 (-91492429629099) true).map Grid.toRows)
private def box27686_16_gram1257_right : Option (Grid 12) := box27686_16_gram1257_rightRows.map Grid.ofRows
private theorem box27686_16_gram1257_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1257_run0 0 0 1 7 (-91492429629099) true = box27686_16_gram1257_right := by decide +kernel

private def box27686_16_gram1258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1257_left.bind (run row27686Orientation.signs 3 0xa17575a17531))).map Grid.toRows)
private def box27686_16_gram1258_run0 : Option (Grid 12) := box27686_16_gram1258_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1258_run0_eq : (box27686_16_gram1257_left.bind (run row27686Orientation.signs 3 0xa17575a17531)) = box27686_16_gram1258_run0 := by decide +kernel

private theorem box27686_16_gram1258_run : box27686_16_gram1257_left.bind (run row27686Orientation.signs 3 0xa17575a17531) = box27686_16_gram1258_run0 :=
  box27686_16_gram1258_run0_eq

def box27686_16_gram1258 : Tree 12 := .close 3 0xa17575a17531
private theorem box27686_16_gram1258_checked : box27686_16_gram1258.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1257_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1258_run (by decide +kernel)

private def box27686_16_gram1259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1257_right.bind (run row27686Orientation.signs 1 0x4371))).map Grid.toRows)
private def box27686_16_gram1259_run0 : Option (Grid 12) := box27686_16_gram1259_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1259_run0_eq : (box27686_16_gram1257_right.bind (run row27686Orientation.signs 1 0x4371)) = box27686_16_gram1259_run0 := by decide +kernel

private theorem box27686_16_gram1259_run : box27686_16_gram1257_right.bind (run row27686Orientation.signs 1 0x4371) = box27686_16_gram1259_run0 :=
  box27686_16_gram1259_run0_eq

private def box27686_16_gram1259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1259_run0 0 0 1 10 (137666693116435) false).map Grid.toRows)
private def box27686_16_gram1259_left : Option (Grid 12) := box27686_16_gram1259_leftRows.map Grid.ofRows
private theorem box27686_16_gram1259_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1259_run0 0 0 1 10 (137666693116435) false = box27686_16_gram1259_left := by decide +kernel

private def box27686_16_gram1259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1259_run0 0 0 1 10 (137666693116435) true).map Grid.toRows)
private def box27686_16_gram1259_right : Option (Grid 12) := box27686_16_gram1259_rightRows.map Grid.ofRows
private theorem box27686_16_gram1259_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1259_run0 0 0 1 10 (137666693116435) true = box27686_16_gram1259_right := by decide +kernel

private def box27686_16_gram1260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1259_left.bind (run row27686Orientation.signs 10 0xa0514031507353714351705184a775a154a1a471))).map Grid.toRows)
private def box27686_16_gram1260_run0 : Option (Grid 12) := box27686_16_gram1260_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1260_run0_eq : (box27686_16_gram1259_left.bind (run row27686Orientation.signs 10 0xa0514031507353714351705184a775a154a1a471)) = box27686_16_gram1260_run0 := by decide +kernel

private theorem box27686_16_gram1260_run : box27686_16_gram1259_left.bind (run row27686Orientation.signs 10 0xa0514031507353714351705184a775a154a1a471) = box27686_16_gram1260_run0 :=
  box27686_16_gram1260_run0_eq

private def box27686_16_gram1260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1260_run0 0 0 3 7 (99490919982621) false).map Grid.toRows)
private def box27686_16_gram1260_left : Option (Grid 12) := box27686_16_gram1260_leftRows.map Grid.ofRows
private theorem box27686_16_gram1260_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1260_run0 0 0 3 7 (99490919982621) false = box27686_16_gram1260_left := by decide +kernel

private def box27686_16_gram1260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1260_run0 0 0 3 7 (99490919982621) true).map Grid.toRows)
private def box27686_16_gram1260_right : Option (Grid 12) := box27686_16_gram1260_rightRows.map Grid.ofRows
private theorem box27686_16_gram1260_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1260_run0 0 0 3 7 (99490919982621) true = box27686_16_gram1260_right := by decide +kernel

private def box27686_16_gram1261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1260_left.bind (run row27686Orientation.signs 16 0x807387a0807387a0807387a0807387a0807387a0807387a0a0738073a3717031))).map Grid.toRows)
private def box27686_16_gram1261_run0 : Option (Grid 12) := box27686_16_gram1261_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1261_run0_eq : (box27686_16_gram1260_left.bind (run row27686Orientation.signs 16 0x807387a0807387a0807387a0807387a0807387a0807387a0a0738073a3717031)) = box27686_16_gram1261_run0 := by decide +kernel

private theorem box27686_16_gram1261_run : box27686_16_gram1260_left.bind (run row27686Orientation.signs 16 0x807387a0807387a0807387a0807387a0807387a0807387a0a0738073a3717031) = box27686_16_gram1261_run0 :=
  box27686_16_gram1261_run0_eq

private def box27686_16_gram1261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1261_run0 0 0 1 7 (-79948863757265) false).map Grid.toRows)
private def box27686_16_gram1261_left : Option (Grid 12) := box27686_16_gram1261_leftRows.map Grid.ofRows
private theorem box27686_16_gram1261_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1261_run0 0 0 1 7 (-79948863757265) false = box27686_16_gram1261_left := by decide +kernel

private def box27686_16_gram1261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1261_run0 0 0 1 7 (-79948863757265) true).map Grid.toRows)
private def box27686_16_gram1261_right : Option (Grid 12) := box27686_16_gram1261_rightRows.map Grid.ofRows
private theorem box27686_16_gram1261_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1261_run0 0 0 1 7 (-79948863757265) true = box27686_16_gram1261_right := by decide +kernel

private def box27686_16_gram1262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1261_left.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_16_gram1262_run0 : Option (Grid 12) := box27686_16_gram1262_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1262_run0_eq : (box27686_16_gram1261_left.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_16_gram1262_run0 := by decide +kernel

private theorem box27686_16_gram1262_run : box27686_16_gram1261_left.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_16_gram1262_run0 :=
  box27686_16_gram1262_run0_eq

def box27686_16_gram1262 : Tree 12 := .close 2 0x71a57531
private theorem box27686_16_gram1262_checked : box27686_16_gram1262.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1261_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1262_run (by decide +kernel)

private def box27686_16_gram1263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1261_right.bind (run row27686Orientation.signs 32 0x84a08073637287a080737653637287a08490807387a082738073403187a0819380739143435187a032709840807354715371705187a084a0a073807375a1a471a37163714371703187a0))).map Grid.toRows)
private def box27686_16_gram1263_run0 : Option (Grid 12) := box27686_16_gram1263_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1263_run0_eq : (box27686_16_gram1261_right.bind (run row27686Orientation.signs 32 0x84a08073637287a080737653637287a08490807387a082738073403187a0819380739143435187a032709840807354715371705187a084a0a073807375a1a471a37163714371703187a0)) = box27686_16_gram1263_run0 := by decide +kernel

private def box27686_16_gram1263_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1263_run0.bind (run row27686Orientation.signs 5 0x84a08073637287a08073))).map Grid.toRows)
private def box27686_16_gram1263_run32 : Option (Grid 12) := box27686_16_gram1263_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1263_run32_eq : (box27686_16_gram1263_run0.bind (run row27686Orientation.signs 5 0x84a08073637287a08073)) = box27686_16_gram1263_run32 := by decide +kernel

private theorem box27686_16_gram1263_run : box27686_16_gram1261_right.bind (run row27686Orientation.signs 37 0x84a08073637287a080737653637287a08490807387a082738073403187a0819380739143435187a032709840807354715371705187a084a0a073807375a1a471a37163714371703187a0) = box27686_16_gram1263_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x84a08073637287a080737653637287a08490807387a082738073403187a0819380739143435187a032709840807354715371705187a084a0a073807375a1a471a37163714371703187a0 box27686_16_gram1263_run0_eq (box27686_16_gram1263_run32_eq)

private def box27686_16_gram1263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1263_run32 0 0 1 10 (126123127244601) false).map Grid.toRows)
private def box27686_16_gram1263_left : Option (Grid 12) := box27686_16_gram1263_leftRows.map Grid.ofRows
private theorem box27686_16_gram1263_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1263_run32 0 0 1 10 (126123127244601) false = box27686_16_gram1263_left := by decide +kernel

private def box27686_16_gram1263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1263_run32 0 0 1 10 (126123127244601) true).map Grid.toRows)
private def box27686_16_gram1263_right : Option (Grid 12) := box27686_16_gram1263_rightRows.map Grid.ofRows
private theorem box27686_16_gram1263_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1263_run32 0 0 1 10 (126123127244601) true = box27686_16_gram1263_right := by decide +kernel

private def box27686_16_gram1264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1263_left.bind (run row27686Orientation.signs 16 0x84a0a4908490a980984040a884a780a4a084807387a1a471a051874184909840))).map Grid.toRows)
private def box27686_16_gram1264_run0 : Option (Grid 12) := box27686_16_gram1264_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1264_run0_eq : (box27686_16_gram1263_left.bind (run row27686Orientation.signs 16 0x84a0a4908490a980984040a884a780a4a084807387a1a471a051874184909840)) = box27686_16_gram1264_run0 := by decide +kernel

private theorem box27686_16_gram1264_run : box27686_16_gram1263_left.bind (run row27686Orientation.signs 16 0x84a0a4908490a980984040a884a780a4a084807387a1a471a051874184909840) = box27686_16_gram1264_run0 :=
  box27686_16_gram1264_run0_eq

def box27686_16_gram1264 : Tree 12 := .close 16 0x84a0a4908490a980984040a884a780a4a084807387a1a471a051874184909840
private theorem box27686_16_gram1264_checked : box27686_16_gram1264.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1263_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1264_run (by decide +kernel)

private def box27686_16_gram1265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1263_right.bind (run row27686Orientation.signs 32 0x98b6967598a395439571a351435154318621762182a09740213086b961a5a37598a396a3a6537653635254715371a980a940a675a37597835273a07375a1a471a371))).map Grid.toRows)
private def box27686_16_gram1265_run0 : Option (Grid 12) := box27686_16_gram1265_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1265_run0_eq : (box27686_16_gram1263_right.bind (run row27686Orientation.signs 32 0x98b6967598a395439571a351435154318621762182a09740213086b961a5a37598a396a3a6537653635254715371a980a940a675a37597835273a07375a1a471a371)) = box27686_16_gram1265_run0 := by decide +kernel

private def box27686_16_gram1265_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1265_run0.bind (run row27686Orientation.signs 1 0x98b6))).map Grid.toRows)
private def box27686_16_gram1265_run32 : Option (Grid 12) := box27686_16_gram1265_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1265_run32_eq : (box27686_16_gram1265_run0.bind (run row27686Orientation.signs 1 0x98b6)) = box27686_16_gram1265_run32 := by decide +kernel

private theorem box27686_16_gram1265_run : box27686_16_gram1263_right.bind (run row27686Orientation.signs 33 0x98b6967598a395439571a351435154318621762182a09740213086b961a5a37598a396a3a6537653635254715371a980a940a675a37597835273a07375a1a471a371) = box27686_16_gram1265_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x98b6967598a395439571a351435154318621762182a09740213086b961a5a37598a396a3a6537653635254715371a980a940a675a37597835273a07375a1a471a371 box27686_16_gram1265_run0_eq (box27686_16_gram1265_run32_eq)

def box27686_16_gram1265 : Tree 12 := .close 33 0x98b6967598a395439571a351435154318621762182a09740213086b961a5a37598a396a3a6537653635254715371a980a940a675a37597835273a07375a1a471a371
private theorem box27686_16_gram1265_checked : box27686_16_gram1265.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1263_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1265_run (by decide +kernel)

def box27686_16_gram1263 : Tree 12 := .split 37 0x84a08073637287a080737653637287a08490807387a082738073403187a0819380739143435187a032709840807354715371705187a084a0a073807375a1a471a37163714371703187a0 1 10 (126123127244601) box27686_16_gram1264 box27686_16_gram1265
private theorem box27686_16_gram1263_checked : box27686_16_gram1263.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1261_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1263_run box27686_16_gram1263_left_eq box27686_16_gram1263_right_eq box27686_16_gram1264_checked box27686_16_gram1265_checked

def box27686_16_gram1261 : Tree 12 := .split 16 0x807387a0807387a0807387a0807387a0807387a0807387a0a0738073a3717031 1 7 (-79948863757265) box27686_16_gram1262 box27686_16_gram1263
private theorem box27686_16_gram1261_checked : box27686_16_gram1261.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1260_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1261_run box27686_16_gram1261_left_eq box27686_16_gram1261_right_eq box27686_16_gram1262_checked box27686_16_gram1263_checked

private def box27686_16_gram1266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1260_right.bind (run row27686Orientation.signs 3 0x753171a57531))).map Grid.toRows)
private def box27686_16_gram1266_run0 : Option (Grid 12) := box27686_16_gram1266_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1266_run0_eq : (box27686_16_gram1260_right.bind (run row27686Orientation.signs 3 0x753171a57531)) = box27686_16_gram1266_run0 := by decide +kernel

private theorem box27686_16_gram1266_run : box27686_16_gram1260_right.bind (run row27686Orientation.signs 3 0x753171a57531) = box27686_16_gram1266_run0 :=
  box27686_16_gram1266_run0_eq

def box27686_16_gram1266 : Tree 12 := .close 3 0x753171a57531
private theorem box27686_16_gram1266_checked : box27686_16_gram1266.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1260_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1266_run (by decide +kernel)

def box27686_16_gram1260 : Tree 12 := .split 10 0xa0514031507353714351705184a775a154a1a471 3 7 (99490919982621) box27686_16_gram1261 box27686_16_gram1266
private theorem box27686_16_gram1260_checked : box27686_16_gram1260.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1259_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1260_run box27686_16_gram1260_left_eq box27686_16_gram1260_right_eq box27686_16_gram1261_checked box27686_16_gram1266_checked

private def box27686_16_gram1267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1259_right.bind (run row27686Orientation.signs 4 0xa751753171a575a1))).map Grid.toRows)
private def box27686_16_gram1267_run0 : Option (Grid 12) := box27686_16_gram1267_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1267_run0_eq : (box27686_16_gram1259_right.bind (run row27686Orientation.signs 4 0xa751753171a575a1)) = box27686_16_gram1267_run0 := by decide +kernel

private theorem box27686_16_gram1267_run : box27686_16_gram1259_right.bind (run row27686Orientation.signs 4 0xa751753171a575a1) = box27686_16_gram1267_run0 :=
  box27686_16_gram1267_run0_eq

def box27686_16_gram1267 : Tree 12 := .close 4 0xa751753171a575a1
private theorem box27686_16_gram1267_checked : box27686_16_gram1267.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1259_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1267_run (by decide +kernel)

def box27686_16_gram1259 : Tree 12 := .split 1 0x4371 1 10 (137666693116435) box27686_16_gram1260 box27686_16_gram1267
private theorem box27686_16_gram1259_checked : box27686_16_gram1259.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1257_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1259_run box27686_16_gram1259_left_eq box27686_16_gram1259_right_eq box27686_16_gram1260_checked box27686_16_gram1267_checked

def box27686_16_gram1257 : Tree 12 := .split 2 0x32717531 1 7 (-91492429629099) box27686_16_gram1258 box27686_16_gram1259
theorem box27686_16_gram1257_checked : box27686_16_gram1257.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1219_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1257_run box27686_16_gram1257_left_eq box27686_16_gram1257_right_eq box27686_16_gram1258_checked box27686_16_gram1259_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
