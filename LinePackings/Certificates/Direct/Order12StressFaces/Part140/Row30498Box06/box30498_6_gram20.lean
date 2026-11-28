module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box06.Bounds

/-! # Gram checks for row 30498 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30498_6_gram20_run : box30498_6_gram4_right.bind (run row30498Orientation.signs 0 0x0) = box30498_6_gram4_right :=
  run_from_zero row30498Orientation.signs 0 box30498_6_gram4_right

private def box30498_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram4_right 0 0 2 10 (-89930292986378) false).map Grid.toRows)
private def box30498_6_gram20_left : Option (Grid 12) := box30498_6_gram20_leftRows.map Grid.ofRows
private theorem box30498_6_gram20_left_eq : splitChild? row30498Orientation.signs box30498_6_gram4_right 0 0 2 10 (-89930292986378) false = box30498_6_gram20_left := by decide +kernel

private def box30498_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram4_right 0 0 2 10 (-89930292986378) true).map Grid.toRows)
private def box30498_6_gram20_right : Option (Grid 12) := box30498_6_gram20_rightRows.map Grid.ofRows
private theorem box30498_6_gram20_right_eq : splitChild? row30498Orientation.signs box30498_6_gram4_right 0 0 2 10 (-89930292986378) true = box30498_6_gram20_right := by decide +kernel

private def box30498_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram20_left.bind (run row30498Orientation.signs 7 0x50a2a072607270a676a2a082a072))).map Grid.toRows)
private def box30498_6_gram21_run0 : Option (Grid 12) := box30498_6_gram21_run0Rows.map Grid.ofRows
private theorem box30498_6_gram21_run0_eq : (box30498_6_gram20_left.bind (run row30498Orientation.signs 7 0x50a2a072607270a676a2a082a072)) = box30498_6_gram21_run0 := by decide +kernel

private theorem box30498_6_gram21_run : box30498_6_gram20_left.bind (run row30498Orientation.signs 7 0x50a2a072607270a676a2a082a072) = box30498_6_gram21_run0 :=
  box30498_6_gram21_run0_eq

private def box30498_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram21_run0 0 0 5 10 (80265105305746) false).map Grid.toRows)
private def box30498_6_gram21_left : Option (Grid 12) := box30498_6_gram21_leftRows.map Grid.ofRows
private theorem box30498_6_gram21_left_eq : splitChild? row30498Orientation.signs box30498_6_gram21_run0 0 0 5 10 (80265105305746) false = box30498_6_gram21_left := by decide +kernel

private def box30498_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram21_run0 0 0 5 10 (80265105305746) true).map Grid.toRows)
private def box30498_6_gram21_right : Option (Grid 12) := box30498_6_gram21_rightRows.map Grid.ofRows
private theorem box30498_6_gram21_right_eq : splitChild? row30498Orientation.signs box30498_6_gram21_run0 0 0 5 10 (80265105305746) true = box30498_6_gram21_right := by decide +kernel

private def box30498_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram21_left.bind (run row30498Orientation.signs 4 0x65a050a8b7a5b2a5))).map Grid.toRows)
private def box30498_6_gram22_run0 : Option (Grid 12) := box30498_6_gram22_run0Rows.map Grid.ofRows
private theorem box30498_6_gram22_run0_eq : (box30498_6_gram21_left.bind (run row30498Orientation.signs 4 0x65a050a8b7a5b2a5)) = box30498_6_gram22_run0 := by decide +kernel

private theorem box30498_6_gram22_run : box30498_6_gram21_left.bind (run row30498Orientation.signs 4 0x65a050a8b7a5b2a5) = box30498_6_gram22_run0 :=
  box30498_6_gram22_run0_eq

private def box30498_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram22_run0 0 0 2 10 (-101574657136445) false).map Grid.toRows)
private def box30498_6_gram22_left : Option (Grid 12) := box30498_6_gram22_leftRows.map Grid.ofRows
private theorem box30498_6_gram22_left_eq : splitChild? row30498Orientation.signs box30498_6_gram22_run0 0 0 2 10 (-101574657136445) false = box30498_6_gram22_left := by decide +kernel

private def box30498_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram22_run0 0 0 2 10 (-101574657136445) true).map Grid.toRows)
private def box30498_6_gram22_right : Option (Grid 12) := box30498_6_gram22_rightRows.map Grid.ofRows
private theorem box30498_6_gram22_right_eq : splitChild? row30498Orientation.signs box30498_6_gram22_run0 0 0 2 10 (-101574657136445) true = box30498_6_gram22_right := by decide +kernel

private def box30498_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram22_left.bind (run row30498Orientation.signs 26 0xa0544051504154a0541040ba5497b0a5a0824051504140ba95b754b7b497ba62b7627562b052b2a6b2a5b0a576a265a250a2a072))).map Grid.toRows)
private def box30498_6_gram23_run0 : Option (Grid 12) := box30498_6_gram23_run0Rows.map Grid.ofRows
private theorem box30498_6_gram23_run0_eq : (box30498_6_gram22_left.bind (run row30498Orientation.signs 26 0xa0544051504154a0541040ba5497b0a5a0824051504140ba95b754b7b497ba62b7627562b052b2a6b2a5b0a576a265a250a2a072)) = box30498_6_gram23_run0 := by decide +kernel

private theorem box30498_6_gram23_run : box30498_6_gram22_left.bind (run row30498Orientation.signs 26 0xa0544051504154a0541040ba5497b0a5a0824051504140ba95b754b7b497ba62b7627562b052b2a6b2a5b0a576a265a250a2a072) = box30498_6_gram23_run0 :=
  box30498_6_gram23_run0_eq

def box30498_6_gram23 : Tree 12 := .close 26 0xa0544051504154a0541040ba5497b0a5a0824051504140ba95b754b7b497ba62b7627562b052b2a6b2a5b0a576a265a250a2a072
private theorem box30498_6_gram23_checked : box30498_6_gram23.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram22_left = true :=
  Tree.checkToFrom_close_eq box30498_6_gram23_run (by decide +kernel)

private def box30498_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram22_right.bind (run row30498Orientation.signs 32 0x10a550a4a19450a15471712071a540a5a17591752175a1947194405171205497a97591752150712095b770a250a2a082b7627562215082a5b26576a265a250a2a072))).map Grid.toRows)
private def box30498_6_gram24_run0 : Option (Grid 12) := box30498_6_gram24_run0Rows.map Grid.ofRows
private theorem box30498_6_gram24_run0_eq : (box30498_6_gram22_right.bind (run row30498Orientation.signs 32 0x10a550a4a19450a15471712071a540a5a17591752175a1947194405171205497a97591752150712095b770a250a2a082b7627562215082a5b26576a265a250a2a072)) = box30498_6_gram24_run0 := by decide +kernel

private def box30498_6_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram24_run0.bind (run row30498Orientation.signs 1 0x10a5))).map Grid.toRows)
private def box30498_6_gram24_run32 : Option (Grid 12) := box30498_6_gram24_run32Rows.map Grid.ofRows
private theorem box30498_6_gram24_run32_eq : (box30498_6_gram24_run0.bind (run row30498Orientation.signs 1 0x10a5)) = box30498_6_gram24_run32 := by decide +kernel

private theorem box30498_6_gram24_run : box30498_6_gram22_right.bind (run row30498Orientation.signs 33 0x10a550a4a19450a15471712071a540a5a17591752175a1947194405171205497a97591752150712095b770a250a2a082b7627562215082a5b26576a265a250a2a072) = box30498_6_gram24_run32 :=
  run_from_eq row30498Orientation.signs 32 1 0x10a550a4a19450a15471712071a540a5a17591752175a1947194405171205497a97591752150712095b770a250a2a082b7627562215082a5b26576a265a250a2a072 box30498_6_gram24_run0_eq (box30498_6_gram24_run32_eq)

def box30498_6_gram24 : Tree 12 := .close 33 0x10a550a4a19450a15471712071a540a5a17591752175a1947194405171205497a97591752150712095b770a250a2a082b7627562215082a5b26576a265a250a2a072
private theorem box30498_6_gram24_checked : box30498_6_gram24.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram22_right = true :=
  Tree.checkToFrom_close_eq box30498_6_gram24_run (by decide +kernel)

def box30498_6_gram22 : Tree 12 := .split 4 0x65a050a8b7a5b2a5 2 10 (-101574657136445) box30498_6_gram23 box30498_6_gram24
private theorem box30498_6_gram22_checked : box30498_6_gram22.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram21_left = true :=
  Tree.checkToFrom_split_eq box30498_6_gram22_run box30498_6_gram22_left_eq box30498_6_gram22_right_eq box30498_6_gram23_checked box30498_6_gram24_checked

private def box30498_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram21_right.bind (run row30498Orientation.signs 2 0xb7a5b2a5))).map Grid.toRows)
private def box30498_6_gram25_run0 : Option (Grid 12) := box30498_6_gram25_run0Rows.map Grid.ofRows
private theorem box30498_6_gram25_run0_eq : (box30498_6_gram21_right.bind (run row30498Orientation.signs 2 0xb7a5b2a5)) = box30498_6_gram25_run0 := by decide +kernel

private theorem box30498_6_gram25_run : box30498_6_gram21_right.bind (run row30498Orientation.signs 2 0xb7a5b2a5) = box30498_6_gram25_run0 :=
  box30498_6_gram25_run0_eq

private def box30498_6_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram25_run0 0 0 2 10 (-101574657136445) false).map Grid.toRows)
private def box30498_6_gram25_left : Option (Grid 12) := box30498_6_gram25_leftRows.map Grid.ofRows
private theorem box30498_6_gram25_left_eq : splitChild? row30498Orientation.signs box30498_6_gram25_run0 0 0 2 10 (-101574657136445) false = box30498_6_gram25_left := by decide +kernel

private def box30498_6_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram25_run0 0 0 2 10 (-101574657136445) true).map Grid.toRows)
private def box30498_6_gram25_right : Option (Grid 12) := box30498_6_gram25_rightRows.map Grid.ofRows
private theorem box30498_6_gram25_right_eq : splitChild? row30498Orientation.signs box30498_6_gram25_run0 0 0 2 10 (-101574657136445) true = box30498_6_gram25_right := by decide +kernel

private def box30498_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram25_left.bind (run row30498Orientation.signs 16 0x50a440515041541040ba54b7b497ba62b762b05250a8b2a6b2a576a250a2a072))).map Grid.toRows)
private def box30498_6_gram26_run0 : Option (Grid 12) := box30498_6_gram26_run0Rows.map Grid.ofRows
private theorem box30498_6_gram26_run0_eq : (box30498_6_gram25_left.bind (run row30498Orientation.signs 16 0x50a440515041541040ba54b7b497ba62b762b05250a8b2a6b2a576a250a2a072)) = box30498_6_gram26_run0 := by decide +kernel

private theorem box30498_6_gram26_run : box30498_6_gram25_left.bind (run row30498Orientation.signs 16 0x50a440515041541040ba54b7b497ba62b762b05250a8b2a6b2a576a250a2a072) = box30498_6_gram26_run0 :=
  box30498_6_gram26_run0_eq

def box30498_6_gram26 : Tree 12 := .close 16 0x50a440515041541040ba54b7b497ba62b762b05250a8b2a6b2a576a250a2a072
private theorem box30498_6_gram26_checked : box30498_6_gram26.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram25_left = true :=
  Tree.checkToFrom_close_eq box30498_6_gram26_run (by decide +kernel)

private def box30498_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram25_right.bind (run row30498Orientation.signs 14 0x405182a040ba5497ba6095b7b4976072b762b05250a876a250a2a072))).map Grid.toRows)
private def box30498_6_gram27_run0 : Option (Grid 12) := box30498_6_gram27_run0Rows.map Grid.ofRows
private theorem box30498_6_gram27_run0_eq : (box30498_6_gram25_right.bind (run row30498Orientation.signs 14 0x405182a040ba5497ba6095b7b4976072b762b05250a876a250a2a072)) = box30498_6_gram27_run0 := by decide +kernel

private theorem box30498_6_gram27_run : box30498_6_gram25_right.bind (run row30498Orientation.signs 14 0x405182a040ba5497ba6095b7b4976072b762b05250a876a250a2a072) = box30498_6_gram27_run0 :=
  box30498_6_gram27_run0_eq

private def box30498_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram27_run0 0 0 5 10 (90298604842374) false).map Grid.toRows)
private def box30498_6_gram27_left : Option (Grid 12) := box30498_6_gram27_leftRows.map Grid.ofRows
private theorem box30498_6_gram27_left_eq : splitChild? row30498Orientation.signs box30498_6_gram27_run0 0 0 5 10 (90298604842374) false = box30498_6_gram27_left := by decide +kernel

private def box30498_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram27_run0 0 0 5 10 (90298604842374) true).map Grid.toRows)
private def box30498_6_gram27_right : Option (Grid 12) := box30498_6_gram27_rightRows.map Grid.ofRows
private theorem box30498_6_gram27_right_eq : splitChild? row30498Orientation.signs box30498_6_gram27_run0 0 0 5 10 (90298604842374) true = box30498_6_gram27_right := by decide +kernel

private def box30498_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram27_left.bind (run row30498Orientation.signs 23 0x50a44051504154a0541040bab4975497a082b7627562b0524051504195b75497b7a5b2a582a5b26575a265a265a0))).map Grid.toRows)
private def box30498_6_gram28_run0 : Option (Grid 12) := box30498_6_gram28_run0Rows.map Grid.ofRows
private theorem box30498_6_gram28_run0_eq : (box30498_6_gram27_left.bind (run row30498Orientation.signs 23 0x50a44051504154a0541040bab4975497a082b7627562b0524051504195b75497b7a5b2a582a5b26575a265a265a0)) = box30498_6_gram28_run0 := by decide +kernel

private theorem box30498_6_gram28_run : box30498_6_gram27_left.bind (run row30498Orientation.signs 23 0x50a44051504154a0541040bab4975497a082b7627562b0524051504195b75497b7a5b2a582a5b26575a265a265a0) = box30498_6_gram28_run0 :=
  box30498_6_gram28_run0_eq

def box30498_6_gram28 : Tree 12 := .close 23 0x50a44051504154a0541040bab4975497a082b7627562b0524051504195b75497b7a5b2a582a5b26575a265a265a0
private theorem box30498_6_gram28_checked : box30498_6_gram28.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram27_left = true :=
  Tree.checkToFrom_close_eq box30498_6_gram28_run (by decide +kernel)

private def box30498_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram27_right.bind (run row30498Orientation.signs 32 0xb075b0a4b794b75474a270a27542a04254714051504171b0b4a042a04250541054ba42a640a66475a0b4b0a4b05240515041b4a0ba60541054b7b49740a6647570a2a0826082b762b0524051541050a854b7b7a5b2a582a565a250a2))).map Grid.toRows)
private def box30498_6_gram29_run0 : Option (Grid 12) := box30498_6_gram29_run0Rows.map Grid.ofRows
private theorem box30498_6_gram29_run0_eq : (box30498_6_gram27_right.bind (run row30498Orientation.signs 32 0xb075b0a4b794b75474a270a27542a04254714051504171b0b4a042a04250541054ba42a640a66475a0b4b0a4b05240515041b4a0ba60541054b7b49740a6647570a2a0826082b762b0524051541050a854b7b7a5b2a582a565a250a2)) = box30498_6_gram29_run0 := by decide +kernel

private def box30498_6_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram29_run0.bind (run row30498Orientation.signs 14 0xb075b0a4b794b75474a270a27542a04254714051504171b0b4a042a0))).map Grid.toRows)
private def box30498_6_gram29_run32 : Option (Grid 12) := box30498_6_gram29_run32Rows.map Grid.ofRows
private theorem box30498_6_gram29_run32_eq : (box30498_6_gram29_run0.bind (run row30498Orientation.signs 14 0xb075b0a4b794b75474a270a27542a04254714051504171b0b4a042a0)) = box30498_6_gram29_run32 := by decide +kernel

private theorem box30498_6_gram29_run : box30498_6_gram27_right.bind (run row30498Orientation.signs 46 0xb075b0a4b794b75474a270a27542a04254714051504171b0b4a042a04250541054ba42a640a66475a0b4b0a4b05240515041b4a0ba60541054b7b49740a6647570a2a0826082b762b0524051541050a854b7b7a5b2a582a565a250a2) = box30498_6_gram29_run32 :=
  run_from_eq row30498Orientation.signs 32 14 0xb075b0a4b794b75474a270a27542a04254714051504171b0b4a042a04250541054ba42a640a66475a0b4b0a4b05240515041b4a0ba60541054b7b49740a6647570a2a0826082b762b0524051541050a854b7b7a5b2a582a565a250a2 box30498_6_gram29_run0_eq (box30498_6_gram29_run32_eq)

def box30498_6_gram29 : Tree 12 := .close 46 0xb075b0a4b794b75474a270a27542a04254714051504171b0b4a042a04250541054ba42a640a66475a0b4b0a4b05240515041b4a0ba60541054b7b49740a6647570a2a0826082b762b0524051541050a854b7b7a5b2a582a565a250a2
private theorem box30498_6_gram29_checked : box30498_6_gram29.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram27_right = true :=
  Tree.checkToFrom_close_eq box30498_6_gram29_run (by decide +kernel)

def box30498_6_gram27 : Tree 12 := .split 14 0x405182a040ba5497ba6095b7b4976072b762b05250a876a250a2a072 5 10 (90298604842374) box30498_6_gram28 box30498_6_gram29
private theorem box30498_6_gram27_checked : box30498_6_gram27.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram25_right = true :=
  Tree.checkToFrom_split_eq box30498_6_gram27_run box30498_6_gram27_left_eq box30498_6_gram27_right_eq box30498_6_gram28_checked box30498_6_gram29_checked

def box30498_6_gram25 : Tree 12 := .split 2 0xb7a5b2a5 2 10 (-101574657136445) box30498_6_gram26 box30498_6_gram27
private theorem box30498_6_gram25_checked : box30498_6_gram25.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram21_right = true :=
  Tree.checkToFrom_split_eq box30498_6_gram25_run box30498_6_gram25_left_eq box30498_6_gram25_right_eq box30498_6_gram26_checked box30498_6_gram27_checked

def box30498_6_gram21 : Tree 12 := .split 7 0x50a2a072607270a676a2a082a072 5 10 (80265105305746) box30498_6_gram22 box30498_6_gram25
private theorem box30498_6_gram21_checked : box30498_6_gram21.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram20_left = true :=
  Tree.checkToFrom_split_eq box30498_6_gram21_run box30498_6_gram21_left_eq box30498_6_gram21_right_eq box30498_6_gram22_checked box30498_6_gram25_checked

private def box30498_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram20_right.bind (run row30498Orientation.signs 4 0xa072876242a776a2))).map Grid.toRows)
private def box30498_6_gram30_run0 : Option (Grid 12) := box30498_6_gram30_run0Rows.map Grid.ofRows
private theorem box30498_6_gram30_run0_eq : (box30498_6_gram20_right.bind (run row30498Orientation.signs 4 0xa072876242a776a2)) = box30498_6_gram30_run0 := by decide +kernel

private theorem box30498_6_gram30_run : box30498_6_gram20_right.bind (run row30498Orientation.signs 4 0xa072876242a776a2) = box30498_6_gram30_run0 :=
  box30498_6_gram30_run0_eq

private def box30498_6_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram30_run0 0 0 5 10 (80265105305746) false).map Grid.toRows)
private def box30498_6_gram30_left : Option (Grid 12) := box30498_6_gram30_leftRows.map Grid.ofRows
private theorem box30498_6_gram30_left_eq : splitChild? row30498Orientation.signs box30498_6_gram30_run0 0 0 5 10 (80265105305746) false = box30498_6_gram30_left := by decide +kernel

private def box30498_6_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram30_run0 0 0 5 10 (80265105305746) true).map Grid.toRows)
private def box30498_6_gram30_right : Option (Grid 12) := box30498_6_gram30_rightRows.map Grid.ofRows
private theorem box30498_6_gram30_right_eq : splitChild? row30498Orientation.signs box30498_6_gram30_run0 0 0 5 10 (80265105305746) true = box30498_6_gram30_right := by decide +kernel

private def box30498_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram30_left.bind (run row30498Orientation.signs 6 0x70a6b76265a7b7a5b2a582a5))).map Grid.toRows)
private def box30498_6_gram31_run0 : Option (Grid 12) := box30498_6_gram31_run0Rows.map Grid.ofRows
private theorem box30498_6_gram31_run0_eq : (box30498_6_gram30_left.bind (run row30498Orientation.signs 6 0x70a6b76265a7b7a5b2a582a5)) = box30498_6_gram31_run0 := by decide +kernel

private theorem box30498_6_gram31_run : box30498_6_gram30_left.bind (run row30498Orientation.signs 6 0x70a6b76265a7b7a5b2a582a5) = box30498_6_gram31_run0 :=
  box30498_6_gram31_run0_eq

private def box30498_6_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram31_run0 0 0 2 10 (-78285928836312) false).map Grid.toRows)
private def box30498_6_gram31_left : Option (Grid 12) := box30498_6_gram31_leftRows.map Grid.ofRows
private theorem box30498_6_gram31_left_eq : splitChild? row30498Orientation.signs box30498_6_gram31_run0 0 0 2 10 (-78285928836312) false = box30498_6_gram31_left := by decide +kernel

private def box30498_6_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram31_run0 0 0 2 10 (-78285928836312) true).map Grid.toRows)
private def box30498_6_gram31_right : Option (Grid 12) := box30498_6_gram31_rightRows.map Grid.ofRows
private theorem box30498_6_gram31_right_eq : splitChild? row30498Orientation.signs box30498_6_gram31_run0 0 0 2 10 (-78285928836312) true = box30498_6_gram31_right := by decide +kernel

private def box30498_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram31_left.bind (run row30498Orientation.signs 32 0x957696b595745471712095b774a521a52175b794a15471545471549774a571a5b475a194547171a5a1759175a19471945497a975917591a4a120712095b7a975b76570a2a0827562215095b782a5b76576a275a265a250a2a082a072))).map Grid.toRows)
private def box30498_6_gram32_run0 : Option (Grid 12) := box30498_6_gram32_run0Rows.map Grid.ofRows
private theorem box30498_6_gram32_run0_eq : (box30498_6_gram31_left.bind (run row30498Orientation.signs 32 0x957696b595745471712095b774a521a52175b794a15471545471549774a571a5b475a194547171a5a1759175a19471945497a975917591a4a120712095b7a975b76570a2a0827562215095b782a5b76576a275a265a250a2a082a072)) = box30498_6_gram32_run0 := by decide +kernel

private def box30498_6_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram32_run0.bind (run row30498Orientation.signs 14 0x957696b595745471712095b774a521a52175b794a154715454715497))).map Grid.toRows)
private def box30498_6_gram32_run32 : Option (Grid 12) := box30498_6_gram32_run32Rows.map Grid.ofRows
private theorem box30498_6_gram32_run32_eq : (box30498_6_gram32_run0.bind (run row30498Orientation.signs 14 0x957696b595745471712095b774a521a52175b794a154715454715497)) = box30498_6_gram32_run32 := by decide +kernel

private theorem box30498_6_gram32_run : box30498_6_gram31_left.bind (run row30498Orientation.signs 46 0x957696b595745471712095b774a521a52175b794a15471545471549774a571a5b475a194547171a5a1759175a19471945497a975917591a4a120712095b7a975b76570a2a0827562215095b782a5b76576a275a265a250a2a082a072) = box30498_6_gram32_run32 :=
  run_from_eq row30498Orientation.signs 32 14 0x957696b595745471712095b774a521a52175b794a15471545471549774a571a5b475a194547171a5a1759175a19471945497a975917591a4a120712095b7a975b76570a2a0827562215095b782a5b76576a275a265a250a2a082a072 box30498_6_gram32_run0_eq (box30498_6_gram32_run32_eq)

def box30498_6_gram32 : Tree 12 := .close 46 0x957696b595745471712095b774a521a52175b794a15471545471549774a571a5b475a194547171a5a1759175a19471945497a975917591a4a120712095b7a975b76570a2a0827562215095b782a5b76576a275a265a250a2a082a072
private theorem box30498_6_gram32_checked : box30498_6_gram32.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram31_left = true :=
  Tree.checkToFrom_close_eq box30498_6_gram32_run (by decide +kernel)

private def box30498_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram31_right.bind (run row30498Orientation.signs 32 0x549774a5a975b4759175b7947194547195b7549774a5b4759175b7947194547195b7549774a5b4759175b7945471712095b7549774a521a5b475b794a1545471712095b7549774a521a5b475b794a1545471712095b7549774a521a5b475b794a154547195b774a5b4755471b761712074a521a5a15461525471712074a521a5a15454717120a15254a12150b76570a250a2a0827562a152215082a576a265a250a2a072))).map Grid.toRows)
private def box30498_6_gram33_run0 : Option (Grid 12) := box30498_6_gram33_run0Rows.map Grid.ofRows
private theorem box30498_6_gram33_run0_eq : (box30498_6_gram31_right.bind (run row30498Orientation.signs 32 0x549774a5a975b4759175b7947194547195b7549774a5b4759175b7947194547195b7549774a5b4759175b7945471712095b7549774a521a5b475b794a1545471712095b7549774a521a5b475b794a1545471712095b7549774a521a5b475b794a154547195b774a5b4755471b761712074a521a5a15461525471712074a521a5a15454717120a15254a12150b76570a250a2a0827562a152215082a576a265a250a2a072)) = box30498_6_gram33_run0 := by decide +kernel

private def box30498_6_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram33_run0.bind (run row30498Orientation.signs 32 0x549774a5a975b4759175b7947194547195b7549774a5b4759175b7947194547195b7549774a5b4759175b7945471712095b7549774a521a5b475b794a1545471712095b7549774a521a5b475b794a1545471712095b7549774a521a5b475b794a1545471))).map Grid.toRows)
private def box30498_6_gram33_run32 : Option (Grid 12) := box30498_6_gram33_run32Rows.map Grid.ofRows
private theorem box30498_6_gram33_run32_eq : (box30498_6_gram33_run0.bind (run row30498Orientation.signs 32 0x549774a5a975b4759175b7947194547195b7549774a5b4759175b7947194547195b7549774a5b4759175b7945471712095b7549774a521a5b475b794a1545471712095b7549774a521a5b475b794a1545471712095b7549774a521a5b475b794a1545471)) = box30498_6_gram33_run32 := by decide +kernel

private def box30498_6_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram33_run32.bind (run row30498Orientation.signs 18 0x549774a5a975b4759175b7947194547195b7549774a5b4759175b7947194547195b75497))).map Grid.toRows)
private def box30498_6_gram33_run64 : Option (Grid 12) := box30498_6_gram33_run64Rows.map Grid.ofRows
private theorem box30498_6_gram33_run64_eq : (box30498_6_gram33_run32.bind (run row30498Orientation.signs 18 0x549774a5a975b4759175b7947194547195b7549774a5b4759175b7947194547195b75497)) = box30498_6_gram33_run64 := by decide +kernel

private theorem box30498_6_gram33_run : box30498_6_gram31_right.bind (run row30498Orientation.signs 82 0x549774a5a975b4759175b7947194547195b7549774a5b4759175b7947194547195b7549774a5b4759175b7945471712095b7549774a521a5b475b794a1545471712095b7549774a521a5b475b794a1545471712095b7549774a521a5b475b794a154547195b774a5b4755471b761712074a521a5a15461525471712074a521a5a15454717120a15254a12150b76570a250a2a0827562a152215082a576a265a250a2a072) = box30498_6_gram33_run64 :=
  run_from_eq row30498Orientation.signs 32 50 0x549774a5a975b4759175b7947194547195b7549774a5b4759175b7947194547195b7549774a5b4759175b7945471712095b7549774a521a5b475b794a1545471712095b7549774a521a5b475b794a1545471712095b7549774a521a5b475b794a154547195b774a5b4755471b761712074a521a5a15461525471712074a521a5a15454717120a15254a12150b76570a250a2a0827562a152215082a576a265a250a2a072 box30498_6_gram33_run0_eq (run_from_eq row30498Orientation.signs 32 18 0x549774a5a975b4759175b7947194547195b7549774a5b4759175b7947194547195b7549774a5b4759175b7945471712095b7549774a521a5b475b794a1545471712095b7549774a521a5b475b794a1545471712095b7549774a521a5b475b794a1545471 box30498_6_gram33_run32_eq (box30498_6_gram33_run64_eq))

private def box30498_6_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram33_run64 0 0 5 10 (70231605769118) false).map Grid.toRows)
private def box30498_6_gram33_left : Option (Grid 12) := box30498_6_gram33_leftRows.map Grid.ofRows
private theorem box30498_6_gram33_left_eq : splitChild? row30498Orientation.signs box30498_6_gram33_run64 0 0 5 10 (70231605769118) false = box30498_6_gram33_left := by decide +kernel

private def box30498_6_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram33_run64 0 0 5 10 (70231605769118) true).map Grid.toRows)
private def box30498_6_gram33_right : Option (Grid 12) := box30498_6_gram33_rightRows.map Grid.ofRows
private theorem box30498_6_gram33_right_eq : splitChild? row30498Orientation.signs box30498_6_gram33_run64 0 0 5 10 (70231605769118) true = box30498_6_gram33_right := by decide +kernel

private def box30498_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram33_left.bind (run row30498Orientation.signs 13 0x754171b954b7b49774a5b175b76591a4b794a15465a2a1525471))).map Grid.toRows)
private def box30498_6_gram34_run0 : Option (Grid 12) := box30498_6_gram34_run0Rows.map Grid.ofRows
private theorem box30498_6_gram34_run0_eq : (box30498_6_gram33_left.bind (run row30498Orientation.signs 13 0x754171b954b7b49774a5b175b76591a4b794a15465a2a1525471)) = box30498_6_gram34_run0 := by decide +kernel

private theorem box30498_6_gram34_run : box30498_6_gram33_left.bind (run row30498Orientation.signs 13 0x754171b954b7b49774a5b175b76591a4b794a15465a2a1525471) = box30498_6_gram34_run0 :=
  box30498_6_gram34_run0_eq

def box30498_6_gram34 : Tree 12 := .close 13 0x754171b954b7b49774a5b175b76591a4b794a15465a2a1525471
private theorem box30498_6_gram34_checked : box30498_6_gram34.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram33_left = true :=
  Tree.checkToFrom_close_eq box30498_6_gram34_run (by decide +kernel)

private def box30498_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram33_right.bind (run row30498Orientation.signs 17 0xa69797a696b5a97596759574a9547562547195b774a571a5b765b794a19465a25471))).map Grid.toRows)
private def box30498_6_gram35_run0 : Option (Grid 12) := box30498_6_gram35_run0Rows.map Grid.ofRows
private theorem box30498_6_gram35_run0_eq : (box30498_6_gram33_right.bind (run row30498Orientation.signs 17 0xa69797a696b5a97596759574a9547562547195b774a571a5b765b794a19465a25471)) = box30498_6_gram35_run0 := by decide +kernel

private theorem box30498_6_gram35_run : box30498_6_gram33_right.bind (run row30498Orientation.signs 17 0xa69797a696b5a97596759574a9547562547195b774a571a5b765b794a19465a25471) = box30498_6_gram35_run0 :=
  box30498_6_gram35_run0_eq

def box30498_6_gram35 : Tree 12 := .close 17 0xa69797a696b5a97596759574a9547562547195b774a571a5b765b794a19465a25471
private theorem box30498_6_gram35_checked : box30498_6_gram35.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram33_right = true :=
  Tree.checkToFrom_close_eq box30498_6_gram35_run (by decide +kernel)

def box30498_6_gram33 : Tree 12 := .split 82 0x549774a5a975b4759175b7947194547195b7549774a5b4759175b7947194547195b7549774a5b4759175b7945471712095b7549774a521a5b475b794a1545471712095b7549774a521a5b475b794a1545471712095b7549774a521a5b475b794a154547195b774a5b4755471b761712074a521a5a15461525471712074a521a5a15454717120a15254a12150b76570a250a2a0827562a152215082a576a265a250a2a072 5 10 (70231605769118) box30498_6_gram34 box30498_6_gram35
private theorem box30498_6_gram33_checked : box30498_6_gram33.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram31_right = true :=
  Tree.checkToFrom_split_eq box30498_6_gram33_run box30498_6_gram33_left_eq box30498_6_gram33_right_eq box30498_6_gram34_checked box30498_6_gram35_checked

def box30498_6_gram31 : Tree 12 := .split 6 0x70a6b76265a7b7a5b2a582a5 2 10 (-78285928836312) box30498_6_gram32 box30498_6_gram33
private theorem box30498_6_gram31_checked : box30498_6_gram31.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram30_left = true :=
  Tree.checkToFrom_split_eq box30498_6_gram31_run box30498_6_gram31_left_eq box30498_6_gram31_right_eq box30498_6_gram32_checked box30498_6_gram33_checked

private def box30498_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram30_right.bind (run row30498Orientation.signs 3 0x70a6a08282a5))).map Grid.toRows)
private def box30498_6_gram36_run0 : Option (Grid 12) := box30498_6_gram36_run0Rows.map Grid.ofRows
private theorem box30498_6_gram36_run0_eq : (box30498_6_gram30_right.bind (run row30498Orientation.signs 3 0x70a6a08282a5)) = box30498_6_gram36_run0 := by decide +kernel

private theorem box30498_6_gram36_run : box30498_6_gram30_right.bind (run row30498Orientation.signs 3 0x70a6a08282a5) = box30498_6_gram36_run0 :=
  box30498_6_gram36_run0_eq

private def box30498_6_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram36_run0 0 0 2 10 (-78285928836312) false).map Grid.toRows)
private def box30498_6_gram36_left : Option (Grid 12) := box30498_6_gram36_leftRows.map Grid.ofRows
private theorem box30498_6_gram36_left_eq : splitChild? row30498Orientation.signs box30498_6_gram36_run0 0 0 2 10 (-78285928836312) false = box30498_6_gram36_left := by decide +kernel

private def box30498_6_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram36_run0 0 0 2 10 (-78285928836312) true).map Grid.toRows)
private def box30498_6_gram36_right : Option (Grid 12) := box30498_6_gram36_rightRows.map Grid.ofRows
private theorem box30498_6_gram36_right_eq : splitChild? row30498Orientation.signs box30498_6_gram36_run0 0 0 2 10 (-78285928836312) true = box30498_6_gram36_right := by decide +kernel

private def box30498_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram36_left.bind (run row30498Orientation.signs 6 0x607265a776a275a2a082a072))).map Grid.toRows)
private def box30498_6_gram37_run0 : Option (Grid 12) := box30498_6_gram37_run0Rows.map Grid.ofRows
private theorem box30498_6_gram37_run0_eq : (box30498_6_gram36_left.bind (run row30498Orientation.signs 6 0x607265a776a275a2a082a072)) = box30498_6_gram37_run0 := by decide +kernel

private theorem box30498_6_gram37_run : box30498_6_gram36_left.bind (run row30498Orientation.signs 6 0x607265a776a275a2a082a072) = box30498_6_gram37_run0 :=
  box30498_6_gram37_run0_eq

private def box30498_6_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram37_run0 0 0 5 10 (90298604842374) false).map Grid.toRows)
private def box30498_6_gram37_left : Option (Grid 12) := box30498_6_gram37_leftRows.map Grid.ofRows
private theorem box30498_6_gram37_left_eq : splitChild? row30498Orientation.signs box30498_6_gram37_run0 0 0 5 10 (90298604842374) false = box30498_6_gram37_left := by decide +kernel

private def box30498_6_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram37_run0 0 0 5 10 (90298604842374) true).map Grid.toRows)
private def box30498_6_gram37_right : Option (Grid 12) := box30498_6_gram37_rightRows.map Grid.ofRows
private theorem box30498_6_gram37_right_eq : splitChild? row30498Orientation.signs box30498_6_gram37_run0 0 0 5 10 (90298604842374) true = box30498_6_gram37_right := by decide +kernel

private def box30498_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram37_left.bind (run row30498Orientation.signs 32 0x805484a240724051504154a042a04280549784a574a542a540a550a4a054547150417120541040a62185648081a5a19484a2421084a59175405171205497a975215042ba40ba95b7b497ba75807386a270a250a2a0826082b7627562b052b7a587a5b2a582a5b26575a265a250a2))).map Grid.toRows)
private def box30498_6_gram38_run0 : Option (Grid 12) := box30498_6_gram38_run0Rows.map Grid.ofRows
private theorem box30498_6_gram38_run0_eq : (box30498_6_gram37_left.bind (run row30498Orientation.signs 32 0x805484a240724051504154a042a04280549784a574a542a540a550a4a054547150417120541040a62185648081a5a19484a2421084a59175405171205497a975215042ba40ba95b7b497ba75807386a270a250a2a0826082b7627562b052b7a587a5b2a582a5b26575a265a250a2)) = box30498_6_gram38_run0 := by decide +kernel

private def box30498_6_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram38_run0.bind (run row30498Orientation.signs 23 0x805484a240724051504154a042a04280549784a574a542a540a550a4a054547150417120541040a62185648081a5))).map Grid.toRows)
private def box30498_6_gram38_run32 : Option (Grid 12) := box30498_6_gram38_run32Rows.map Grid.ofRows
private theorem box30498_6_gram38_run32_eq : (box30498_6_gram38_run0.bind (run row30498Orientation.signs 23 0x805484a240724051504154a042a04280549784a574a542a540a550a4a054547150417120541040a62185648081a5)) = box30498_6_gram38_run32 := by decide +kernel

private theorem box30498_6_gram38_run : box30498_6_gram37_left.bind (run row30498Orientation.signs 55 0x805484a240724051504154a042a04280549784a574a542a540a550a4a054547150417120541040a62185648081a5a19484a2421084a59175405171205497a975215042ba40ba95b7b497ba75807386a270a250a2a0826082b7627562b052b7a587a5b2a582a5b26575a265a250a2) = box30498_6_gram38_run32 :=
  run_from_eq row30498Orientation.signs 32 23 0x805484a240724051504154a042a04280549784a574a542a540a550a4a054547150417120541040a62185648081a5a19484a2421084a59175405171205497a975215042ba40ba95b7b497ba75807386a270a250a2a0826082b7627562b052b7a587a5b2a582a5b26575a265a250a2 box30498_6_gram38_run0_eq (box30498_6_gram38_run32_eq)

def box30498_6_gram38 : Tree 12 := .close 55 0x805484a240724051504154a042a04280549784a574a542a540a550a4a054547150417120541040a62185648081a5a19484a2421084a59175405171205497a975215042ba40ba95b7b497ba75807386a270a250a2a0826082b7627562b052b7a587a5b2a582a5b26575a265a250a2
private theorem box30498_6_gram38_checked : box30498_6_gram38.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram37_left = true :=
  Tree.checkToFrom_close_eq box30498_6_gram38_run (by decide +kernel)

private def box30498_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram37_right.bind (run row30498Orientation.signs 9 0x40515497b05295b7b762b7a5b2a575a250a2))).map Grid.toRows)
private def box30498_6_gram39_run0 : Option (Grid 12) := box30498_6_gram39_run0Rows.map Grid.ofRows
private theorem box30498_6_gram39_run0_eq : (box30498_6_gram37_right.bind (run row30498Orientation.signs 9 0x40515497b05295b7b762b7a5b2a575a250a2)) = box30498_6_gram39_run0 := by decide +kernel

private theorem box30498_6_gram39_run : box30498_6_gram37_right.bind (run row30498Orientation.signs 9 0x40515497b05295b7b762b7a5b2a575a250a2) = box30498_6_gram39_run0 :=
  box30498_6_gram39_run0_eq

private def box30498_6_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram39_run0 0 0 2 10 (-84108110911345) false).map Grid.toRows)
private def box30498_6_gram39_left : Option (Grid 12) := box30498_6_gram39_leftRows.map Grid.ofRows
private theorem box30498_6_gram39_left_eq : splitChild? row30498Orientation.signs box30498_6_gram39_run0 0 0 2 10 (-84108110911345) false = box30498_6_gram39_left := by decide +kernel

private def box30498_6_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram39_run0 0 0 2 10 (-84108110911345) true).map Grid.toRows)
private def box30498_6_gram39_right : Option (Grid 12) := box30498_6_gram39_rightRows.map Grid.ofRows
private theorem box30498_6_gram39_right_eq : splitChild? row30498Orientation.signs box30498_6_gram39_run0 0 0 2 10 (-84108110911345) true = box30498_6_gram39_right := by decide +kernel

private def box30498_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram39_left.bind (run row30498Orientation.signs 14 0x50a440515041541040ba54b7b497b76576a275a265a250a2a072ba62))).map Grid.toRows)
private def box30498_6_gram40_run0 : Option (Grid 12) := box30498_6_gram40_run0Rows.map Grid.ofRows
private theorem box30498_6_gram40_run0_eq : (box30498_6_gram39_left.bind (run row30498Orientation.signs 14 0x50a440515041541040ba54b7b497b76576a275a265a250a2a072ba62)) = box30498_6_gram40_run0 := by decide +kernel

private theorem box30498_6_gram40_run : box30498_6_gram39_left.bind (run row30498Orientation.signs 14 0x50a440515041541040ba54b7b497b76576a275a265a250a2a072ba62) = box30498_6_gram40_run0 :=
  box30498_6_gram40_run0_eq

def box30498_6_gram40 : Tree 12 := .close 14 0x50a440515041541040ba54b7b497b76576a275a265a250a2a072ba62
private theorem box30498_6_gram40_checked : box30498_6_gram40.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram39_left = true :=
  Tree.checkToFrom_close_eq box30498_6_gram40_run (by decide +kernel)

private def box30498_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram39_right.bind (run row30498Orientation.signs 15 0x50a440515041541040ba54b7b497ba75b765b06576a275a265a250a2a072))).map Grid.toRows)
private def box30498_6_gram41_run0 : Option (Grid 12) := box30498_6_gram41_run0Rows.map Grid.ofRows
private theorem box30498_6_gram41_run0_eq : (box30498_6_gram39_right.bind (run row30498Orientation.signs 15 0x50a440515041541040ba54b7b497ba75b765b06576a275a265a250a2a072)) = box30498_6_gram41_run0 := by decide +kernel

private theorem box30498_6_gram41_run : box30498_6_gram39_right.bind (run row30498Orientation.signs 15 0x50a440515041541040ba54b7b497ba75b765b06576a275a265a250a2a072) = box30498_6_gram41_run0 :=
  box30498_6_gram41_run0_eq

def box30498_6_gram41 : Tree 12 := .close 15 0x50a440515041541040ba54b7b497ba75b765b06576a275a265a250a2a072
private theorem box30498_6_gram41_checked : box30498_6_gram41.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram39_right = true :=
  Tree.checkToFrom_close_eq box30498_6_gram41_run (by decide +kernel)

def box30498_6_gram39 : Tree 12 := .split 9 0x40515497b05295b7b762b7a5b2a575a250a2 2 10 (-84108110911345) box30498_6_gram40 box30498_6_gram41
private theorem box30498_6_gram39_checked : box30498_6_gram39.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram37_right = true :=
  Tree.checkToFrom_split_eq box30498_6_gram39_run box30498_6_gram39_left_eq box30498_6_gram39_right_eq box30498_6_gram40_checked box30498_6_gram41_checked

def box30498_6_gram37 : Tree 12 := .split 6 0x607265a776a275a2a082a072 5 10 (90298604842374) box30498_6_gram38 box30498_6_gram39
private theorem box30498_6_gram37_checked : box30498_6_gram37.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram36_left = true :=
  Tree.checkToFrom_split_eq box30498_6_gram37_run box30498_6_gram37_left_eq box30498_6_gram37_right_eq box30498_6_gram38_checked box30498_6_gram39_checked

private def box30498_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram36_right.bind (run row30498Orientation.signs 10 0xb762b265807387a2a08265a782a576a275a2a072))).map Grid.toRows)
private def box30498_6_gram42_run0 : Option (Grid 12) := box30498_6_gram42_run0Rows.map Grid.ofRows
private theorem box30498_6_gram42_run0_eq : (box30498_6_gram36_right.bind (run row30498Orientation.signs 10 0xb762b265807387a2a08265a782a576a275a2a072)) = box30498_6_gram42_run0 := by decide +kernel

private theorem box30498_6_gram42_run : box30498_6_gram36_right.bind (run row30498Orientation.signs 10 0xb762b265807387a2a08265a782a576a275a2a072) = box30498_6_gram42_run0 :=
  box30498_6_gram42_run0_eq

private def box30498_6_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram42_run0 0 0 5 10 (90298604842374) false).map Grid.toRows)
private def box30498_6_gram42_left : Option (Grid 12) := box30498_6_gram42_leftRows.map Grid.ofRows
private theorem box30498_6_gram42_left_eq : splitChild? row30498Orientation.signs box30498_6_gram42_run0 0 0 5 10 (90298604842374) false = box30498_6_gram42_left := by decide +kernel

private def box30498_6_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram42_run0 0 0 5 10 (90298604842374) true).map Grid.toRows)
private def box30498_6_gram42_right : Option (Grid 12) := box30498_6_gram42_rightRows.map Grid.ofRows
private theorem box30498_6_gram42_right_eq : splitChild? row30498Orientation.signs box30498_6_gram42_run0 0 0 5 10 (90298604842374) true = box30498_6_gram42_right := by decide +kernel

private def box30498_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram42_left.bind (run row30498Orientation.signs 32 0x90839873907398a2a9b197b1b7918051ba41b7415041812071b950a854b792a7b49774a581a571a521a590a540a5b795a1859175a1b4b1a491a471949574a9549783984254714251a0415041812095b792a7b497549798a584a574a592a542a571a521a5a185b475b17591759574a954a15440825471b761845142514051812071206120549784a574a542a581a571a521a5a1949574547171a5b1759175a19471949175719471209175719450a2a0826152549792b6a9759675917591a48073a1522150a120712095b787a5ba75a97570a250a2a0826082b7627562215095b7b7a582a5b765b26565a250a2))).map Grid.toRows)
private def box30498_6_gram43_run0 : Option (Grid 12) := box30498_6_gram43_run0Rows.map Grid.ofRows
private theorem box30498_6_gram43_run0_eq : (box30498_6_gram42_left.bind (run row30498Orientation.signs 32 0x90839873907398a2a9b197b1b7918051ba41b7415041812071b950a854b792a7b49774a581a571a521a590a540a5b795a1859175a1b4b1a491a471949574a9549783984254714251a0415041812095b792a7b497549798a584a574a592a542a571a521a5a185b475b17591759574a954a15440825471b761845142514051812071206120549784a574a542a581a571a521a5a1949574547171a5b1759175a19471949175719471209175719450a2a0826152549792b6a9759675917591a48073a1522150a120712095b787a5ba75a97570a250a2a0826082b7627562215095b7b7a582a5b765b26565a250a2)) = box30498_6_gram43_run0 := by decide +kernel

private def box30498_6_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram43_run0.bind (run row30498Orientation.signs 32 0x90839873907398a2a9b197b1b7918051ba41b7415041812071b950a854b792a7b49774a581a571a521a590a540a5b795a1859175a1b4b1a491a471949574a9549783984254714251a0415041812095b792a7b497549798a584a574a592a542a571a521a5a185b475b17591759574a954a15440825471b761845142514051812071206120549784a574a542a581a571a521a5a1949574547171a5b1759175a194719491757194712091757194))).map Grid.toRows)
private def box30498_6_gram43_run32 : Option (Grid 12) := box30498_6_gram43_run32Rows.map Grid.ofRows
private theorem box30498_6_gram43_run32_eq : (box30498_6_gram43_run0.bind (run row30498Orientation.signs 32 0x90839873907398a2a9b197b1b7918051ba41b7415041812071b950a854b792a7b49774a581a571a521a590a540a5b795a1859175a1b4b1a491a471949574a9549783984254714251a0415041812095b792a7b497549798a584a574a592a542a571a521a5a185b475b17591759574a954a15440825471b761845142514051812071206120549784a574a542a581a571a521a5a1949574547171a5b1759175a194719491757194712091757194)) = box30498_6_gram43_run32 := by decide +kernel

private def box30498_6_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram43_run32.bind (run row30498Orientation.signs 32 0x90839873907398a2a9b197b1b7918051ba41b7415041812071b950a854b792a7b49774a581a571a521a590a540a5b795a1859175a1b4b1a491a471949574a9549783984254714251a0415041812095b792a7b497549798a584a574a592a542a571a521a5a185b475b1759175))).map Grid.toRows)
private def box30498_6_gram43_run64 : Option (Grid 12) := box30498_6_gram43_run64Rows.map Grid.ofRows
private theorem box30498_6_gram43_run64_eq : (box30498_6_gram43_run32.bind (run row30498Orientation.signs 32 0x90839873907398a2a9b197b1b7918051ba41b7415041812071b950a854b792a7b49774a581a571a521a590a540a5b795a1859175a1b4b1a491a471949574a9549783984254714251a0415041812095b792a7b497549798a584a574a592a542a571a521a5a185b475b1759175)) = box30498_6_gram43_run64 := by decide +kernel

private def box30498_6_gram43_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram43_run64.bind (run row30498Orientation.signs 22 0x90839873907398a2a9b197b1b7918051ba41b7415041812071b950a854b792a7b49774a581a571a521a590a5))).map Grid.toRows)
private def box30498_6_gram43_run96 : Option (Grid 12) := box30498_6_gram43_run96Rows.map Grid.ofRows
private theorem box30498_6_gram43_run96_eq : (box30498_6_gram43_run64.bind (run row30498Orientation.signs 22 0x90839873907398a2a9b197b1b7918051ba41b7415041812071b950a854b792a7b49774a581a571a521a590a5)) = box30498_6_gram43_run96 := by decide +kernel

private theorem box30498_6_gram43_run : box30498_6_gram42_left.bind (run row30498Orientation.signs 118 0x90839873907398a2a9b197b1b7918051ba41b7415041812071b950a854b792a7b49774a581a571a521a590a540a5b795a1859175a1b4b1a491a471949574a9549783984254714251a0415041812095b792a7b497549798a584a574a592a542a571a521a5a185b475b17591759574a954a15440825471b761845142514051812071206120549784a574a542a581a571a521a5a1949574547171a5b1759175a19471949175719471209175719450a2a0826152549792b6a9759675917591a48073a1522150a120712095b787a5ba75a97570a250a2a0826082b7627562215095b7b7a582a5b765b26565a250a2) = box30498_6_gram43_run96 :=
  run_from_eq row30498Orientation.signs 32 86 0x90839873907398a2a9b197b1b7918051ba41b7415041812071b950a854b792a7b49774a581a571a521a590a540a5b795a1859175a1b4b1a491a471949574a9549783984254714251a0415041812095b792a7b497549798a584a574a592a542a571a521a5a185b475b17591759574a954a15440825471b761845142514051812071206120549784a574a542a581a571a521a5a1949574547171a5b1759175a19471949175719471209175719450a2a0826152549792b6a9759675917591a48073a1522150a120712095b787a5ba75a97570a250a2a0826082b7627562215095b7b7a582a5b765b26565a250a2 box30498_6_gram43_run0_eq (run_from_eq row30498Orientation.signs 32 54 0x90839873907398a2a9b197b1b7918051ba41b7415041812071b950a854b792a7b49774a581a571a521a590a540a5b795a1859175a1b4b1a491a471949574a9549783984254714251a0415041812095b792a7b497549798a584a574a592a542a571a521a5a185b475b17591759574a954a15440825471b761845142514051812071206120549784a574a542a581a571a521a5a1949574547171a5b1759175a194719491757194712091757194 box30498_6_gram43_run32_eq (run_from_eq row30498Orientation.signs 32 22 0x90839873907398a2a9b197b1b7918051ba41b7415041812071b950a854b792a7b49774a581a571a521a590a540a5b795a1859175a1b4b1a491a471949574a9549783984254714251a0415041812095b792a7b497549798a584a574a592a542a571a521a5a185b475b1759175 box30498_6_gram43_run64_eq (box30498_6_gram43_run96_eq)))

def box30498_6_gram43 : Tree 12 := .close 118 0x90839873907398a2a9b197b1b7918051ba41b7415041812071b950a854b792a7b49774a581a571a521a590a540a5b795a1859175a1b4b1a491a471949574a9549783984254714251a0415041812095b792a7b497549798a584a574a592a542a571a521a5a185b475b17591759574a954a15440825471b761845142514051812071206120549784a574a542a581a571a521a5a1949574547171a5b1759175a19471949175719471209175719450a2a0826152549792b6a9759675917591a48073a1522150a120712095b787a5ba75a97570a250a2a0826082b7627562215095b7b7a582a5b765b26565a250a2
private theorem box30498_6_gram43_checked : box30498_6_gram43.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram42_left = true :=
  Tree.checkToFrom_close_eq box30498_6_gram43_run (by decide +kernel)

private def box30498_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram42_right.bind (run row30498Orientation.signs 10 0xba75807387a2b05282a5b765b26575a265a250a2))).map Grid.toRows)
private def box30498_6_gram44_run0 : Option (Grid 12) := box30498_6_gram44_run0Rows.map Grid.ofRows
private theorem box30498_6_gram44_run0_eq : (box30498_6_gram42_right.bind (run row30498Orientation.signs 10 0xba75807387a2b05282a5b765b26575a265a250a2)) = box30498_6_gram44_run0 := by decide +kernel

private theorem box30498_6_gram44_run : box30498_6_gram42_right.bind (run row30498Orientation.signs 10 0xba75807387a2b05282a5b765b26575a265a250a2) = box30498_6_gram44_run0 :=
  box30498_6_gram44_run0_eq

private def box30498_6_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram44_run0 0 0 2 10 (-72463746761279) false).map Grid.toRows)
private def box30498_6_gram44_left : Option (Grid 12) := box30498_6_gram44_leftRows.map Grid.ofRows
private theorem box30498_6_gram44_left_eq : splitChild? row30498Orientation.signs box30498_6_gram44_run0 0 0 2 10 (-72463746761279) false = box30498_6_gram44_left := by decide +kernel

private def box30498_6_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram44_run0 0 0 2 10 (-72463746761279) true).map Grid.toRows)
private def box30498_6_gram44_right : Option (Grid 12) := box30498_6_gram44_rightRows.map Grid.ofRows
private theorem box30498_6_gram44_right_eq : splitChild? row30498Orientation.signs box30498_6_gram44_run0 0 0 2 10 (-72463746761279) true = box30498_6_gram44_right := by decide +kernel

private def box30498_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram44_left.bind (run row30498Orientation.signs 32 0x5042405154a042a042505410421042ba40ba50a8b4975497a0b4807387a2b0a2a082ba62b762b0524051504140ba95b754b7b49782a5ba75b765b265b065807387a276a275a265a250a2a082a072))).map Grid.toRows)
private def box30498_6_gram45_run0 : Option (Grid 12) := box30498_6_gram45_run0Rows.map Grid.ofRows
private theorem box30498_6_gram45_run0_eq : (box30498_6_gram44_left.bind (run row30498Orientation.signs 32 0x5042405154a042a042505410421042ba40ba50a8b4975497a0b4807387a2b0a2a082ba62b762b0524051504140ba95b754b7b49782a5ba75b765b265b065807387a276a275a265a250a2a082a072)) = box30498_6_gram45_run0 := by decide +kernel

private def box30498_6_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram45_run0.bind (run row30498Orientation.signs 7 0x5042405154a042a0425054104210))).map Grid.toRows)
private def box30498_6_gram45_run32 : Option (Grid 12) := box30498_6_gram45_run32Rows.map Grid.ofRows
private theorem box30498_6_gram45_run32_eq : (box30498_6_gram45_run0.bind (run row30498Orientation.signs 7 0x5042405154a042a0425054104210)) = box30498_6_gram45_run32 := by decide +kernel

private theorem box30498_6_gram45_run : box30498_6_gram44_left.bind (run row30498Orientation.signs 39 0x5042405154a042a042505410421042ba40ba50a8b4975497a0b4807387a2b0a2a082ba62b762b0524051504140ba95b754b7b49782a5ba75b765b265b065807387a276a275a265a250a2a082a072) = box30498_6_gram45_run32 :=
  run_from_eq row30498Orientation.signs 32 7 0x5042405154a042a042505410421042ba40ba50a8b4975497a0b4807387a2b0a2a082ba62b762b0524051504140ba95b754b7b49782a5ba75b765b265b065807387a276a275a265a250a2a082a072 box30498_6_gram45_run0_eq (box30498_6_gram45_run32_eq)

def box30498_6_gram45 : Tree 12 := .close 39 0x5042405154a042a042505410421042ba40ba50a8b4975497a0b4807387a2b0a2a082ba62b762b0524051504140ba95b754b7b49782a5ba75b765b265b065807387a276a275a265a250a2a082a072
private theorem box30498_6_gram45_checked : box30498_6_gram45.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram44_left = true :=
  Tree.checkToFrom_close_eq box30498_6_gram45_run (by decide +kernel)

private def box30498_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram44_right.bind (run row30498Orientation.signs 25 0x54a054105497a0b4b0a2a0824051504140ba95b754b7b49782a5ba75b765b265b065807387a276a275a265a2b0a250a2a082))).map Grid.toRows)
private def box30498_6_gram46_run0 : Option (Grid 12) := box30498_6_gram46_run0Rows.map Grid.ofRows
private theorem box30498_6_gram46_run0_eq : (box30498_6_gram44_right.bind (run row30498Orientation.signs 25 0x54a054105497a0b4b0a2a0824051504140ba95b754b7b49782a5ba75b765b265b065807387a276a275a265a2b0a250a2a082)) = box30498_6_gram46_run0 := by decide +kernel

private theorem box30498_6_gram46_run : box30498_6_gram44_right.bind (run row30498Orientation.signs 25 0x54a054105497a0b4b0a2a0824051504140ba95b754b7b49782a5ba75b765b265b065807387a276a275a265a2b0a250a2a082) = box30498_6_gram46_run0 :=
  box30498_6_gram46_run0_eq

def box30498_6_gram46 : Tree 12 := .close 25 0x54a054105497a0b4b0a2a0824051504140ba95b754b7b49782a5ba75b765b265b065807387a276a275a265a2b0a250a2a082
private theorem box30498_6_gram46_checked : box30498_6_gram46.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram44_right = true :=
  Tree.checkToFrom_close_eq box30498_6_gram46_run (by decide +kernel)

def box30498_6_gram44 : Tree 12 := .split 10 0xba75807387a2b05282a5b765b26575a265a250a2 2 10 (-72463746761279) box30498_6_gram45 box30498_6_gram46
private theorem box30498_6_gram44_checked : box30498_6_gram44.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram42_right = true :=
  Tree.checkToFrom_split_eq box30498_6_gram44_run box30498_6_gram44_left_eq box30498_6_gram44_right_eq box30498_6_gram45_checked box30498_6_gram46_checked

def box30498_6_gram42 : Tree 12 := .split 10 0xb762b265807387a2a08265a782a576a275a2a072 5 10 (90298604842374) box30498_6_gram43 box30498_6_gram44
private theorem box30498_6_gram42_checked : box30498_6_gram42.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram36_right = true :=
  Tree.checkToFrom_split_eq box30498_6_gram42_run box30498_6_gram42_left_eq box30498_6_gram42_right_eq box30498_6_gram43_checked box30498_6_gram44_checked

def box30498_6_gram36 : Tree 12 := .split 3 0x70a6a08282a5 2 10 (-78285928836312) box30498_6_gram37 box30498_6_gram42
private theorem box30498_6_gram36_checked : box30498_6_gram36.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram30_right = true :=
  Tree.checkToFrom_split_eq box30498_6_gram36_run box30498_6_gram36_left_eq box30498_6_gram36_right_eq box30498_6_gram37_checked box30498_6_gram42_checked

def box30498_6_gram30 : Tree 12 := .split 4 0xa072876242a776a2 5 10 (80265105305746) box30498_6_gram31 box30498_6_gram36
private theorem box30498_6_gram30_checked : box30498_6_gram30.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram20_right = true :=
  Tree.checkToFrom_split_eq box30498_6_gram30_run box30498_6_gram30_left_eq box30498_6_gram30_right_eq box30498_6_gram31_checked box30498_6_gram36_checked

def box30498_6_gram20 : Tree 12 := .split 0 0x0 2 10 (-89930292986378) box30498_6_gram21 box30498_6_gram30
theorem box30498_6_gram20_checked : box30498_6_gram20.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box30498_6_gram20_run box30498_6_gram20_left_eq box30498_6_gram20_right_eq box30498_6_gram21_checked box30498_6_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
