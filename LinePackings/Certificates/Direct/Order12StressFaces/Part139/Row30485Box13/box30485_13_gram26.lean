module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box13.Bounds

/-! # Gram checks for row 30485 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30485_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_13_gram0_right.bind (run row30485Orientation.signs 2 0x76a55061))).map Grid.toRows)
private def box30485_13_gram26_run0 : Option (Grid 12) := box30485_13_gram26_run0Rows.map Grid.ofRows
private theorem box30485_13_gram26_run0_eq : (box30485_13_gram0_right.bind (run row30485Orientation.signs 2 0x76a55061)) = box30485_13_gram26_run0 := by decide +kernel

private theorem box30485_13_gram26_run : box30485_13_gram0_right.bind (run row30485Orientation.signs 2 0x76a55061) = box30485_13_gram26_run0 :=
  box30485_13_gram26_run0_eq

private def box30485_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_13_gram26_run0 0 0 4 5 (81274928122416) false).map Grid.toRows)
private def box30485_13_gram26_left : Option (Grid 12) := box30485_13_gram26_leftRows.map Grid.ofRows
private theorem box30485_13_gram26_left_eq : splitChild? row30485Orientation.signs box30485_13_gram26_run0 0 0 4 5 (81274928122416) false = box30485_13_gram26_left := by decide +kernel

private def box30485_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_13_gram26_run0 0 0 4 5 (81274928122416) true).map Grid.toRows)
private def box30485_13_gram26_right : Option (Grid 12) := box30485_13_gram26_rightRows.map Grid.ofRows
private theorem box30485_13_gram26_right_eq : splitChild? row30485Orientation.signs box30485_13_gram26_run0 0 0 4 5 (81274928122416) true = box30485_13_gram26_right := by decide +kernel

private def box30485_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_13_gram26_left.bind (run row30485Orientation.signs 2 0x508665a4))).map Grid.toRows)
private def box30485_13_gram27_run0 : Option (Grid 12) := box30485_13_gram27_run0Rows.map Grid.ofRows
private theorem box30485_13_gram27_run0_eq : (box30485_13_gram26_left.bind (run row30485Orientation.signs 2 0x508665a4)) = box30485_13_gram27_run0 := by decide +kernel

private theorem box30485_13_gram27_run : box30485_13_gram26_left.bind (run row30485Orientation.signs 2 0x508665a4) = box30485_13_gram27_run0 :=
  box30485_13_gram27_run0_eq

private def box30485_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_13_gram27_run0 0 0 4 5 (54478610112372) false).map Grid.toRows)
private def box30485_13_gram27_left : Option (Grid 12) := box30485_13_gram27_leftRows.map Grid.ofRows
private theorem box30485_13_gram27_left_eq : splitChild? row30485Orientation.signs box30485_13_gram27_run0 0 0 4 5 (54478610112372) false = box30485_13_gram27_left := by decide +kernel

private def box30485_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_13_gram27_run0 0 0 4 5 (54478610112372) true).map Grid.toRows)
private def box30485_13_gram27_right : Option (Grid 12) := box30485_13_gram27_rightRows.map Grid.ofRows
private theorem box30485_13_gram27_right_eq : splitChild? row30485Orientation.signs box30485_13_gram27_run0 0 0 4 5 (54478610112372) true = box30485_13_gram27_right := by decide +kernel

private theorem box30485_13_gram28_run : box30485_13_gram27_left.bind (run row30485Orientation.signs 0 0x0) = box30485_13_gram27_left :=
  run_from_zero row30485Orientation.signs 0 box30485_13_gram27_left

private def box30485_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_13_gram27_left 0 0 5 6 (133982842358505) false).map Grid.toRows)
private def box30485_13_gram28_left : Option (Grid 12) := box30485_13_gram28_leftRows.map Grid.ofRows
private theorem box30485_13_gram28_left_eq : splitChild? row30485Orientation.signs box30485_13_gram27_left 0 0 5 6 (133982842358505) false = box30485_13_gram28_left := by decide +kernel

private def box30485_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_13_gram27_left 0 0 5 6 (133982842358505) true).map Grid.toRows)
private def box30485_13_gram28_right : Option (Grid 12) := box30485_13_gram28_rightRows.map Grid.ofRows
private theorem box30485_13_gram28_right_eq : splitChild? row30485Orientation.signs box30485_13_gram27_left 0 0 5 6 (133982842358505) true = box30485_13_gram28_right := by decide +kernel

private def box30485_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_13_gram28_left.bind (run row30485Orientation.signs 2 0xb762b265))).map Grid.toRows)
private def box30485_13_gram29_run0 : Option (Grid 12) := box30485_13_gram29_run0Rows.map Grid.ofRows
private theorem box30485_13_gram29_run0_eq : (box30485_13_gram28_left.bind (run row30485Orientation.signs 2 0xb762b265)) = box30485_13_gram29_run0 := by decide +kernel

private theorem box30485_13_gram29_run : box30485_13_gram28_left.bind (run row30485Orientation.signs 2 0xb762b265) = box30485_13_gram29_run0 :=
  box30485_13_gram29_run0_eq

private def box30485_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_13_gram29_run0 0 0 4 5 (41080451107350) false).map Grid.toRows)
private def box30485_13_gram29_left : Option (Grid 12) := box30485_13_gram29_leftRows.map Grid.ofRows
private theorem box30485_13_gram29_left_eq : splitChild? row30485Orientation.signs box30485_13_gram29_run0 0 0 4 5 (41080451107350) false = box30485_13_gram29_left := by decide +kernel

private def box30485_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_13_gram29_run0 0 0 4 5 (41080451107350) true).map Grid.toRows)
private def box30485_13_gram29_right : Option (Grid 12) := box30485_13_gram29_rightRows.map Grid.ofRows
private theorem box30485_13_gram29_right_eq : splitChild? row30485Orientation.signs box30485_13_gram29_run0 0 0 4 5 (41080451107350) true = box30485_13_gram29_right := by decide +kernel

private def box30485_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_13_gram29_left.bind (run row30485Orientation.signs 19 0x42b9429792b696b5b475b7949574927496549254b452754295ba42b6b4659574a564b4527542))).map Grid.toRows)
private def box30485_13_gram30_run0 : Option (Grid 12) := box30485_13_gram30_run0Rows.map Grid.ofRows
private theorem box30485_13_gram30_run0_eq : (box30485_13_gram29_left.bind (run row30485Orientation.signs 19 0x42b9429792b696b5b475b7949574927496549254b452754295ba42b6b4659574a564b4527542)) = box30485_13_gram30_run0 := by decide +kernel

private theorem box30485_13_gram30_run : box30485_13_gram29_left.bind (run row30485Orientation.signs 19 0x42b9429792b696b5b475b7949574927496549254b452754295ba42b6b4659574a564b4527542) = box30485_13_gram30_run0 :=
  box30485_13_gram30_run0_eq

def box30485_13_gram30 : Tree 12 := .close 19 0x42b9429792b696b5b475b7949574927496549254b452754295ba42b6b4659574a564b4527542
private theorem box30485_13_gram30_checked : box30485_13_gram30.checkToFrom row30485Orientation.signs (fun _ => false) box30485_13_gram29_left = true :=
  Tree.checkToFrom_close_eq box30485_13_gram30_run (by decide +kernel)

private def box30485_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_13_gram29_right.bind (run row30485Orientation.signs 32 0x42a9a9b7ba97a29792b696b5b7949574a964b754b25474929652b45297427542b2a995b7b497a29792b642a696b596b4a2b4b79495749274b452b7427542b49742a6a2b4b742b2a9b497a29792b642a696b59574a9647562b742b2a9b497a29792b696b59574765475629652b74295baa2b9b49795b692b6b7a5b4a5b4659274a564965476549254))).map Grid.toRows)
private def box30485_13_gram31_run0 : Option (Grid 12) := box30485_13_gram31_run0Rows.map Grid.ofRows
private theorem box30485_13_gram31_run0_eq : (box30485_13_gram29_right.bind (run row30485Orientation.signs 32 0x42a9a9b7ba97a29792b696b5b7949574a964b754b25474929652b45297427542b2a995b7b497a29792b642a696b596b4a2b4b79495749274b452b7427542b49742a6a2b4b742b2a9b497a29792b642a696b59574a9647562b742b2a9b497a29792b696b59574765475629652b74295baa2b9b49795b692b6b7a5b4a5b4659274a564965476549254)) = box30485_13_gram31_run0 := by decide +kernel

private def box30485_13_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_13_gram31_run0.bind (run row30485Orientation.signs 32 0x42a9a9b7ba97a29792b696b5b7949574a964b754b25474929652b45297427542b2a995b7b497a29792b642a696b596b4a2b4b79495749274b452b7427542b49742a6a2b4b742b2a9))).map Grid.toRows)
private def box30485_13_gram31_run32 : Option (Grid 12) := box30485_13_gram31_run32Rows.map Grid.ofRows
private theorem box30485_13_gram31_run32_eq : (box30485_13_gram31_run0.bind (run row30485Orientation.signs 32 0x42a9a9b7ba97a29792b696b5b7949574a964b754b25474929652b45297427542b2a995b7b497a29792b642a696b596b4a2b4b79495749274b452b7427542b49742a6a2b4b742b2a9)) = box30485_13_gram31_run32 := by decide +kernel

private def box30485_13_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_13_gram31_run32.bind (run row30485Orientation.signs 4 0x42a9a9b7ba97a297))).map Grid.toRows)
private def box30485_13_gram31_run64 : Option (Grid 12) := box30485_13_gram31_run64Rows.map Grid.ofRows
private theorem box30485_13_gram31_run64_eq : (box30485_13_gram31_run32.bind (run row30485Orientation.signs 4 0x42a9a9b7ba97a297)) = box30485_13_gram31_run64 := by decide +kernel

private theorem box30485_13_gram31_run : box30485_13_gram29_right.bind (run row30485Orientation.signs 68 0x42a9a9b7ba97a29792b696b5b7949574a964b754b25474929652b45297427542b2a995b7b497a29792b642a696b596b4a2b4b79495749274b452b7427542b49742a6a2b4b742b2a9b497a29792b642a696b59574a9647562b742b2a9b497a29792b696b59574765475629652b74295baa2b9b49795b692b6b7a5b4a5b4659274a564965476549254) = box30485_13_gram31_run64 :=
  run_from_eq row30485Orientation.signs 32 36 0x42a9a9b7ba97a29792b696b5b7949574a964b754b25474929652b45297427542b2a995b7b497a29792b642a696b596b4a2b4b79495749274b452b7427542b49742a6a2b4b742b2a9b497a29792b642a696b59574a9647562b742b2a9b497a29792b696b59574765475629652b74295baa2b9b49795b692b6b7a5b4a5b4659274a564965476549254 box30485_13_gram31_run0_eq (run_from_eq row30485Orientation.signs 32 4 0x42a9a9b7ba97a29792b696b5b7949574a964b754b25474929652b45297427542b2a995b7b497a29792b642a696b596b4a2b4b79495749274b452b7427542b49742a6a2b4b742b2a9 box30485_13_gram31_run32_eq (box30485_13_gram31_run64_eq))

def box30485_13_gram31 : Tree 12 := .close 68 0x42a9a9b7ba97a29792b696b5b7949574a964b754b25474929652b45297427542b2a995b7b497a29792b642a696b596b4a2b4b79495749274b452b7427542b49742a6a2b4b742b2a9b497a29792b642a696b59574a9647562b742b2a9b497a29792b696b59574765475629652b74295baa2b9b49795b692b6b7a5b4a5b4659274a564965476549254
private theorem box30485_13_gram31_checked : box30485_13_gram31.checkToFrom row30485Orientation.signs (fun _ => false) box30485_13_gram29_right = true :=
  Tree.checkToFrom_close_eq box30485_13_gram31_run (by decide +kernel)

def box30485_13_gram29 : Tree 12 := .split 2 0xb762b265 4 5 (41080451107350) box30485_13_gram30 box30485_13_gram31
private theorem box30485_13_gram29_checked : box30485_13_gram29.checkToFrom row30485Orientation.signs (fun _ => false) box30485_13_gram28_left = true :=
  Tree.checkToFrom_split_eq box30485_13_gram29_run box30485_13_gram29_left_eq box30485_13_gram29_right_eq box30485_13_gram30_checked box30485_13_gram31_checked

private def box30485_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_13_gram28_right.bind (run row30485Orientation.signs 3 0x806260525061))).map Grid.toRows)
private def box30485_13_gram32_run0 : Option (Grid 12) := box30485_13_gram32_run0Rows.map Grid.ofRows
private theorem box30485_13_gram32_run0_eq : (box30485_13_gram28_right.bind (run row30485Orientation.signs 3 0x806260525061)) = box30485_13_gram32_run0 := by decide +kernel

private theorem box30485_13_gram32_run : box30485_13_gram28_right.bind (run row30485Orientation.signs 3 0x806260525061) = box30485_13_gram32_run0 :=
  box30485_13_gram32_run0_eq

def box30485_13_gram32 : Tree 12 := .close 3 0x806260525061
private theorem box30485_13_gram32_checked : box30485_13_gram32.checkToFrom row30485Orientation.signs (fun _ => false) box30485_13_gram28_right = true :=
  Tree.checkToFrom_close_eq box30485_13_gram32_run (by decide +kernel)

def box30485_13_gram28 : Tree 12 := .split 0 0x0 5 6 (133982842358505) box30485_13_gram29 box30485_13_gram32
private theorem box30485_13_gram28_checked : box30485_13_gram28.checkToFrom row30485Orientation.signs (fun _ => false) box30485_13_gram27_left = true :=
  Tree.checkToFrom_split_eq box30485_13_gram28_run box30485_13_gram28_left_eq box30485_13_gram28_right_eq box30485_13_gram29_checked box30485_13_gram32_checked

private def box30485_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_13_gram27_right.bind (run row30485Orientation.signs 31 0xb497b742b497b742b497b742b2a9b497a29792b6b742b497b742b497b742b497a154b762b452b2a9a29792b6b7a5b26565a49274a5649654925470544051))).map Grid.toRows)
private def box30485_13_gram33_run0 : Option (Grid 12) := box30485_13_gram33_run0Rows.map Grid.ofRows
private theorem box30485_13_gram33_run0_eq : (box30485_13_gram27_right.bind (run row30485Orientation.signs 31 0xb497b742b497b742b497b742b2a9b497a29792b6b742b497b742b497b742b497a154b762b452b2a9a29792b6b7a5b26565a49274a5649654925470544051)) = box30485_13_gram33_run0 := by decide +kernel

private theorem box30485_13_gram33_run : box30485_13_gram27_right.bind (run row30485Orientation.signs 31 0xb497b742b497b742b497b742b2a9b497a29792b6b742b497b742b497b742b497a154b762b452b2a9a29792b6b7a5b26565a49274a5649654925470544051) = box30485_13_gram33_run0 :=
  box30485_13_gram33_run0_eq

private def box30485_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_13_gram33_run0 0 0 5 6 (127124743535319) false).map Grid.toRows)
private def box30485_13_gram33_left : Option (Grid 12) := box30485_13_gram33_leftRows.map Grid.ofRows
private theorem box30485_13_gram33_left_eq : splitChild? row30485Orientation.signs box30485_13_gram33_run0 0 0 5 6 (127124743535319) false = box30485_13_gram33_left := by decide +kernel

private def box30485_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_13_gram33_run0 0 0 5 6 (127124743535319) true).map Grid.toRows)
private def box30485_13_gram33_right : Option (Grid 12) := box30485_13_gram33_rightRows.map Grid.ofRows
private theorem box30485_13_gram33_right_eq : splitChild? row30485Orientation.signs box30485_13_gram33_run0 0 0 5 6 (127124743535319) true = box30485_13_gram33_right := by decide +kernel

private def box30485_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_13_gram33_left.bind (run row30485Orientation.signs 32 0x754174ba71b9b7a9b4a9a9b754b7ba97b497b17591747154b7427541712074ba71bab7a9b49742a6a2b4b79421547054b4a2749240727562b742712092bab497a29742a676a2b742218092baa2b9b497a29792b6b26581652165b742))).map Grid.toRows)
private def box30485_13_gram34_run0 : Option (Grid 12) := box30485_13_gram34_run0Rows.map Grid.ofRows
private theorem box30485_13_gram34_run0_eq : (box30485_13_gram33_left.bind (run row30485Orientation.signs 32 0x754174ba71b9b7a9b4a9a9b754b7ba97b497b17591747154b7427541712074ba71bab7a9b49742a6a2b4b79421547054b4a2749240727562b742712092bab497a29742a676a2b742218092baa2b9b497a29792b6b26581652165b742)) = box30485_13_gram34_run0 := by decide +kernel

private def box30485_13_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_13_gram34_run0.bind (run row30485Orientation.signs 14 0x754174ba71b9b7a9b4a9a9b754b7ba97b497b17591747154b7427541))).map Grid.toRows)
private def box30485_13_gram34_run32 : Option (Grid 12) := box30485_13_gram34_run32Rows.map Grid.ofRows
private theorem box30485_13_gram34_run32_eq : (box30485_13_gram34_run0.bind (run row30485Orientation.signs 14 0x754174ba71b9b7a9b4a9a9b754b7ba97b497b17591747154b7427541)) = box30485_13_gram34_run32 := by decide +kernel

private theorem box30485_13_gram34_run : box30485_13_gram33_left.bind (run row30485Orientation.signs 46 0x754174ba71b9b7a9b4a9a9b754b7ba97b497b17591747154b7427541712074ba71bab7a9b49742a6a2b4b79421547054b4a2749240727562b742712092bab497a29742a676a2b742218092baa2b9b497a29792b6b26581652165b742) = box30485_13_gram34_run32 :=
  run_from_eq row30485Orientation.signs 32 14 0x754174ba71b9b7a9b4a9a9b754b7ba97b497b17591747154b7427541712074ba71bab7a9b49742a6a2b4b79421547054b4a2749240727562b742712092bab497a29742a676a2b742218092baa2b9b497a29792b6b26581652165b742 box30485_13_gram34_run0_eq (box30485_13_gram34_run32_eq)

def box30485_13_gram34 : Tree 12 := .close 46 0x754174ba71b9b7a9b4a9a9b754b7ba97b497b17591747154b7427541712074ba71bab7a9b49742a6a2b4b79421547054b4a2749240727562b742712092bab497a29742a676a2b742218092baa2b9b497a29792b6b26581652165b742
private theorem box30485_13_gram34_checked : box30485_13_gram34.checkToFrom row30485Orientation.signs (fun _ => false) box30485_13_gram33_left = true :=
  Tree.checkToFrom_close_eq box30485_13_gram34_run (by decide +kernel)

private def box30485_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_13_gram33_right.bind (run row30485Orientation.signs 10 0xa972a94292baa2b9a297429792b6b265a9649654))).map Grid.toRows)
private def box30485_13_gram35_run0 : Option (Grid 12) := box30485_13_gram35_run0Rows.map Grid.ofRows
private theorem box30485_13_gram35_run0_eq : (box30485_13_gram33_right.bind (run row30485Orientation.signs 10 0xa972a94292baa2b9a297429792b6b265a9649654)) = box30485_13_gram35_run0 := by decide +kernel

private theorem box30485_13_gram35_run : box30485_13_gram33_right.bind (run row30485Orientation.signs 10 0xa972a94292baa2b9a297429792b6b265a9649654) = box30485_13_gram35_run0 :=
  box30485_13_gram35_run0_eq

def box30485_13_gram35 : Tree 12 := .close 10 0xa972a94292baa2b9a297429792b6b265a9649654
private theorem box30485_13_gram35_checked : box30485_13_gram35.checkToFrom row30485Orientation.signs (fun _ => false) box30485_13_gram33_right = true :=
  Tree.checkToFrom_close_eq box30485_13_gram35_run (by decide +kernel)

def box30485_13_gram33 : Tree 12 := .split 31 0xb497b742b497b742b497b742b2a9b497a29792b6b742b497b742b497b742b497a154b762b452b2a9a29792b6b7a5b26565a49274a5649654925470544051 5 6 (127124743535319) box30485_13_gram34 box30485_13_gram35
private theorem box30485_13_gram33_checked : box30485_13_gram33.checkToFrom row30485Orientation.signs (fun _ => false) box30485_13_gram27_right = true :=
  Tree.checkToFrom_split_eq box30485_13_gram33_run box30485_13_gram33_left_eq box30485_13_gram33_right_eq box30485_13_gram34_checked box30485_13_gram35_checked

def box30485_13_gram27 : Tree 12 := .split 2 0x508665a4 4 5 (54478610112372) box30485_13_gram28 box30485_13_gram33
private theorem box30485_13_gram27_checked : box30485_13_gram27.checkToFrom row30485Orientation.signs (fun _ => false) box30485_13_gram26_left = true :=
  Tree.checkToFrom_split_eq box30485_13_gram27_run box30485_13_gram27_left_eq box30485_13_gram27_right_eq box30485_13_gram28_checked box30485_13_gram33_checked

private def box30485_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_13_gram26_right.bind (run row30485Orientation.signs 5 0x70434382846570544051))).map Grid.toRows)
private def box30485_13_gram36_run0 : Option (Grid 12) := box30485_13_gram36_run0Rows.map Grid.ofRows
private theorem box30485_13_gram36_run0_eq : (box30485_13_gram26_right.bind (run row30485Orientation.signs 5 0x70434382846570544051)) = box30485_13_gram36_run0 := by decide +kernel

private theorem box30485_13_gram36_run : box30485_13_gram26_right.bind (run row30485Orientation.signs 5 0x70434382846570544051) = box30485_13_gram36_run0 :=
  box30485_13_gram36_run0_eq

def box30485_13_gram36 : Tree 12 := .close 5 0x70434382846570544051
private theorem box30485_13_gram36_checked : box30485_13_gram36.checkToFrom row30485Orientation.signs (fun _ => false) box30485_13_gram26_right = true :=
  Tree.checkToFrom_close_eq box30485_13_gram36_run (by decide +kernel)

def box30485_13_gram26 : Tree 12 := .split 2 0x76a55061 4 5 (81274928122416) box30485_13_gram27 box30485_13_gram36
theorem box30485_13_gram26_checked : box30485_13_gram26.checkToFrom row30485Orientation.signs (fun _ => false) box30485_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box30485_13_gram26_run box30485_13_gram26_left_eq box30485_13_gram26_right_eq box30485_13_gram27_checked box30485_13_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
