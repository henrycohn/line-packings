module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box12.Bounds

/-! # Gram checks for row 30498 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_12_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram111_left.bind (run row30498Orientation.signs 8 0xb8a26072ba628762b2a576a250a2a072))).map Grid.toRows)
private def box30498_12_gram112_run0 : Option (Grid 12) := box30498_12_gram112_run0Rows.map Grid.ofRows
private theorem box30498_12_gram112_run0_eq : (box30498_12_gram111_left.bind (run row30498Orientation.signs 8 0xb8a26072ba628762b2a576a250a2a072)) = box30498_12_gram112_run0 := by decide +kernel

private theorem box30498_12_gram112_run : box30498_12_gram111_left.bind (run row30498Orientation.signs 8 0xb8a26072ba628762b2a576a250a2a072) = box30498_12_gram112_run0 :=
  box30498_12_gram112_run0_eq

private def box30498_12_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram112_run0 0 0 5 10 (105314905332282) false).map Grid.toRows)
private def box30498_12_gram112_left : Option (Grid 12) := box30498_12_gram112_leftRows.map Grid.ofRows
private theorem box30498_12_gram112_left_eq : splitChild? row30498Orientation.signs box30498_12_gram112_run0 0 0 5 10 (105314905332282) false = box30498_12_gram112_left := by decide +kernel

private def box30498_12_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram112_run0 0 0 5 10 (105314905332282) true).map Grid.toRows)
private def box30498_12_gram112_right : Option (Grid 12) := box30498_12_gram112_rightRows.map Grid.ofRows
private theorem box30498_12_gram112_right_eq : splitChild? row30498Orientation.signs box30498_12_gram112_run0 0 0 5 10 (105314905332282) true = box30498_12_gram112_right := by decide +kernel

private def box30498_12_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram112_left.bind (run row30498Orientation.signs 4 0xa082215050a8b7a5))).map Grid.toRows)
private def box30498_12_gram113_run0 : Option (Grid 12) := box30498_12_gram113_run0Rows.map Grid.ofRows
private theorem box30498_12_gram113_run0_eq : (box30498_12_gram112_left.bind (run row30498Orientation.signs 4 0xa082215050a8b7a5)) = box30498_12_gram113_run0 := by decide +kernel

private theorem box30498_12_gram113_run : box30498_12_gram112_left.bind (run row30498Orientation.signs 4 0xa082215050a8b7a5) = box30498_12_gram113_run0 :=
  box30498_12_gram113_run0_eq

private def box30498_12_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram113_run0 0 0 2 10 (-87463589881359) false).map Grid.toRows)
private def box30498_12_gram113_left : Option (Grid 12) := box30498_12_gram113_leftRows.map Grid.ofRows
private theorem box30498_12_gram113_left_eq : splitChild? row30498Orientation.signs box30498_12_gram113_run0 0 0 2 10 (-87463589881359) false = box30498_12_gram113_left := by decide +kernel

private def box30498_12_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram113_run0 0 0 2 10 (-87463589881359) true).map Grid.toRows)
private def box30498_12_gram113_right : Option (Grid 12) := box30498_12_gram113_rightRows.map Grid.ofRows
private theorem box30498_12_gram113_right_eq : splitChild? row30498Orientation.signs box30498_12_gram113_run0 0 0 2 10 (-87463589881359) true = box30498_12_gram113_right := by decide +kernel

private def box30498_12_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram113_left.bind (run row30498Orientation.signs 22 0x60a4a042405154a242a640a642a56475547171b070a2a08260826072b762b052b2a582a576a265a250a2a072))).map Grid.toRows)
private def box30498_12_gram114_run0 : Option (Grid 12) := box30498_12_gram114_run0Rows.map Grid.ofRows
private theorem box30498_12_gram114_run0_eq : (box30498_12_gram113_left.bind (run row30498Orientation.signs 22 0x60a4a042405154a242a640a642a56475547171b070a2a08260826072b762b052b2a582a576a265a250a2a072)) = box30498_12_gram114_run0 := by decide +kernel

private theorem box30498_12_gram114_run : box30498_12_gram113_left.bind (run row30498Orientation.signs 22 0x60a4a042405154a242a640a642a56475547171b070a2a08260826072b762b052b2a582a576a265a250a2a072) = box30498_12_gram114_run0 :=
  box30498_12_gram114_run0_eq

def box30498_12_gram114 : Tree 12 := .close 22 0x60a4a042405154a242a640a642a56475547171b070a2a08260826072b762b052b2a582a576a265a250a2a072
private theorem box30498_12_gram114_checked : box30498_12_gram114.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram113_left = true :=
  Tree.checkToFrom_close_eq box30498_12_gram114_run (by decide +kernel)

private def box30498_12_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram113_right.bind (run row30498Orientation.signs 20 0x42a640a66475a08260826072b762547171b07150712050a865a782a576a275a2b0a270a250a2a072))).map Grid.toRows)
private def box30498_12_gram115_run0 : Option (Grid 12) := box30498_12_gram115_run0Rows.map Grid.ofRows
private theorem box30498_12_gram115_run0_eq : (box30498_12_gram113_right.bind (run row30498Orientation.signs 20 0x42a640a66475a08260826072b762547171b07150712050a865a782a576a275a2b0a270a250a2a072)) = box30498_12_gram115_run0 := by decide +kernel

private theorem box30498_12_gram115_run : box30498_12_gram113_right.bind (run row30498Orientation.signs 20 0x42a640a66475a08260826072b762547171b07150712050a865a782a576a275a2b0a270a250a2a072) = box30498_12_gram115_run0 :=
  box30498_12_gram115_run0_eq

private def box30498_12_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram115_run0 0 0 5 10 (101458288211778) false).map Grid.toRows)
private def box30498_12_gram115_left : Option (Grid 12) := box30498_12_gram115_leftRows.map Grid.ofRows
private theorem box30498_12_gram115_left_eq : splitChild? row30498Orientation.signs box30498_12_gram115_run0 0 0 5 10 (101458288211778) false = box30498_12_gram115_left := by decide +kernel

private def box30498_12_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram115_run0 0 0 5 10 (101458288211778) true).map Grid.toRows)
private def box30498_12_gram115_right : Option (Grid 12) := box30498_12_gram115_rightRows.map Grid.ofRows
private theorem box30498_12_gram115_right_eq : splitChild? row30498Orientation.signs box30498_12_gram115_run0 0 0 5 10 (101458288211778) true = box30498_12_gram115_right := by decide +kernel

private def box30498_12_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram115_left.bind (run row30498Orientation.signs 15 0x21a5a1b0b1757120215070a250a2a082ba62b05282a5b765b26575a265a2))).map Grid.toRows)
private def box30498_12_gram116_run0 : Option (Grid 12) := box30498_12_gram116_run0Rows.map Grid.ofRows
private theorem box30498_12_gram116_run0_eq : (box30498_12_gram115_left.bind (run row30498Orientation.signs 15 0x21a5a1b0b1757120215070a250a2a082ba62b05282a5b765b26575a265a2)) = box30498_12_gram116_run0 := by decide +kernel

private theorem box30498_12_gram116_run : box30498_12_gram115_left.bind (run row30498Orientation.signs 15 0x21a5a1b0b1757120215070a250a2a082ba62b05282a5b765b26575a265a2) = box30498_12_gram116_run0 :=
  box30498_12_gram116_run0_eq

private def box30498_12_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram116_run0 0 0 2 10 (-84696524954227) false).map Grid.toRows)
private def box30498_12_gram116_left : Option (Grid 12) := box30498_12_gram116_leftRows.map Grid.ofRows
private theorem box30498_12_gram116_left_eq : splitChild? row30498Orientation.signs box30498_12_gram116_run0 0 0 2 10 (-84696524954227) false = box30498_12_gram116_left := by decide +kernel

private def box30498_12_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram116_run0 0 0 2 10 (-84696524954227) true).map Grid.toRows)
private def box30498_12_gram116_right : Option (Grid 12) := box30498_12_gram116_rightRows.map Grid.ofRows
private theorem box30498_12_gram116_right_eq : splitChild? row30498Orientation.signs box30498_12_gram116_run0 0 0 2 10 (-84696524954227) true = box30498_12_gram116_right := by decide +kernel

private def box30498_12_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram116_left.bind (run row30498Orientation.signs 32 0x96b596759574978374a29842547171b084a042a0712092ba92b640a698a584a59675216561a4a954a154807387a264a254a270a2a0826072b05254714051a1b071b06150215095b742a682a542a5ba75a975b175b765b26561a4807387a276a275a265a254a2b0a270a250a2a082a072ba625471))).map Grid.toRows)
private def box30498_12_gram117_run0 : Option (Grid 12) := box30498_12_gram117_run0Rows.map Grid.ofRows
private theorem box30498_12_gram117_run0_eq : (box30498_12_gram116_left.bind (run row30498Orientation.signs 32 0x96b596759574978374a29842547171b084a042a0712092ba92b640a698a584a59675216561a4a954a154807387a264a254a270a2a0826072b05254714051a1b071b06150215095b742a682a542a5ba75a975b175b765b26561a4807387a276a275a265a254a2b0a270a250a2a082a072ba625471)) = box30498_12_gram117_run0 := by decide +kernel

private def box30498_12_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram117_run0.bind (run row30498Orientation.signs 26 0x96b596759574978374a29842547171b084a042a0712092ba92b640a698a584a59675216561a4a954a154807387a264a254a270a2))).map Grid.toRows)
private def box30498_12_gram117_run32 : Option (Grid 12) := box30498_12_gram117_run32Rows.map Grid.ofRows
private theorem box30498_12_gram117_run32_eq : (box30498_12_gram117_run0.bind (run row30498Orientation.signs 26 0x96b596759574978374a29842547171b084a042a0712092ba92b640a698a584a59675216561a4a954a154807387a264a254a270a2)) = box30498_12_gram117_run32 := by decide +kernel

private theorem box30498_12_gram117_run : box30498_12_gram116_left.bind (run row30498Orientation.signs 58 0x96b596759574978374a29842547171b084a042a0712092ba92b640a698a584a59675216561a4a954a154807387a264a254a270a2a0826072b05254714051a1b071b06150215095b742a682a542a5ba75a975b175b765b26561a4807387a276a275a265a254a2b0a270a250a2a082a072ba625471) = box30498_12_gram117_run32 :=
  run_from_eq row30498Orientation.signs 32 26 0x96b596759574978374a29842547171b084a042a0712092ba92b640a698a584a59675216561a4a954a154807387a264a254a270a2a0826072b05254714051a1b071b06150215095b742a682a542a5ba75a975b175b765b26561a4807387a276a275a265a254a2b0a270a250a2a082a072ba625471 box30498_12_gram117_run0_eq (box30498_12_gram117_run32_eq)

def box30498_12_gram117 : Tree 12 := .close 58 0x96b596759574978374a29842547171b084a042a0712092ba92b640a698a584a59675216561a4a954a154807387a264a254a270a2a0826072b05254714051a1b071b06150215095b742a682a542a5ba75a975b175b765b26561a4807387a276a275a265a254a2b0a270a250a2a082a072ba625471
private theorem box30498_12_gram117_checked : box30498_12_gram117.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram116_left = true :=
  Tree.checkToFrom_close_eq box30498_12_gram117_run (by decide +kernel)

private def box30498_12_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram116_right.bind (run row30498Orientation.signs 32 0xa0424051428042ba54b7b49784a57495b47597838073984254714051712092ba549792b698a584a542a521a5a9759675a95487a254a2ba625471a1b071b0215095b742a682a5ba75a975b175b765b265b06576a275a265a2b0a270a250a2a072ba627120))).map Grid.toRows)
private def box30498_12_gram118_run0 : Option (Grid 12) := box30498_12_gram118_run0Rows.map Grid.ofRows
private theorem box30498_12_gram118_run0_eq : (box30498_12_gram116_right.bind (run row30498Orientation.signs 32 0xa0424051428042ba54b7b49784a57495b47597838073984254714051712092ba549792b698a584a542a521a5a9759675a95487a254a2ba625471a1b071b0215095b742a682a5ba75a975b175b765b265b06576a275a265a2b0a270a250a2a072ba627120)) = box30498_12_gram118_run0 := by decide +kernel

private def box30498_12_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram118_run0.bind (run row30498Orientation.signs 18 0xa0424051428042ba54b7b49784a57495b47597838073984254714051712092ba549792b6))).map Grid.toRows)
private def box30498_12_gram118_run32 : Option (Grid 12) := box30498_12_gram118_run32Rows.map Grid.ofRows
private theorem box30498_12_gram118_run32_eq : (box30498_12_gram118_run0.bind (run row30498Orientation.signs 18 0xa0424051428042ba54b7b49784a57495b47597838073984254714051712092ba549792b6)) = box30498_12_gram118_run32 := by decide +kernel

private theorem box30498_12_gram118_run : box30498_12_gram116_right.bind (run row30498Orientation.signs 50 0xa0424051428042ba54b7b49784a57495b47597838073984254714051712092ba549792b698a584a542a521a5a9759675a95487a254a2ba625471a1b071b0215095b742a682a5ba75a975b175b765b265b06576a275a265a2b0a270a250a2a072ba627120) = box30498_12_gram118_run32 :=
  run_from_eq row30498Orientation.signs 32 18 0xa0424051428042ba54b7b49784a57495b47597838073984254714051712092ba549792b698a584a542a521a5a9759675a95487a254a2ba625471a1b071b0215095b742a682a5ba75a975b175b765b265b06576a275a265a2b0a270a250a2a072ba627120 box30498_12_gram118_run0_eq (box30498_12_gram118_run32_eq)

def box30498_12_gram118 : Tree 12 := .close 50 0xa0424051428042ba54b7b49784a57495b47597838073984254714051712092ba549792b698a584a542a521a5a9759675a95487a254a2ba625471a1b071b0215095b742a682a5ba75a975b175b765b265b06576a275a265a2b0a270a250a2a072ba627120
private theorem box30498_12_gram118_checked : box30498_12_gram118.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram116_right = true :=
  Tree.checkToFrom_close_eq box30498_12_gram118_run (by decide +kernel)

def box30498_12_gram116 : Tree 12 := .split 15 0x21a5a1b0b1757120215070a250a2a082ba62b05282a5b765b26575a265a2 2 10 (-84696524954227) box30498_12_gram117 box30498_12_gram118
private theorem box30498_12_gram116_checked : box30498_12_gram116.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram115_left = true :=
  Tree.checkToFrom_split_eq box30498_12_gram116_run box30498_12_gram116_left_eq box30498_12_gram116_right_eq box30498_12_gram117_checked box30498_12_gram118_checked

private def box30498_12_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram115_right.bind (run row30498Orientation.signs 32 0x504154b950a895b7b49740a6b795b4859574978384a260529842a04254714051504142a0712092ba50a895b740a674a521a49274a154978384a264a270a26052a9429842a0425041a1b084a042a02150541092ba92b640a69675b175b865807386a284a264a2a082ba62b762b05260524051504195b7b8a5b7a587a5b2a582a542a5ba75a97575a265a254a250a2))).map Grid.toRows)
private def box30498_12_gram119_run0 : Option (Grid 12) := box30498_12_gram119_run0Rows.map Grid.ofRows
private theorem box30498_12_gram119_run0_eq : (box30498_12_gram115_right.bind (run row30498Orientation.signs 32 0x504154b950a895b7b49740a6b795b4859574978384a260529842a04254714051504142a0712092ba50a895b740a674a521a49274a154978384a264a270a26052a9429842a0425041a1b084a042a02150541092ba92b640a69675b175b865807386a284a264a2a082ba62b762b05260524051504195b7b8a5b7a587a5b2a582a542a5ba75a97575a265a254a250a2)) = box30498_12_gram119_run0 := by decide +kernel

private def box30498_12_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram119_run0.bind (run row30498Orientation.signs 32 0x504154b950a895b7b49740a6b795b4859574978384a260529842a04254714051504142a0712092ba50a895b740a674a521a49274a154978384a264a270a26052a9429842a0425041a1b084a042a0))).map Grid.toRows)
private def box30498_12_gram119_run32 : Option (Grid 12) := box30498_12_gram119_run32Rows.map Grid.ofRows
private theorem box30498_12_gram119_run32_eq : (box30498_12_gram119_run0.bind (run row30498Orientation.signs 32 0x504154b950a895b7b49740a6b795b4859574978384a260529842a04254714051504142a0712092ba50a895b740a674a521a49274a154978384a264a270a26052a9429842a0425041a1b084a042a0)) = box30498_12_gram119_run32 := by decide +kernel

private def box30498_12_gram119_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram119_run32.bind (run row30498Orientation.signs 7 0x504154b950a895b7b49740a6b795))).map Grid.toRows)
private def box30498_12_gram119_run64 : Option (Grid 12) := box30498_12_gram119_run64Rows.map Grid.ofRows
private theorem box30498_12_gram119_run64_eq : (box30498_12_gram119_run32.bind (run row30498Orientation.signs 7 0x504154b950a895b7b49740a6b795)) = box30498_12_gram119_run64 := by decide +kernel

private theorem box30498_12_gram119_run : box30498_12_gram115_right.bind (run row30498Orientation.signs 71 0x504154b950a895b7b49740a6b795b4859574978384a260529842a04254714051504142a0712092ba50a895b740a674a521a49274a154978384a264a270a26052a9429842a0425041a1b084a042a02150541092ba92b640a69675b175b865807386a284a264a2a082ba62b762b05260524051504195b7b8a5b7a587a5b2a582a542a5ba75a97575a265a254a250a2) = box30498_12_gram119_run64 :=
  run_from_eq row30498Orientation.signs 32 39 0x504154b950a895b7b49740a6b795b4859574978384a260529842a04254714051504142a0712092ba50a895b740a674a521a49274a154978384a264a270a26052a9429842a0425041a1b084a042a02150541092ba92b640a69675b175b865807386a284a264a2a082ba62b762b05260524051504195b7b8a5b7a587a5b2a582a542a5ba75a97575a265a254a250a2 box30498_12_gram119_run0_eq (run_from_eq row30498Orientation.signs 32 7 0x504154b950a895b7b49740a6b795b4859574978384a260529842a04254714051504142a0712092ba50a895b740a674a521a49274a154978384a264a270a26052a9429842a0425041a1b084a042a0 box30498_12_gram119_run32_eq (box30498_12_gram119_run64_eq))

def box30498_12_gram119 : Tree 12 := .close 71 0x504154b950a895b7b49740a6b795b4859574978384a260529842a04254714051504142a0712092ba50a895b740a674a521a49274a154978384a264a270a26052a9429842a0425041a1b084a042a02150541092ba92b640a69675b175b865807386a284a264a2a082ba62b762b05260524051504195b7b8a5b7a587a5b2a582a542a5ba75a97575a265a254a250a2
private theorem box30498_12_gram119_checked : box30498_12_gram119.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram115_right = true :=
  Tree.checkToFrom_close_eq box30498_12_gram119_run (by decide +kernel)

def box30498_12_gram115 : Tree 12 := .split 20 0x42a640a66475a08260826072b762547171b07150712050a865a782a576a275a2b0a270a250a2a072 5 10 (101458288211778) box30498_12_gram116 box30498_12_gram119
private theorem box30498_12_gram115_checked : box30498_12_gram115.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram113_right = true :=
  Tree.checkToFrom_split_eq box30498_12_gram115_run box30498_12_gram115_left_eq box30498_12_gram115_right_eq box30498_12_gram116_checked box30498_12_gram119_checked

def box30498_12_gram113 : Tree 12 := .split 4 0xa082215050a8b7a5 2 10 (-87463589881359) box30498_12_gram114 box30498_12_gram115
private theorem box30498_12_gram113_checked : box30498_12_gram113.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram112_left = true :=
  Tree.checkToFrom_split_eq box30498_12_gram113_run box30498_12_gram113_left_eq box30498_12_gram113_right_eq box30498_12_gram114_checked box30498_12_gram115_checked

private def box30498_12_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram112_right.bind (run row30498Orientation.signs 32 0x40a6a08560a4807387a250a240a2a072a042504142a0a24040a660a4a042405140a642a564a254a2547171b042a642a56475b17570a2a0826082547171b075ba82b5b8a570a2a082ba62b762b05250a8b7a5b2a565a250a2))).map Grid.toRows)
private def box30498_12_gram120_run0 : Option (Grid 12) := box30498_12_gram120_run0Rows.map Grid.ofRows
private theorem box30498_12_gram120_run0_eq : (box30498_12_gram112_right.bind (run row30498Orientation.signs 32 0x40a6a08560a4807387a250a240a2a072a042504142a0a24040a660a4a042405140a642a564a254a2547171b042a642a56475b17570a2a0826082547171b075ba82b5b8a570a2a082ba62b762b05250a8b7a5b2a565a250a2)) = box30498_12_gram120_run0 := by decide +kernel

private def box30498_12_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram120_run0.bind (run row30498Orientation.signs 12 0x40a6a08560a4807387a250a240a2a072a042504142a0a240))).map Grid.toRows)
private def box30498_12_gram120_run32 : Option (Grid 12) := box30498_12_gram120_run32Rows.map Grid.ofRows
private theorem box30498_12_gram120_run32_eq : (box30498_12_gram120_run0.bind (run row30498Orientation.signs 12 0x40a6a08560a4807387a250a240a2a072a042504142a0a240)) = box30498_12_gram120_run32 := by decide +kernel

private theorem box30498_12_gram120_run : box30498_12_gram112_right.bind (run row30498Orientation.signs 44 0x40a6a08560a4807387a250a240a2a072a042504142a0a24040a660a4a042405140a642a564a254a2547171b042a642a56475b17570a2a0826082547171b075ba82b5b8a570a2a082ba62b762b05250a8b7a5b2a565a250a2) = box30498_12_gram120_run32 :=
  run_from_eq row30498Orientation.signs 32 12 0x40a6a08560a4807387a250a240a2a072a042504142a0a24040a660a4a042405140a642a564a254a2547171b042a642a56475b17570a2a0826082547171b075ba82b5b8a570a2a082ba62b762b05250a8b7a5b2a565a250a2 box30498_12_gram120_run0_eq (box30498_12_gram120_run32_eq)

def box30498_12_gram120 : Tree 12 := .close 44 0x40a6a08560a4807387a250a240a2a072a042504142a0a24040a660a4a042405140a642a564a254a2547171b042a642a56475b17570a2a0826082547171b075ba82b5b8a570a2a082ba62b762b05250a8b7a5b2a565a250a2
private theorem box30498_12_gram120_checked : box30498_12_gram120.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram112_right = true :=
  Tree.checkToFrom_close_eq box30498_12_gram120_run (by decide +kernel)

def box30498_12_gram112 : Tree 12 := .split 8 0xb8a26072ba628762b2a576a250a2a072 5 10 (105314905332282) box30498_12_gram113 box30498_12_gram120
theorem box30498_12_gram112_checked : box30498_12_gram112.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram111_left = true :=
  Tree.checkToFrom_split_eq box30498_12_gram112_run box30498_12_gram112_left_eq box30498_12_gram112_right_eq box30498_12_gram113_checked box30498_12_gram120_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
