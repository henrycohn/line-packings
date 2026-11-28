module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box11.Bounds

/-! # Gram checks for row 30498 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_11_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram90_right.bind (run row30498Orientation.signs 17 0x42a6608275ba64ba87b5ba75b860b762b05253a850a8b497b8a5b7a5b2a5a37550a2))).map Grid.toRows)
private def box30498_11_gram126_run0 : Option (Grid 12) := box30498_11_gram126_run0Rows.map Grid.ofRows
private theorem box30498_11_gram126_run0_eq : (box30498_11_gram90_right.bind (run row30498Orientation.signs 17 0x42a6608275ba64ba87b5ba75b860b762b05253a850a8b497b8a5b7a5b2a5a37550a2)) = box30498_11_gram126_run0 := by decide +kernel

private theorem box30498_11_gram126_run : box30498_11_gram90_right.bind (run row30498Orientation.signs 17 0x42a6608275ba64ba87b5ba75b860b762b05253a850a8b497b8a5b7a5b2a5a37550a2) = box30498_11_gram126_run0 :=
  box30498_11_gram126_run0_eq

private def box30498_11_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram126_run0 0 0 2 10 (-81468816110441) false).map Grid.toRows)
private def box30498_11_gram126_left : Option (Grid 12) := box30498_11_gram126_leftRows.map Grid.ofRows
private theorem box30498_11_gram126_left_eq : splitChild? row30498Orientation.signs box30498_11_gram126_run0 0 0 2 10 (-81468816110441) false = box30498_11_gram126_left := by decide +kernel

private def box30498_11_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram126_run0 0 0 2 10 (-81468816110441) true).map Grid.toRows)
private def box30498_11_gram126_right : Option (Grid 12) := box30498_11_gram126_rightRows.map Grid.ofRows
private theorem box30498_11_gram126_right_eq : splitChild? row30498Orientation.signs box30498_11_gram126_run0 0 0 2 10 (-81468816110441) true = box30498_11_gram126_right := by decide +kernel

private def box30498_11_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram126_left.bind (run row30498Orientation.signs 24 0x60a4a05454a2607254714051504171b0541075ba64ba50a842a640a6647576a265a254a2b0a270a250a2a082a072ba52))).map Grid.toRows)
private def box30498_11_gram127_run0 : Option (Grid 12) := box30498_11_gram127_run0Rows.map Grid.ofRows
private theorem box30498_11_gram127_run0_eq : (box30498_11_gram126_left.bind (run row30498Orientation.signs 24 0x60a4a05454a2607254714051504171b0541075ba64ba50a842a640a6647576a265a254a2b0a270a250a2a082a072ba52)) = box30498_11_gram127_run0 := by decide +kernel

private theorem box30498_11_gram127_run : box30498_11_gram126_left.bind (run row30498Orientation.signs 24 0x60a4a05454a2607254714051504171b0541075ba64ba50a842a640a6647576a265a254a2b0a270a250a2a082a072ba52) = box30498_11_gram127_run0 :=
  box30498_11_gram127_run0_eq

def box30498_11_gram127 : Tree 12 := .close 24 0x60a4a05454a2607254714051504171b0541075ba64ba50a842a640a6647576a265a254a2b0a270a250a2a082a072ba52
private theorem box30498_11_gram127_checked : box30498_11_gram127.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram126_left = true :=
  Tree.checkToFrom_close_eq box30498_11_gram127_run (by decide +kernel)

private def box30498_11_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram126_right.bind (run row30498Orientation.signs 15 0x82b54051b8a054a7807387a2a08275ba71ba82b5b8a5b8a250a2a072ba62))).map Grid.toRows)
private def box30498_11_gram128_run0 : Option (Grid 12) := box30498_11_gram128_run0Rows.map Grid.ofRows
private theorem box30498_11_gram128_run0_eq : (box30498_11_gram126_right.bind (run row30498Orientation.signs 15 0x82b54051b8a054a7807387a2a08275ba71ba82b5b8a5b8a250a2a072ba62)) = box30498_11_gram128_run0 := by decide +kernel

private theorem box30498_11_gram128_run : box30498_11_gram126_right.bind (run row30498Orientation.signs 15 0x82b54051b8a054a7807387a2a08275ba71ba82b5b8a5b8a250a2a072ba62) = box30498_11_gram128_run0 :=
  box30498_11_gram128_run0_eq

private def box30498_11_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram128_run0 0 0 5 10 (121854595826295) false).map Grid.toRows)
private def box30498_11_gram128_left : Option (Grid 12) := box30498_11_gram128_leftRows.map Grid.ofRows
private theorem box30498_11_gram128_left_eq : splitChild? row30498Orientation.signs box30498_11_gram128_run0 0 0 5 10 (121854595826295) false = box30498_11_gram128_left := by decide +kernel

private def box30498_11_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram128_run0 0 0 5 10 (121854595826295) true).map Grid.toRows)
private def box30498_11_gram128_right : Option (Grid 12) := box30498_11_gram128_rightRows.map Grid.ofRows
private theorem box30498_11_gram128_right_eq : splitChild? row30498Orientation.signs box30498_11_gram128_run0 0 0 5 10 (121854595826295) true = box30498_11_gram128_right := by decide +kernel

private def box30498_11_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram128_left.bind (run row30498Orientation.signs 31 0x541042a640a684a56480541040a684a5807384a240516480541054a742a640a687a587a286a2a0826082648075ba50a840a682b5b8a584a5807387a270a2))).map Grid.toRows)
private def box30498_11_gram129_run0 : Option (Grid 12) := box30498_11_gram129_run0Rows.map Grid.ofRows
private theorem box30498_11_gram129_run0_eq : (box30498_11_gram128_left.bind (run row30498Orientation.signs 31 0x541042a640a684a56480541040a684a5807384a240516480541054a742a640a687a587a286a2a0826082648075ba50a840a682b5b8a584a5807387a270a2)) = box30498_11_gram129_run0 := by decide +kernel

private theorem box30498_11_gram129_run : box30498_11_gram128_left.bind (run row30498Orientation.signs 31 0x541042a640a684a56480541040a684a5807384a240516480541054a742a640a687a587a286a2a0826082648075ba50a840a682b5b8a584a5807387a270a2) = box30498_11_gram129_run0 :=
  box30498_11_gram129_run0_eq

private def box30498_11_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram129_run0 0 0 2 10 (-75871531539907) false).map Grid.toRows)
private def box30498_11_gram129_left : Option (Grid 12) := box30498_11_gram129_leftRows.map Grid.ofRows
private theorem box30498_11_gram129_left_eq : splitChild? row30498Orientation.signs box30498_11_gram129_run0 0 0 2 10 (-75871531539907) false = box30498_11_gram129_left := by decide +kernel

private def box30498_11_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram129_run0 0 0 2 10 (-75871531539907) true).map Grid.toRows)
private def box30498_11_gram129_right : Option (Grid 12) := box30498_11_gram129_rightRows.map Grid.ofRows
private theorem box30498_11_gram129_right_eq : splitChild? row30498Orientation.signs box30498_11_gram129_run0 0 0 2 10 (-75871531539907) true = box30498_11_gram129_right := by decide +kernel

private def box30498_11_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram129_left.bind (run row30498Orientation.signs 10 0x60a4a042405142a640a642a554a250a2a082a072))).map Grid.toRows)
private def box30498_11_gram130_run0 : Option (Grid 12) := box30498_11_gram130_run0Rows.map Grid.ofRows
private theorem box30498_11_gram130_run0_eq : (box30498_11_gram129_left.bind (run row30498Orientation.signs 10 0x60a4a042405142a640a642a554a250a2a082a072)) = box30498_11_gram130_run0 := by decide +kernel

private theorem box30498_11_gram130_run : box30498_11_gram129_left.bind (run row30498Orientation.signs 10 0x60a4a042405142a640a642a554a250a2a082a072) = box30498_11_gram130_run0 :=
  box30498_11_gram130_run0_eq

def box30498_11_gram130 : Tree 12 := .close 10 0x60a4a042405142a640a642a554a250a2a082a072
private theorem box30498_11_gram130_checked : box30498_11_gram130.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram129_left = true :=
  Tree.checkToFrom_close_eq box30498_11_gram130_run (by decide +kernel)

private def box30498_11_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram129_right.bind (run row30498Orientation.signs 32 0xb094907497839083904387a274a290a280a24392b05240529842a04270425042983242514051b4a0215032402140541092ba43b950a8b49740a682b543759274978384a2b0a260a2a9429842a04240515041b8a0b4a042a0541092ba53a850a8b3a732a740a6a3759274807384a264a2b0a260a2a942a0424051504142a0215092ba53a850a854a740a687a5ba75a37575a260a2a942a0424051504142a06480428092ba75a840a684a5a975807387a286a254a2a0825471405171b042a682b5b8a554a2b0a270a250a2a072ba626480))).map Grid.toRows)
private def box30498_11_gram131_run0 : Option (Grid 12) := box30498_11_gram131_run0Rows.map Grid.ofRows
private theorem box30498_11_gram131_run0_eq : (box30498_11_gram129_right.bind (run row30498Orientation.signs 32 0xb094907497839083904387a274a290a280a24392b05240529842a04270425042983242514051b4a0215032402140541092ba43b950a8b49740a682b543759274978384a2b0a260a2a9429842a04240515041b8a0b4a042a0541092ba53a850a8b3a732a740a6a3759274807384a264a2b0a260a2a942a0424051504142a0215092ba53a850a854a740a687a5ba75a37575a260a2a942a0424051504142a06480428092ba75a840a684a5a975807387a286a254a2a0825471405171b042a682b5b8a554a2b0a270a250a2a072ba626480)) = box30498_11_gram131_run0 := by decide +kernel

private def box30498_11_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram131_run0.bind (run row30498Orientation.signs 32 0xb094907497839083904387a274a290a280a24392b05240529842a04270425042983242514051b4a0215032402140541092ba43b950a8b49740a682b543759274978384a2b0a260a2a9429842a04240515041b8a0b4a042a0541092ba53a850a8b3a732a740a6a3759274807384a264a2b0a260a2a942a0424051504142a0215092ba53a850a854a740a687a5ba75a375))).map Grid.toRows)
private def box30498_11_gram131_run32 : Option (Grid 12) := box30498_11_gram131_run32Rows.map Grid.ofRows
private theorem box30498_11_gram131_run32_eq : (box30498_11_gram131_run0.bind (run row30498Orientation.signs 32 0xb094907497839083904387a274a290a280a24392b05240529842a04270425042983242514051b4a0215032402140541092ba43b950a8b49740a682b543759274978384a2b0a260a2a9429842a04240515041b8a0b4a042a0541092ba53a850a8b3a732a740a6a3759274807384a264a2b0a260a2a942a0424051504142a0215092ba53a850a854a740a687a5ba75a375)) = box30498_11_gram131_run32 := by decide +kernel

private def box30498_11_gram131_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram131_run32.bind (run row30498Orientation.signs 32 0xb094907497839083904387a274a290a280a24392b05240529842a04270425042983242514051b4a0215032402140541092ba43b950a8b49740a682b543759274978384a2b0a260a2a9429842a0424051))).map Grid.toRows)
private def box30498_11_gram131_run64 : Option (Grid 12) := box30498_11_gram131_run64Rows.map Grid.ofRows
private theorem box30498_11_gram131_run64_eq : (box30498_11_gram131_run32.bind (run row30498Orientation.signs 32 0xb094907497839083904387a274a290a280a24392b05240529842a04270425042983242514051b4a0215032402140541092ba43b950a8b49740a682b543759274978384a2b0a260a2a9429842a0424051)) = box30498_11_gram131_run64 := by decide +kernel

private def box30498_11_gram131_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram131_run64.bind (run row30498Orientation.signs 8 0xb094907497839083904387a274a290a2))).map Grid.toRows)
private def box30498_11_gram131_run96 : Option (Grid 12) := box30498_11_gram131_run96Rows.map Grid.ofRows
private theorem box30498_11_gram131_run96_eq : (box30498_11_gram131_run64.bind (run row30498Orientation.signs 8 0xb094907497839083904387a274a290a2)) = box30498_11_gram131_run96 := by decide +kernel

private theorem box30498_11_gram131_run : box30498_11_gram129_right.bind (run row30498Orientation.signs 104 0xb094907497839083904387a274a290a280a24392b05240529842a04270425042983242514051b4a0215032402140541092ba43b950a8b49740a682b543759274978384a2b0a260a2a9429842a04240515041b8a0b4a042a0541092ba53a850a8b3a732a740a6a3759274807384a264a2b0a260a2a942a0424051504142a0215092ba53a850a854a740a687a5ba75a37575a260a2a942a0424051504142a06480428092ba75a840a684a5a975807387a286a254a2a0825471405171b042a682b5b8a554a2b0a270a250a2a072ba626480) = box30498_11_gram131_run96 :=
  run_from_eq row30498Orientation.signs 32 72 0xb094907497839083904387a274a290a280a24392b05240529842a04270425042983242514051b4a0215032402140541092ba43b950a8b49740a682b543759274978384a2b0a260a2a9429842a04240515041b8a0b4a042a0541092ba53a850a8b3a732a740a6a3759274807384a264a2b0a260a2a942a0424051504142a0215092ba53a850a854a740a687a5ba75a37575a260a2a942a0424051504142a06480428092ba75a840a684a5a975807387a286a254a2a0825471405171b042a682b5b8a554a2b0a270a250a2a072ba626480 box30498_11_gram131_run0_eq (run_from_eq row30498Orientation.signs 32 40 0xb094907497839083904387a274a290a280a24392b05240529842a04270425042983242514051b4a0215032402140541092ba43b950a8b49740a682b543759274978384a2b0a260a2a9429842a04240515041b8a0b4a042a0541092ba53a850a8b3a732a740a6a3759274807384a264a2b0a260a2a942a0424051504142a0215092ba53a850a854a740a687a5ba75a375 box30498_11_gram131_run32_eq (run_from_eq row30498Orientation.signs 32 8 0xb094907497839083904387a274a290a280a24392b05240529842a04270425042983242514051b4a0215032402140541092ba43b950a8b49740a682b543759274978384a2b0a260a2a9429842a0424051 box30498_11_gram131_run64_eq (box30498_11_gram131_run96_eq)))

def box30498_11_gram131 : Tree 12 := .close 104 0xb094907497839083904387a274a290a280a24392b05240529842a04270425042983242514051b4a0215032402140541092ba43b950a8b49740a682b543759274978384a2b0a260a2a9429842a04240515041b8a0b4a042a0541092ba53a850a8b3a732a740a6a3759274807384a264a2b0a260a2a942a0424051504142a0215092ba53a850a854a740a687a5ba75a37575a260a2a942a0424051504142a06480428092ba75a840a684a5a975807387a286a254a2a0825471405171b042a682b5b8a554a2b0a270a250a2a072ba626480
private theorem box30498_11_gram131_checked : box30498_11_gram131.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram129_right = true :=
  Tree.checkToFrom_close_eq box30498_11_gram131_run (by decide +kernel)

def box30498_11_gram129 : Tree 12 := .split 31 0x541042a640a684a56480541040a684a5807384a240516480541054a742a640a687a587a286a2a0826082648075ba50a840a682b5b8a584a5807387a270a2 2 10 (-75871531539907) box30498_11_gram130 box30498_11_gram131
private theorem box30498_11_gram129_checked : box30498_11_gram129.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram128_left = true :=
  Tree.checkToFrom_split_eq box30498_11_gram129_run box30498_11_gram129_left_eq box30498_11_gram129_right_eq box30498_11_gram130_checked box30498_11_gram131_checked

private def box30498_11_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram128_right.bind (run row30498Orientation.signs 22 0xa24042a640a642a5647560a4a0825471405171b075ba64ba71ba54a740a682b5b8a565a2b0a270a250a2ba52))).map Grid.toRows)
private def box30498_11_gram132_run0 : Option (Grid 12) := box30498_11_gram132_run0Rows.map Grid.ofRows
private theorem box30498_11_gram132_run0_eq : (box30498_11_gram128_right.bind (run row30498Orientation.signs 22 0xa24042a640a642a5647560a4a0825471405171b075ba64ba71ba54a740a682b5b8a565a2b0a270a250a2ba52)) = box30498_11_gram132_run0 := by decide +kernel

private theorem box30498_11_gram132_run : box30498_11_gram128_right.bind (run row30498Orientation.signs 22 0xa24042a640a642a5647560a4a0825471405171b075ba64ba71ba54a740a682b5b8a565a2b0a270a250a2ba52) = box30498_11_gram132_run0 :=
  box30498_11_gram132_run0_eq

def box30498_11_gram132 : Tree 12 := .close 22 0xa24042a640a642a5647560a4a0825471405171b075ba64ba71ba54a740a682b5b8a565a2b0a270a250a2ba52
private theorem box30498_11_gram132_checked : box30498_11_gram132.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram128_right = true :=
  Tree.checkToFrom_close_eq box30498_11_gram132_run (by decide +kernel)

def box30498_11_gram128 : Tree 12 := .split 15 0x82b54051b8a054a7807387a2a08275ba71ba82b5b8a5b8a250a2a072ba62 5 10 (121854595826295) box30498_11_gram129 box30498_11_gram132
private theorem box30498_11_gram128_checked : box30498_11_gram128.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram126_right = true :=
  Tree.checkToFrom_split_eq box30498_11_gram128_run box30498_11_gram128_left_eq box30498_11_gram128_right_eq box30498_11_gram129_checked box30498_11_gram132_checked

def box30498_11_gram126 : Tree 12 := .split 17 0x42a6608275ba64ba87b5ba75b860b762b05253a850a8b497b8a5b7a5b2a5a37550a2 2 10 (-81468816110441) box30498_11_gram127 box30498_11_gram128
theorem box30498_11_gram126_checked : box30498_11_gram126.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram90_right = true :=
  Tree.checkToFrom_split_eq box30498_11_gram126_run box30498_11_gram126_left_eq box30498_11_gram126_right_eq box30498_11_gram127_checked box30498_11_gram128_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
