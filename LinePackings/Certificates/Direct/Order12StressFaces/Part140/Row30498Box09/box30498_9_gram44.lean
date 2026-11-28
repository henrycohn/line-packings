module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box09.Bounds

/-! # Gram checks for row 30498 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30498_9_gram44_run : box30498_9_gram34_right.bind (run row30498Orientation.signs 0 0x0) = box30498_9_gram34_right :=
  run_from_zero row30498Orientation.signs 0 box30498_9_gram34_right

private def box30498_9_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram34_right 0 0 2 10 (-80539250930689) false).map Grid.toRows)
private def box30498_9_gram44_left : Option (Grid 12) := box30498_9_gram44_leftRows.map Grid.ofRows
private theorem box30498_9_gram44_left_eq : splitChild? row30498Orientation.signs box30498_9_gram34_right 0 0 2 10 (-80539250930689) false = box30498_9_gram44_left := by decide +kernel

private def box30498_9_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram34_right 0 0 2 10 (-80539250930689) true).map Grid.toRows)
private def box30498_9_gram44_right : Option (Grid 12) := box30498_9_gram44_rightRows.map Grid.ofRows
private theorem box30498_9_gram44_right_eq : splitChild? row30498Orientation.signs box30498_9_gram34_right 0 0 2 10 (-80539250930689) true = box30498_9_gram44_right := by decide +kernel

private def box30498_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram44_left.bind (run row30498Orientation.signs 4 0x65a776a275a2a072))).map Grid.toRows)
private def box30498_9_gram45_run0 : Option (Grid 12) := box30498_9_gram45_run0Rows.map Grid.ofRows
private theorem box30498_9_gram45_run0_eq : (box30498_9_gram44_left.bind (run row30498Orientation.signs 4 0x65a776a275a2a072)) = box30498_9_gram45_run0 := by decide +kernel

private theorem box30498_9_gram45_run : box30498_9_gram44_left.bind (run row30498Orientation.signs 4 0x65a776a275a2a072) = box30498_9_gram45_run0 :=
  box30498_9_gram45_run0_eq

private def box30498_9_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram45_run0 0 0 5 10 (89631642698217) false).map Grid.toRows)
private def box30498_9_gram45_left : Option (Grid 12) := box30498_9_gram45_leftRows.map Grid.ofRows
private theorem box30498_9_gram45_left_eq : splitChild? row30498Orientation.signs box30498_9_gram45_run0 0 0 5 10 (89631642698217) false = box30498_9_gram45_left := by decide +kernel

private def box30498_9_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram45_run0 0 0 5 10 (89631642698217) true).map Grid.toRows)
private def box30498_9_gram45_right : Option (Grid 12) := box30498_9_gram45_rightRows.map Grid.ofRows
private theorem box30498_9_gram45_right_eq : splitChild? row30498Orientation.signs box30498_9_gram45_run0 0 0 5 10 (89631642698217) true = box30498_9_gram45_right := by decide +kernel

private def box30498_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram45_left.bind (run row30498Orientation.signs 7 0x215050a2a082b762b7a5b2a582a5))).map Grid.toRows)
private def box30498_9_gram46_run0 : Option (Grid 12) := box30498_9_gram46_run0Rows.map Grid.ofRows
private theorem box30498_9_gram46_run0_eq : (box30498_9_gram45_left.bind (run row30498Orientation.signs 7 0x215050a2a082b762b7a5b2a582a5)) = box30498_9_gram46_run0 := by decide +kernel

private theorem box30498_9_gram46_run : box30498_9_gram45_left.bind (run row30498Orientation.signs 7 0x215050a2a082b762b7a5b2a582a5) = box30498_9_gram46_run0 :=
  box30498_9_gram46_run0_eq

private def box30498_9_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram46_run0 0 0 2 10 (-86261435337567) false).map Grid.toRows)
private def box30498_9_gram46_left : Option (Grid 12) := box30498_9_gram46_leftRows.map Grid.ofRows
private theorem box30498_9_gram46_left_eq : splitChild? row30498Orientation.signs box30498_9_gram46_run0 0 0 2 10 (-86261435337567) false = box30498_9_gram46_left := by decide +kernel

private def box30498_9_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram46_run0 0 0 2 10 (-86261435337567) true).map Grid.toRows)
private def box30498_9_gram46_right : Option (Grid 12) := box30498_9_gram46_rightRows.map Grid.ofRows
private theorem box30498_9_gram46_right_eq : splitChild? row30498Orientation.signs box30498_9_gram46_run0 0 0 2 10 (-86261435337567) true = box30498_9_gram46_right := by decide +kernel

private def box30498_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram46_left.bind (run row30498Orientation.signs 26 0xa042405142a04280549742a684a574a540a56475807387a254714051712095b754b7b497b76576a275a265a270a250a2a082a072))).map Grid.toRows)
private def box30498_9_gram47_run0 : Option (Grid 12) := box30498_9_gram47_run0Rows.map Grid.ofRows
private theorem box30498_9_gram47_run0_eq : (box30498_9_gram46_left.bind (run row30498Orientation.signs 26 0xa042405142a04280549742a684a574a540a56475807387a254714051712095b754b7b497b76576a275a265a270a250a2a082a072)) = box30498_9_gram47_run0 := by decide +kernel

private theorem box30498_9_gram47_run : box30498_9_gram46_left.bind (run row30498Orientation.signs 26 0xa042405142a04280549742a684a574a540a56475807387a254714051712095b754b7b497b76576a275a265a270a250a2a082a072) = box30498_9_gram47_run0 :=
  box30498_9_gram47_run0_eq

def box30498_9_gram47 : Tree 12 := .close 26 0xa042405142a04280549742a684a574a540a56475807387a254714051712095b754b7b497b76576a275a265a270a250a2a082a072
private theorem box30498_9_gram47_checked : box30498_9_gram47.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram46_left = true :=
  Tree.checkToFrom_close_eq box30498_9_gram47_run (by decide +kernel)

private def box30498_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram46_right.bind (run row30498Orientation.signs 28 0x50a45471405150417120549740a674a56475a082608260727562547140512150712095b754b7b49782a5b76576a275a265a270a250a2a072))).map Grid.toRows)
private def box30498_9_gram48_run0 : Option (Grid 12) := box30498_9_gram48_run0Rows.map Grid.ofRows
private theorem box30498_9_gram48_run0_eq : (box30498_9_gram46_right.bind (run row30498Orientation.signs 28 0x50a45471405150417120549740a674a56475a082608260727562547140512150712095b754b7b49782a5b76576a275a265a270a250a2a072)) = box30498_9_gram48_run0 := by decide +kernel

private theorem box30498_9_gram48_run : box30498_9_gram46_right.bind (run row30498Orientation.signs 28 0x50a45471405150417120549740a674a56475a082608260727562547140512150712095b754b7b49782a5b76576a275a265a270a250a2a072) = box30498_9_gram48_run0 :=
  box30498_9_gram48_run0_eq

def box30498_9_gram48 : Tree 12 := .close 28 0x50a45471405150417120549740a674a56475a082608260727562547140512150712095b754b7b49782a5b76576a275a265a270a250a2a072
private theorem box30498_9_gram48_checked : box30498_9_gram48.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram46_right = true :=
  Tree.checkToFrom_close_eq box30498_9_gram48_run (by decide +kernel)

def box30498_9_gram46 : Tree 12 := .split 7 0x215050a2a082b762b7a5b2a582a5 2 10 (-86261435337567) box30498_9_gram47 box30498_9_gram48
private theorem box30498_9_gram46_checked : box30498_9_gram46.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram45_left = true :=
  Tree.checkToFrom_split_eq box30498_9_gram46_run box30498_9_gram46_left_eq box30498_9_gram46_right_eq box30498_9_gram47_checked box30498_9_gram48_checked

private def box30498_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram45_right.bind (run row30498Orientation.signs 9 0xa082b762b052215050a8b7a5b2a582a550a2))).map Grid.toRows)
private def box30498_9_gram49_run0 : Option (Grid 12) := box30498_9_gram49_run0Rows.map Grid.ofRows
private theorem box30498_9_gram49_run0_eq : (box30498_9_gram45_right.bind (run row30498Orientation.signs 9 0xa082b762b052215050a8b7a5b2a582a550a2)) = box30498_9_gram49_run0 := by decide +kernel

private theorem box30498_9_gram49_run : box30498_9_gram45_right.bind (run row30498Orientation.signs 9 0xa082b762b052215050a8b7a5b2a582a550a2) = box30498_9_gram49_run0 :=
  box30498_9_gram49_run0_eq

private def box30498_9_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram49_run0 0 0 2 10 (-86261435337567) false).map Grid.toRows)
private def box30498_9_gram49_left : Option (Grid 12) := box30498_9_gram49_leftRows.map Grid.ofRows
private theorem box30498_9_gram49_left_eq : splitChild? row30498Orientation.signs box30498_9_gram49_run0 0 0 2 10 (-86261435337567) false = box30498_9_gram49_left := by decide +kernel

private def box30498_9_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram49_run0 0 0 2 10 (-86261435337567) true).map Grid.toRows)
private def box30498_9_gram49_right : Option (Grid 12) := box30498_9_gram49_rightRows.map Grid.ofRows
private theorem box30498_9_gram49_right_eq : splitChild? row30498Orientation.signs box30498_9_gram49_run0 0 0 2 10 (-86261435337567) true = box30498_9_gram49_right := by decide +kernel

private def box30498_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram49_left.bind (run row30498Orientation.signs 32 0xb17661b5b795b175b1a461a49574a1547154978374a298425471a1b071b084a042a04280ba6092b642a640a698a584a596756475b17571b4b0a47194b052b4715471405150417120541040ba95b7b4975497b1759175807387a2a0826072ba62b762b05271b071502150712050a895b7b2a582a5b0a5b765b26576a275a265a2b0a270a250a2a082a072ba62))).map Grid.toRows)
private def box30498_9_gram50_run0 : Option (Grid 12) := box30498_9_gram50_run0Rows.map Grid.ofRows
private theorem box30498_9_gram50_run0_eq : (box30498_9_gram49_left.bind (run row30498Orientation.signs 32 0xb17661b5b795b175b1a461a49574a1547154978374a298425471a1b071b084a042a04280ba6092b642a640a698a584a596756475b17571b4b0a47194b052b4715471405150417120541040ba95b7b4975497b1759175807387a2a0826072ba62b762b05271b071502150712050a895b7b2a582a5b0a5b765b26576a275a265a2b0a270a250a2a082a072ba62)) = box30498_9_gram50_run0 := by decide +kernel

private def box30498_9_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram50_run0.bind (run row30498Orientation.signs 32 0xb17661b5b795b175b1a461a49574a1547154978374a298425471a1b071b084a042a04280ba6092b642a640a698a584a596756475b17571b4b0a47194b052b4715471405150417120541040ba))).map Grid.toRows)
private def box30498_9_gram50_run32 : Option (Grid 12) := box30498_9_gram50_run32Rows.map Grid.ofRows
private theorem box30498_9_gram50_run32_eq : (box30498_9_gram50_run0.bind (run row30498Orientation.signs 32 0xb17661b5b795b175b1a461a49574a1547154978374a298425471a1b071b084a042a04280ba6092b642a640a698a584a596756475b17571b4b0a47194b052b4715471405150417120541040ba)) = box30498_9_gram50_run32 := by decide +kernel

private def box30498_9_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram50_run32.bind (run row30498Orientation.signs 6 0xb17661b5b795b175b1a461a4))).map Grid.toRows)
private def box30498_9_gram50_run64 : Option (Grid 12) := box30498_9_gram50_run64Rows.map Grid.ofRows
private theorem box30498_9_gram50_run64_eq : (box30498_9_gram50_run32.bind (run row30498Orientation.signs 6 0xb17661b5b795b175b1a461a4)) = box30498_9_gram50_run64 := by decide +kernel

private theorem box30498_9_gram50_run : box30498_9_gram49_left.bind (run row30498Orientation.signs 70 0xb17661b5b795b175b1a461a49574a1547154978374a298425471a1b071b084a042a04280ba6092b642a640a698a584a596756475b17571b4b0a47194b052b4715471405150417120541040ba95b7b4975497b1759175807387a2a0826072ba62b762b05271b071502150712050a895b7b2a582a5b0a5b765b26576a275a265a2b0a270a250a2a082a072ba62) = box30498_9_gram50_run64 :=
  run_from_eq row30498Orientation.signs 32 38 0xb17661b5b795b175b1a461a49574a1547154978374a298425471a1b071b084a042a04280ba6092b642a640a698a584a596756475b17571b4b0a47194b052b4715471405150417120541040ba95b7b4975497b1759175807387a2a0826072ba62b762b05271b071502150712050a895b7b2a582a5b0a5b765b26576a275a265a2b0a270a250a2a082a072ba62 box30498_9_gram50_run0_eq (run_from_eq row30498Orientation.signs 32 6 0xb17661b5b795b175b1a461a49574a1547154978374a298425471a1b071b084a042a04280ba6092b642a640a698a584a596756475b17571b4b0a47194b052b4715471405150417120541040ba box30498_9_gram50_run32_eq (box30498_9_gram50_run64_eq))

def box30498_9_gram50 : Tree 12 := .close 70 0xb17661b5b795b175b1a461a49574a1547154978374a298425471a1b071b084a042a04280ba6092b642a640a698a584a596756475b17571b4b0a47194b052b4715471405150417120541040ba95b7b4975497b1759175807387a2a0826072ba62b762b05271b071502150712050a895b7b2a582a5b0a5b765b26576a275a265a2b0a270a250a2a082a072ba62
private theorem box30498_9_gram50_checked : box30498_9_gram50.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram49_left = true :=
  Tree.checkToFrom_close_eq box30498_9_gram50_run (by decide +kernel)

private def box30498_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram49_right.bind (run row30498Orientation.signs 32 0x96b5967595749783984254a042a092ba9274a95484a254a2a942a0424051504142a04280549792b642a640a684a59675647554714051712095b75497807387a270a2a08260826072ba62b762215095b782a5b765b26576a275a265a250a2a072))).map Grid.toRows)
private def box30498_9_gram51_run0 : Option (Grid 12) := box30498_9_gram51_run0Rows.map Grid.ofRows
private theorem box30498_9_gram51_run0_eq : (box30498_9_gram49_right.bind (run row30498Orientation.signs 32 0x96b5967595749783984254a042a092ba9274a95484a254a2a942a0424051504142a04280549792b642a640a684a59675647554714051712095b75497807387a270a2a08260826072ba62b762215095b782a5b765b26576a275a265a250a2a072)) = box30498_9_gram51_run0 := by decide +kernel

private def box30498_9_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram51_run0.bind (run row30498Orientation.signs 16 0x96b5967595749783984254a042a092ba9274a95484a254a2a942a04240515041))).map Grid.toRows)
private def box30498_9_gram51_run32 : Option (Grid 12) := box30498_9_gram51_run32Rows.map Grid.ofRows
private theorem box30498_9_gram51_run32_eq : (box30498_9_gram51_run0.bind (run row30498Orientation.signs 16 0x96b5967595749783984254a042a092ba9274a95484a254a2a942a04240515041)) = box30498_9_gram51_run32 := by decide +kernel

private theorem box30498_9_gram51_run : box30498_9_gram49_right.bind (run row30498Orientation.signs 48 0x96b5967595749783984254a042a092ba9274a95484a254a2a942a0424051504142a04280549792b642a640a684a59675647554714051712095b75497807387a270a2a08260826072ba62b762215095b782a5b765b26576a275a265a250a2a072) = box30498_9_gram51_run32 :=
  run_from_eq row30498Orientation.signs 32 16 0x96b5967595749783984254a042a092ba9274a95484a254a2a942a0424051504142a04280549792b642a640a684a59675647554714051712095b75497807387a270a2a08260826072ba62b762215095b782a5b765b26576a275a265a250a2a072 box30498_9_gram51_run0_eq (box30498_9_gram51_run32_eq)

def box30498_9_gram51 : Tree 12 := .close 48 0x96b5967595749783984254a042a092ba9274a95484a254a2a942a0424051504142a04280549792b642a640a684a59675647554714051712095b75497807387a270a2a08260826072ba62b762215095b782a5b765b26576a275a265a250a2a072
private theorem box30498_9_gram51_checked : box30498_9_gram51.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram49_right = true :=
  Tree.checkToFrom_close_eq box30498_9_gram51_run (by decide +kernel)

def box30498_9_gram49 : Tree 12 := .split 9 0xa082b762b052215050a8b7a5b2a582a550a2 2 10 (-86261435337567) box30498_9_gram50 box30498_9_gram51
private theorem box30498_9_gram49_checked : box30498_9_gram49.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram45_right = true :=
  Tree.checkToFrom_split_eq box30498_9_gram49_run box30498_9_gram49_left_eq box30498_9_gram49_right_eq box30498_9_gram50_checked box30498_9_gram51_checked

def box30498_9_gram45 : Tree 12 := .split 4 0x65a776a275a2a072 5 10 (89631642698217) box30498_9_gram46 box30498_9_gram49
private theorem box30498_9_gram45_checked : box30498_9_gram45.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram44_left = true :=
  Tree.checkToFrom_split_eq box30498_9_gram45_run box30498_9_gram45_left_eq box30498_9_gram45_right_eq box30498_9_gram46_checked box30498_9_gram49_checked

private def box30498_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram44_right.bind (run row30498Orientation.signs 6 0xb762b265807387a265a775a2))).map Grid.toRows)
private def box30498_9_gram52_run0 : Option (Grid 12) := box30498_9_gram52_run0Rows.map Grid.ofRows
private theorem box30498_9_gram52_run0_eq : (box30498_9_gram44_right.bind (run row30498Orientation.signs 6 0xb762b265807387a265a775a2)) = box30498_9_gram52_run0 := by decide +kernel

private theorem box30498_9_gram52_run : box30498_9_gram44_right.bind (run row30498Orientation.signs 6 0xb762b265807387a265a775a2) = box30498_9_gram52_run0 :=
  box30498_9_gram52_run0_eq

private def box30498_9_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram52_run0 0 0 5 10 (89631642698217) false).map Grid.toRows)
private def box30498_9_gram52_left : Option (Grid 12) := box30498_9_gram52_leftRows.map Grid.ofRows
private theorem box30498_9_gram52_left_eq : splitChild? row30498Orientation.signs box30498_9_gram52_run0 0 0 5 10 (89631642698217) false = box30498_9_gram52_left := by decide +kernel

private def box30498_9_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram52_run0 0 0 5 10 (89631642698217) true).map Grid.toRows)
private def box30498_9_gram52_right : Option (Grid 12) := box30498_9_gram52_rightRows.map Grid.ofRows
private theorem box30498_9_gram52_right_eq : splitChild? row30498Orientation.signs box30498_9_gram52_run0 0 0 5 10 (89631642698217) true = box30498_9_gram52_right := by decide +kernel

private def box30498_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram52_left.bind (run row30498Orientation.signs 4 0x215050a2a08282a5))).map Grid.toRows)
private def box30498_9_gram53_run0 : Option (Grid 12) := box30498_9_gram53_run0Rows.map Grid.ofRows
private theorem box30498_9_gram53_run0_eq : (box30498_9_gram52_left.bind (run row30498Orientation.signs 4 0x215050a2a08282a5)) = box30498_9_gram53_run0 := by decide +kernel

private theorem box30498_9_gram53_run : box30498_9_gram52_left.bind (run row30498Orientation.signs 4 0x215050a2a08282a5) = box30498_9_gram53_run0 :=
  box30498_9_gram53_run0_eq

private def box30498_9_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram53_run0 0 0 2 10 (-74817066523812) false).map Grid.toRows)
private def box30498_9_gram53_left : Option (Grid 12) := box30498_9_gram53_leftRows.map Grid.ofRows
private theorem box30498_9_gram53_left_eq : splitChild? row30498Orientation.signs box30498_9_gram53_run0 0 0 2 10 (-74817066523812) false = box30498_9_gram53_left := by decide +kernel

private def box30498_9_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram53_run0 0 0 2 10 (-74817066523812) true).map Grid.toRows)
private def box30498_9_gram53_right : Option (Grid 12) := box30498_9_gram53_rightRows.map Grid.ofRows
private theorem box30498_9_gram53_right_eq : splitChild? row30498Orientation.signs box30498_9_gram53_run0 0 0 2 10 (-74817066523812) true = box30498_9_gram53_right := by decide +kernel

private def box30498_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram53_left.bind (run row30498Orientation.signs 29 0x21808120821081a521a5a175a1b4a154b497549774a5b475b1758073ba62b7625471712095b754b7b49782a5b765b26587a276a275a265a270a2))).map Grid.toRows)
private def box30498_9_gram54_run0 : Option (Grid 12) := box30498_9_gram54_run0Rows.map Grid.ofRows
private theorem box30498_9_gram54_run0_eq : (box30498_9_gram53_left.bind (run row30498Orientation.signs 29 0x21808120821081a521a5a175a1b4a154b497549774a5b475b1758073ba62b7625471712095b754b7b49782a5b765b26587a276a275a265a270a2)) = box30498_9_gram54_run0 := by decide +kernel

private theorem box30498_9_gram54_run : box30498_9_gram53_left.bind (run row30498Orientation.signs 29 0x21808120821081a521a5a175a1b4a154b497549774a5b475b1758073ba62b7625471712095b754b7b49782a5b765b26587a276a275a265a270a2) = box30498_9_gram54_run0 :=
  box30498_9_gram54_run0_eq

def box30498_9_gram54 : Tree 12 := .close 29 0x21808120821081a521a5a175a1b4a154b497549774a5b475b1758073ba62b7625471712095b754b7b49782a5b765b26587a276a275a265a270a2
private theorem box30498_9_gram54_checked : box30498_9_gram54.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram53_left = true :=
  Tree.checkToFrom_close_eq box30498_9_gram54_run (by decide +kernel)

private def box30498_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram53_right.bind (run row30498Orientation.signs 32 0xa042405142a0421050a8549774a542a5a054547140515041712095b7549774a540a550a2a082b76254712150712095b754b7b49782a5b765b265807387a276a275a265a270a250a2))).map Grid.toRows)
private def box30498_9_gram55_run0 : Option (Grid 12) := box30498_9_gram55_run0Rows.map Grid.ofRows
private theorem box30498_9_gram55_run0_eq : (box30498_9_gram53_right.bind (run row30498Orientation.signs 32 0xa042405142a0421050a8549774a542a5a054547140515041712095b7549774a540a550a2a082b76254712150712095b754b7b49782a5b765b265807387a276a275a265a270a250a2)) = box30498_9_gram55_run0 := by decide +kernel

private def box30498_9_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram55_run0.bind (run row30498Orientation.signs 4 0xa042405142a04210))).map Grid.toRows)
private def box30498_9_gram55_run32 : Option (Grid 12) := box30498_9_gram55_run32Rows.map Grid.ofRows
private theorem box30498_9_gram55_run32_eq : (box30498_9_gram55_run0.bind (run row30498Orientation.signs 4 0xa042405142a04210)) = box30498_9_gram55_run32 := by decide +kernel

private theorem box30498_9_gram55_run : box30498_9_gram53_right.bind (run row30498Orientation.signs 36 0xa042405142a0421050a8549774a542a5a054547140515041712095b7549774a540a550a2a082b76254712150712095b754b7b49782a5b765b265807387a276a275a265a270a250a2) = box30498_9_gram55_run32 :=
  run_from_eq row30498Orientation.signs 32 4 0xa042405142a0421050a8549774a542a5a054547140515041712095b7549774a540a550a2a082b76254712150712095b754b7b49782a5b765b265807387a276a275a265a270a250a2 box30498_9_gram55_run0_eq (box30498_9_gram55_run32_eq)

def box30498_9_gram55 : Tree 12 := .close 36 0xa042405142a0421050a8549774a542a5a054547140515041712095b7549774a540a550a2a082b76254712150712095b754b7b49782a5b765b265807387a276a275a265a270a250a2
private theorem box30498_9_gram55_checked : box30498_9_gram55.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram53_right = true :=
  Tree.checkToFrom_close_eq box30498_9_gram55_run (by decide +kernel)

def box30498_9_gram53 : Tree 12 := .split 4 0x215050a2a08282a5 2 10 (-74817066523812) box30498_9_gram54 box30498_9_gram55
private theorem box30498_9_gram53_checked : box30498_9_gram53.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram52_left = true :=
  Tree.checkToFrom_split_eq box30498_9_gram53_run box30498_9_gram53_left_eq box30498_9_gram53_right_eq box30498_9_gram54_checked box30498_9_gram55_checked

private def box30498_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram52_right.bind (run row30498Orientation.signs 4 0x215050a2a08282a5))).map Grid.toRows)
private def box30498_9_gram56_run0 : Option (Grid 12) := box30498_9_gram56_run0Rows.map Grid.ofRows
private theorem box30498_9_gram56_run0_eq : (box30498_9_gram52_right.bind (run row30498Orientation.signs 4 0x215050a2a08282a5)) = box30498_9_gram56_run0 := by decide +kernel

private theorem box30498_9_gram56_run : box30498_9_gram52_right.bind (run row30498Orientation.signs 4 0x215050a2a08282a5) = box30498_9_gram56_run0 :=
  box30498_9_gram56_run0_eq

private def box30498_9_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram56_run0 0 0 2 10 (-74817066523812) false).map Grid.toRows)
private def box30498_9_gram56_left : Option (Grid 12) := box30498_9_gram56_leftRows.map Grid.ofRows
private theorem box30498_9_gram56_left_eq : splitChild? row30498Orientation.signs box30498_9_gram56_run0 0 0 2 10 (-74817066523812) false = box30498_9_gram56_left := by decide +kernel

private def box30498_9_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram56_run0 0 0 2 10 (-74817066523812) true).map Grid.toRows)
private def box30498_9_gram56_right : Option (Grid 12) := box30498_9_gram56_rightRows.map Grid.ofRows
private theorem box30498_9_gram56_right_eq : splitChild? row30498Orientation.signs box30498_9_gram56_run0 0 0 2 10 (-74817066523812) true = box30498_9_gram56_right := by decide +kernel

private def box30498_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram56_left.bind (run row30498Orientation.signs 32 0x908398a290a280a2a942a042425140512180812050a892a7549774a592a542a581a521a5a975a194a954978398a298425471a0414280712092ba95b792a75497a185a9759175a19471949574a954978398a284a270a2408298425471a05142808120712092ba42a521a59175a194719421849274a95484a2547142807120218681a5917561a4a194719484a264a24280816042a5a1759175617561a4a194719484a24051648042807120549792b640a684a5a97596756475a1759175719450a2a082547140512150a120712095b754979175807387a286a270a250a2a08260826072ba62b7622150712095b782a542a5b765b265807387a276a275a265a270a250a2a082a072))).map Grid.toRows)
private def box30498_9_gram57_run0 : Option (Grid 12) := box30498_9_gram57_run0Rows.map Grid.ofRows
private theorem box30498_9_gram57_run0_eq : (box30498_9_gram56_left.bind (run row30498Orientation.signs 32 0x908398a290a280a2a942a042425140512180812050a892a7549774a592a542a581a521a5a975a194a954978398a298425471a0414280712092ba95b792a75497a185a9759175a19471949574a954978398a284a270a2408298425471a05142808120712092ba42a521a59175a194719421849274a95484a2547142807120218681a5917561a4a194719484a264a24280816042a5a1759175617561a4a194719484a24051648042807120549792b640a684a5a97596756475a1759175719450a2a082547140512150a120712095b754979175807387a286a270a250a2a08260826072ba62b7622150712095b782a542a5b765b265807387a276a275a265a270a250a2a082a072)) = box30498_9_gram57_run0 := by decide +kernel

private def box30498_9_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram57_run0.bind (run row30498Orientation.signs 32 0x908398a290a280a2a942a042425140512180812050a892a7549774a592a542a581a521a5a975a194a954978398a298425471a0414280712092ba95b792a75497a185a9759175a19471949574a954978398a284a270a2408298425471a05142808120712092ba42a521a59175a194719421849274a95484a2547142807120218681a5917561a4a194719484a264a24280816042a5a1759175617561a4a194719484a24051648042807120549792b640a684a5a97596756475a1759175719450a2a08254714051))).map Grid.toRows)
private def box30498_9_gram57_run32 : Option (Grid 12) := box30498_9_gram57_run32Rows.map Grid.ofRows
private theorem box30498_9_gram57_run32_eq : (box30498_9_gram57_run0.bind (run row30498Orientation.signs 32 0x908398a290a280a2a942a042425140512180812050a892a7549774a592a542a581a521a5a975a194a954978398a298425471a0414280712092ba95b792a75497a185a9759175a19471949574a954978398a284a270a2408298425471a05142808120712092ba42a521a59175a194719421849274a95484a2547142807120218681a5917561a4a194719484a264a24280816042a5a1759175617561a4a194719484a24051648042807120549792b640a684a5a97596756475a1759175719450a2a08254714051)) = box30498_9_gram57_run32 := by decide +kernel

private def box30498_9_gram57_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram57_run32.bind (run row30498Orientation.signs 32 0x908398a290a280a2a942a042425140512180812050a892a7549774a592a542a581a521a5a975a194a954978398a298425471a0414280712092ba95b792a75497a185a9759175a19471949574a954978398a284a270a2408298425471a05142808120712092ba42a521a59175a194719421849274a95484a2547142807120218681a5917561a4))).map Grid.toRows)
private def box30498_9_gram57_run64 : Option (Grid 12) := box30498_9_gram57_run64Rows.map Grid.ofRows
private theorem box30498_9_gram57_run64_eq : (box30498_9_gram57_run32.bind (run row30498Orientation.signs 32 0x908398a290a280a2a942a042425140512180812050a892a7549774a592a542a581a521a5a975a194a954978398a298425471a0414280712092ba95b792a75497a185a9759175a19471949574a954978398a284a270a2408298425471a05142808120712092ba42a521a59175a194719421849274a95484a2547142807120218681a5917561a4)) = box30498_9_gram57_run64 := by decide +kernel

private def box30498_9_gram57_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram57_run64.bind (run row30498Orientation.signs 32 0x908398a290a280a2a942a042425140512180812050a892a7549774a592a542a581a521a5a975a194a954978398a298425471a0414280712092ba95b792a75497a185a9759175))).map Grid.toRows)
private def box30498_9_gram57_run96 : Option (Grid 12) := box30498_9_gram57_run96Rows.map Grid.ofRows
private theorem box30498_9_gram57_run96_eq : (box30498_9_gram57_run64.bind (run row30498Orientation.signs 32 0x908398a290a280a2a942a042425140512180812050a892a7549774a592a542a581a521a5a975a194a954978398a298425471a0414280712092ba95b792a75497a185a9759175)) = box30498_9_gram57_run96 := by decide +kernel

private def box30498_9_gram57_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram57_run96.bind (run row30498Orientation.signs 3 0x908398a290a2))).map Grid.toRows)
private def box30498_9_gram57_run128 : Option (Grid 12) := box30498_9_gram57_run128Rows.map Grid.ofRows
private theorem box30498_9_gram57_run128_eq : (box30498_9_gram57_run96.bind (run row30498Orientation.signs 3 0x908398a290a2)) = box30498_9_gram57_run128 := by decide +kernel

private theorem box30498_9_gram57_run : box30498_9_gram56_left.bind (run row30498Orientation.signs 131 0x908398a290a280a2a942a042425140512180812050a892a7549774a592a542a581a521a5a975a194a954978398a298425471a0414280712092ba95b792a75497a185a9759175a19471949574a954978398a284a270a2408298425471a05142808120712092ba42a521a59175a194719421849274a95484a2547142807120218681a5917561a4a194719484a264a24280816042a5a1759175617561a4a194719484a24051648042807120549792b640a684a5a97596756475a1759175719450a2a082547140512150a120712095b754979175807387a286a270a250a2a08260826072ba62b7622150712095b782a542a5b765b265807387a276a275a265a270a250a2a082a072) = box30498_9_gram57_run128 :=
  run_from_eq row30498Orientation.signs 32 99 0x908398a290a280a2a942a042425140512180812050a892a7549774a592a542a581a521a5a975a194a954978398a298425471a0414280712092ba95b792a75497a185a9759175a19471949574a954978398a284a270a2408298425471a05142808120712092ba42a521a59175a194719421849274a95484a2547142807120218681a5917561a4a194719484a264a24280816042a5a1759175617561a4a194719484a24051648042807120549792b640a684a5a97596756475a1759175719450a2a082547140512150a120712095b754979175807387a286a270a250a2a08260826072ba62b7622150712095b782a542a5b765b265807387a276a275a265a270a250a2a082a072 box30498_9_gram57_run0_eq (run_from_eq row30498Orientation.signs 32 67 0x908398a290a280a2a942a042425140512180812050a892a7549774a592a542a581a521a5a975a194a954978398a298425471a0414280712092ba95b792a75497a185a9759175a19471949574a954978398a284a270a2408298425471a05142808120712092ba42a521a59175a194719421849274a95484a2547142807120218681a5917561a4a194719484a264a24280816042a5a1759175617561a4a194719484a24051648042807120549792b640a684a5a97596756475a1759175719450a2a08254714051 box30498_9_gram57_run32_eq (run_from_eq row30498Orientation.signs 32 35 0x908398a290a280a2a942a042425140512180812050a892a7549774a592a542a581a521a5a975a194a954978398a298425471a0414280712092ba95b792a75497a185a9759175a19471949574a954978398a284a270a2408298425471a05142808120712092ba42a521a59175a194719421849274a95484a2547142807120218681a5917561a4 box30498_9_gram57_run64_eq (run_from_eq row30498Orientation.signs 32 3 0x908398a290a280a2a942a042425140512180812050a892a7549774a592a542a581a521a5a975a194a954978398a298425471a0414280712092ba95b792a75497a185a9759175 box30498_9_gram57_run96_eq (box30498_9_gram57_run128_eq))))

def box30498_9_gram57 : Tree 12 := .close 131 0x908398a290a280a2a942a042425140512180812050a892a7549774a592a542a581a521a5a975a194a954978398a298425471a0414280712092ba95b792a75497a185a9759175a19471949574a954978398a284a270a2408298425471a05142808120712092ba42a521a59175a194719421849274a95484a2547142807120218681a5917561a4a194719484a264a24280816042a5a1759175617561a4a194719484a24051648042807120549792b640a684a5a97596756475a1759175719450a2a082547140512150a120712095b754979175807387a286a270a250a2a08260826072ba62b7622150712095b782a542a5b765b265807387a276a275a265a270a250a2a082a072
private theorem box30498_9_gram57_checked : box30498_9_gram57.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram56_left = true :=
  Tree.checkToFrom_close_eq box30498_9_gram57_run (by decide +kernel)

private def box30498_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram56_right.bind (run row30498Orientation.signs 32 0x504140bab0a954b7ba97b49774a5b795b4759574978398a254a2b052a94298425041428092a542a5927484a24082a942428092baa95484a25471405142809230712032a7549784a542a550a2a082547140512150712095b75497a387ba75a9759075807387a270a250a2a082b762215095b782a5b765b265807387a276a275a265a250a2))).map Grid.toRows)
private def box30498_9_gram58_run0 : Option (Grid 12) := box30498_9_gram58_run0Rows.map Grid.ofRows
private theorem box30498_9_gram58_run0_eq : (box30498_9_gram56_right.bind (run row30498Orientation.signs 32 0x504140bab0a954b7ba97b49774a5b795b4759574978398a254a2b052a94298425041428092a542a5927484a24082a942428092baa95484a25471405142809230712032a7549784a542a550a2a082547140512150712095b75497a387ba75a9759075807387a270a250a2a082b762215095b782a5b765b265807387a276a275a265a250a2)) = box30498_9_gram58_run0 := by decide +kernel

private def box30498_9_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram58_run0.bind (run row30498Orientation.signs 32 0x504140bab0a954b7ba97b49774a5b795b4759574978398a254a2b052a94298425041428092a542a5927484a24082a942428092baa95484a25471405142809230712032a7))).map Grid.toRows)
private def box30498_9_gram58_run32 : Option (Grid 12) := box30498_9_gram58_run32Rows.map Grid.ofRows
private theorem box30498_9_gram58_run32_eq : (box30498_9_gram58_run0.bind (run row30498Orientation.signs 32 0x504140bab0a954b7ba97b49774a5b795b4759574978398a254a2b052a94298425041428092a542a5927484a24082a942428092baa95484a25471405142809230712032a7)) = box30498_9_gram58_run32 := by decide +kernel

private def box30498_9_gram58_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram58_run32.bind (run row30498Orientation.signs 2 0x504140ba))).map Grid.toRows)
private def box30498_9_gram58_run64 : Option (Grid 12) := box30498_9_gram58_run64Rows.map Grid.ofRows
private theorem box30498_9_gram58_run64_eq : (box30498_9_gram58_run32.bind (run row30498Orientation.signs 2 0x504140ba)) = box30498_9_gram58_run64 := by decide +kernel

private theorem box30498_9_gram58_run : box30498_9_gram56_right.bind (run row30498Orientation.signs 66 0x504140bab0a954b7ba97b49774a5b795b4759574978398a254a2b052a94298425041428092a542a5927484a24082a942428092baa95484a25471405142809230712032a7549784a542a550a2a082547140512150712095b75497a387ba75a9759075807387a270a250a2a082b762215095b782a5b765b265807387a276a275a265a250a2) = box30498_9_gram58_run64 :=
  run_from_eq row30498Orientation.signs 32 34 0x504140bab0a954b7ba97b49774a5b795b4759574978398a254a2b052a94298425041428092a542a5927484a24082a942428092baa95484a25471405142809230712032a7549784a542a550a2a082547140512150712095b75497a387ba75a9759075807387a270a250a2a082b762215095b782a5b765b265807387a276a275a265a250a2 box30498_9_gram58_run0_eq (run_from_eq row30498Orientation.signs 32 2 0x504140bab0a954b7ba97b49774a5b795b4759574978398a254a2b052a94298425041428092a542a5927484a24082a942428092baa95484a25471405142809230712032a7 box30498_9_gram58_run32_eq (box30498_9_gram58_run64_eq))

def box30498_9_gram58 : Tree 12 := .close 66 0x504140bab0a954b7ba97b49774a5b795b4759574978398a254a2b052a94298425041428092a542a5927484a24082a942428092baa95484a25471405142809230712032a7549784a542a550a2a082547140512150712095b75497a387ba75a9759075807387a270a250a2a082b762215095b782a5b765b265807387a276a275a265a250a2
private theorem box30498_9_gram58_checked : box30498_9_gram58.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram56_right = true :=
  Tree.checkToFrom_close_eq box30498_9_gram58_run (by decide +kernel)

def box30498_9_gram56 : Tree 12 := .split 4 0x215050a2a08282a5 2 10 (-74817066523812) box30498_9_gram57 box30498_9_gram58
private theorem box30498_9_gram56_checked : box30498_9_gram56.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram52_right = true :=
  Tree.checkToFrom_split_eq box30498_9_gram56_run box30498_9_gram56_left_eq box30498_9_gram56_right_eq box30498_9_gram57_checked box30498_9_gram58_checked

def box30498_9_gram52 : Tree 12 := .split 6 0xb762b265807387a265a775a2 5 10 (89631642698217) box30498_9_gram53 box30498_9_gram56
private theorem box30498_9_gram52_checked : box30498_9_gram52.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram44_right = true :=
  Tree.checkToFrom_split_eq box30498_9_gram52_run box30498_9_gram52_left_eq box30498_9_gram52_right_eq box30498_9_gram53_checked box30498_9_gram56_checked

def box30498_9_gram44 : Tree 12 := .split 0 0x0 2 10 (-80539250930689) box30498_9_gram45 box30498_9_gram52
theorem box30498_9_gram44_checked : box30498_9_gram44.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram34_right = true :=
  Tree.checkToFrom_split_eq box30498_9_gram44_run box30498_9_gram44_left_eq box30498_9_gram44_right_eq box30498_9_gram45_checked box30498_9_gram52_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
