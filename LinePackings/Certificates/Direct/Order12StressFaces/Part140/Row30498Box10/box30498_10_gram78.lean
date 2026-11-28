module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box10.Bounds

/-! # Gram checks for row 30498 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_10_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram77_left.bind (run row30498Orientation.signs 4 0x6072b2a576a2a072))).map Grid.toRows)
private def box30498_10_gram78_run0 : Option (Grid 12) := box30498_10_gram78_run0Rows.map Grid.ofRows
private theorem box30498_10_gram78_run0_eq : (box30498_10_gram77_left.bind (run row30498Orientation.signs 4 0x6072b2a576a2a072)) = box30498_10_gram78_run0 := by decide +kernel

private theorem box30498_10_gram78_run : box30498_10_gram77_left.bind (run row30498Orientation.signs 4 0x6072b2a576a2a072) = box30498_10_gram78_run0 :=
  box30498_10_gram78_run0_eq

private def box30498_10_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram78_run0 0 0 5 10 (106738410259416) false).map Grid.toRows)
private def box30498_10_gram78_left : Option (Grid 12) := box30498_10_gram78_leftRows.map Grid.ofRows
private theorem box30498_10_gram78_left_eq : splitChild? row30498Orientation.signs box30498_10_gram78_run0 0 0 5 10 (106738410259416) false = box30498_10_gram78_left := by decide +kernel

private def box30498_10_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram78_run0 0 0 5 10 (106738410259416) true).map Grid.toRows)
private def box30498_10_gram78_right : Option (Grid 12) := box30498_10_gram78_rightRows.map Grid.ofRows
private theorem box30498_10_gram78_right_eq : splitChild? row30498Orientation.signs box30498_10_gram78_run0 0 0 5 10 (106738410259416) true = box30498_10_gram78_right := by decide +kernel

private def box30498_10_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram78_left.bind (run row30498Orientation.signs 2 0x608282a5))).map Grid.toRows)
private def box30498_10_gram79_run0 : Option (Grid 12) := box30498_10_gram79_run0Rows.map Grid.ofRows
private theorem box30498_10_gram79_run0_eq : (box30498_10_gram78_left.bind (run row30498Orientation.signs 2 0x608282a5)) = box30498_10_gram79_run0 := by decide +kernel

private theorem box30498_10_gram79_run : box30498_10_gram78_left.bind (run row30498Orientation.signs 2 0x608282a5) = box30498_10_gram79_run0 :=
  box30498_10_gram79_run0_eq

private def box30498_10_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram79_run0 0 0 2 10 (-86665350417713) false).map Grid.toRows)
private def box30498_10_gram79_left : Option (Grid 12) := box30498_10_gram79_leftRows.map Grid.ofRows
private theorem box30498_10_gram79_left_eq : splitChild? row30498Orientation.signs box30498_10_gram79_run0 0 0 2 10 (-86665350417713) false = box30498_10_gram79_left := by decide +kernel

private def box30498_10_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram79_run0 0 0 2 10 (-86665350417713) true).map Grid.toRows)
private def box30498_10_gram79_right : Option (Grid 12) := box30498_10_gram79_rightRows.map Grid.ofRows
private theorem box30498_10_gram79_right_eq : splitChild? row30498Orientation.signs box30498_10_gram79_run0 0 0 2 10 (-86665350417713) true = box30498_10_gram79_right := by decide +kernel

private def box30498_10_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram79_left.bind (run row30498Orientation.signs 32 0x504140a654a26052a0424051504142a640a642a5647575a254a25471405171b0712075a842a6647587a2a08260826072b7622150541050a840a682a5647576a265a2b0a270a250a2a082a072ba62))).map Grid.toRows)
private def box30498_10_gram80_run0 : Option (Grid 12) := box30498_10_gram80_run0Rows.map Grid.ofRows
private theorem box30498_10_gram80_run0_eq : (box30498_10_gram79_left.bind (run row30498Orientation.signs 32 0x504140a654a26052a0424051504142a640a642a5647575a254a25471405171b0712075a842a6647587a2a08260826072b7622150541050a840a682a5647576a265a2b0a270a250a2a082a072ba62)) = box30498_10_gram80_run0 := by decide +kernel

private def box30498_10_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram80_run0.bind (run row30498Orientation.signs 7 0x504140a654a26052a04240515041))).map Grid.toRows)
private def box30498_10_gram80_run32 : Option (Grid 12) := box30498_10_gram80_run32Rows.map Grid.ofRows
private theorem box30498_10_gram80_run32_eq : (box30498_10_gram80_run0.bind (run row30498Orientation.signs 7 0x504140a654a26052a04240515041)) = box30498_10_gram80_run32 := by decide +kernel

private theorem box30498_10_gram80_run : box30498_10_gram79_left.bind (run row30498Orientation.signs 39 0x504140a654a26052a0424051504142a640a642a5647575a254a25471405171b0712075a842a6647587a2a08260826072b7622150541050a840a682a5647576a265a2b0a270a250a2a082a072ba62) = box30498_10_gram80_run32 :=
  run_from_eq row30498Orientation.signs 32 7 0x504140a654a26052a0424051504142a640a642a5647575a254a25471405171b0712075a842a6647587a2a08260826072b7622150541050a840a682a5647576a265a2b0a270a250a2a082a072ba62 box30498_10_gram80_run0_eq (box30498_10_gram80_run32_eq)

def box30498_10_gram80 : Tree 12 := .close 39 0x504140a654a26052a0424051504142a640a642a5647575a254a25471405171b0712075a842a6647587a2a08260826072b7622150541050a840a682a5647576a265a2b0a270a250a2a082a072ba62
private theorem box30498_10_gram80_checked : box30498_10_gram80.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram79_left = true :=
  Tree.checkToFrom_close_eq box30498_10_gram80_run (by decide +kernel)

private def box30498_10_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram79_right.bind (run row30498Orientation.signs 32 0x7194917571949175719491757194712042a0215042a591755471504171b0712040a6b05264a021504051504140a684a254a242a66475547171b071507120541095b792b640a670a2a08260826072b762b0524051215050a865a782a5a9759675647576a275a265a250a2a072))).map Grid.toRows)
private def box30498_10_gram81_run0 : Option (Grid 12) := box30498_10_gram81_run0Rows.map Grid.ofRows
private theorem box30498_10_gram81_run0_eq : (box30498_10_gram79_right.bind (run row30498Orientation.signs 32 0x7194917571949175719491757194712042a0215042a591755471504171b0712040a6b05264a021504051504140a684a254a242a66475547171b071507120541095b792b640a670a2a08260826072b762b0524051215050a865a782a5a9759675647576a275a265a250a2a072)) = box30498_10_gram81_run0 := by decide +kernel

private def box30498_10_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram81_run0.bind (run row30498Orientation.signs 22 0x7194917571949175719491757194712042a0215042a591755471504171b0712040a6b05264a0215040515041))).map Grid.toRows)
private def box30498_10_gram81_run32 : Option (Grid 12) := box30498_10_gram81_run32Rows.map Grid.ofRows
private theorem box30498_10_gram81_run32_eq : (box30498_10_gram81_run0.bind (run row30498Orientation.signs 22 0x7194917571949175719491757194712042a0215042a591755471504171b0712040a6b05264a0215040515041)) = box30498_10_gram81_run32 := by decide +kernel

private theorem box30498_10_gram81_run : box30498_10_gram79_right.bind (run row30498Orientation.signs 54 0x7194917571949175719491757194712042a0215042a591755471504171b0712040a6b05264a021504051504140a684a254a242a66475547171b071507120541095b792b640a670a2a08260826072b762b0524051215050a865a782a5a9759675647576a275a265a250a2a072) = box30498_10_gram81_run32 :=
  run_from_eq row30498Orientation.signs 32 22 0x7194917571949175719491757194712042a0215042a591755471504171b0712040a6b05264a021504051504140a684a254a242a66475547171b071507120541095b792b640a670a2a08260826072b762b0524051215050a865a782a5a9759675647576a275a265a250a2a072 box30498_10_gram81_run0_eq (box30498_10_gram81_run32_eq)

private def box30498_10_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram81_run32 0 0 5 10 (102686972028948) false).map Grid.toRows)
private def box30498_10_gram81_left : Option (Grid 12) := box30498_10_gram81_leftRows.map Grid.ofRows
private theorem box30498_10_gram81_left_eq : splitChild? row30498Orientation.signs box30498_10_gram81_run32 0 0 5 10 (102686972028948) false = box30498_10_gram81_left := by decide +kernel

private def box30498_10_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram81_run32 0 0 5 10 (102686972028948) true).map Grid.toRows)
private def box30498_10_gram81_right : Option (Grid 12) := box30498_10_gram81_rightRows.map Grid.ofRows
private theorem box30498_10_gram81_right_eq : splitChild? row30498Orientation.signs box30498_10_gram81_run32 0 0 5 10 (102686972028948) true = box30498_10_gram81_right := by decide +kernel

private def box30498_10_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram81_left.bind (run row30498Orientation.signs 32 0x10a5a085a1b450a4a15440515041b497549740a697838073a0826082984292ba95b7b7a587a584a582a542a5ba75b475b175b765b2659274a95475a265a25471))).map Grid.toRows)
private def box30498_10_gram82_run0 : Option (Grid 12) := box30498_10_gram82_run0Rows.map Grid.ofRows
private theorem box30498_10_gram82_run0_eq : (box30498_10_gram81_left.bind (run row30498Orientation.signs 32 0x10a5a085a1b450a4a15440515041b497549740a697838073a0826082984292ba95b7b7a587a584a582a542a5ba75b475b175b765b2659274a95475a265a25471)) = box30498_10_gram82_run0 := by decide +kernel

private theorem box30498_10_gram82_run : box30498_10_gram81_left.bind (run row30498Orientation.signs 32 0x10a5a085a1b450a4a15440515041b497549740a697838073a0826082984292ba95b7b7a587a584a582a542a5ba75b475b175b765b2659274a95475a265a25471) = box30498_10_gram82_run0 :=
  box30498_10_gram82_run0_eq

def box30498_10_gram82 : Tree 12 := .close 32 0x10a5a085a1b450a4a15440515041b497549740a697838073a0826082984292ba95b7b7a587a584a582a542a5ba75b475b175b765b2659274a95475a265a25471
private theorem box30498_10_gram82_checked : box30498_10_gram82.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram81_left = true :=
  Tree.checkToFrom_close_eq box30498_10_gram82_run (by decide +kernel)

private def box30498_10_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram81_right.bind (run row30498Orientation.signs 14 0x5041542050a840a680736052a0424051504187a542a554a250a25471))).map Grid.toRows)
private def box30498_10_gram83_run0 : Option (Grid 12) := box30498_10_gram83_run0Rows.map Grid.ofRows
private theorem box30498_10_gram83_run0_eq : (box30498_10_gram81_right.bind (run row30498Orientation.signs 14 0x5041542050a840a680736052a0424051504187a542a554a250a25471)) = box30498_10_gram83_run0 := by decide +kernel

private theorem box30498_10_gram83_run : box30498_10_gram81_right.bind (run row30498Orientation.signs 14 0x5041542050a840a680736052a0424051504187a542a554a250a25471) = box30498_10_gram83_run0 :=
  box30498_10_gram83_run0_eq

def box30498_10_gram83 : Tree 12 := .close 14 0x5041542050a840a680736052a0424051504187a542a554a250a25471
private theorem box30498_10_gram83_checked : box30498_10_gram83.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram81_right = true :=
  Tree.checkToFrom_close_eq box30498_10_gram83_run (by decide +kernel)

def box30498_10_gram81 : Tree 12 := .split 54 0x7194917571949175719491757194712042a0215042a591755471504171b0712040a6b05264a021504051504140a684a254a242a66475547171b071507120541095b792b640a670a2a08260826072b762b0524051215050a865a782a5a9759675647576a275a265a250a2a072 5 10 (102686972028948) box30498_10_gram82 box30498_10_gram83
private theorem box30498_10_gram81_checked : box30498_10_gram81.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram79_right = true :=
  Tree.checkToFrom_split_eq box30498_10_gram81_run box30498_10_gram81_left_eq box30498_10_gram81_right_eq box30498_10_gram82_checked box30498_10_gram83_checked

def box30498_10_gram79 : Tree 12 := .split 2 0x608282a5 2 10 (-86665350417713) box30498_10_gram80 box30498_10_gram81
private theorem box30498_10_gram79_checked : box30498_10_gram79.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram78_left = true :=
  Tree.checkToFrom_split_eq box30498_10_gram79_run box30498_10_gram79_left_eq box30498_10_gram79_right_eq box30498_10_gram80_checked box30498_10_gram81_checked

private def box30498_10_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram78_right.bind (run row30498Orientation.signs 25 0x60a4a042405154a242a640a642a56475547171b0541040a66082405154a270a2a082b762b05250a842a6b2a5647565a250a2))).map Grid.toRows)
private def box30498_10_gram84_run0 : Option (Grid 12) := box30498_10_gram84_run0Rows.map Grid.ofRows
private theorem box30498_10_gram84_run0_eq : (box30498_10_gram78_right.bind (run row30498Orientation.signs 25 0x60a4a042405154a242a640a642a56475547171b0541040a66082405154a270a2a082b762b05250a842a6b2a5647565a250a2)) = box30498_10_gram84_run0 := by decide +kernel

private theorem box30498_10_gram84_run : box30498_10_gram78_right.bind (run row30498Orientation.signs 25 0x60a4a042405154a242a640a642a56475547171b0541040a66082405154a270a2a082b762b05250a842a6b2a5647565a250a2) = box30498_10_gram84_run0 :=
  box30498_10_gram84_run0_eq

def box30498_10_gram84 : Tree 12 := .close 25 0x60a4a042405154a242a640a642a56475547171b0541040a66082405154a270a2a082b762b05250a842a6b2a5647565a250a2
private theorem box30498_10_gram84_checked : box30498_10_gram84.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram78_right = true :=
  Tree.checkToFrom_close_eq box30498_10_gram84_run (by decide +kernel)

def box30498_10_gram78 : Tree 12 := .split 4 0x6072b2a576a2a072 5 10 (106738410259416) box30498_10_gram79 box30498_10_gram84
theorem box30498_10_gram78_checked : box30498_10_gram78.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram77_left = true :=
  Tree.checkToFrom_split_eq box30498_10_gram78_run box30498_10_gram78_left_eq box30498_10_gram78_right_eq box30498_10_gram79_checked box30498_10_gram84_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
