module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

/-! # Gram checks for row 17503 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_10_gram1267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1253_right.bind (run row17503Orientation.signs 2 0x91838431))).map Grid.toRows)
private def box17503_10_gram1267_run0 : Option (Grid 11) := box17503_10_gram1267_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1267_run0_eq : (box17503_10_gram1253_right.bind (run row17503Orientation.signs 2 0x91838431)) = box17503_10_gram1267_run0 := by decide +kernel

private theorem box17503_10_gram1267_run : box17503_10_gram1253_right.bind (run row17503Orientation.signs 2 0x91838431) = box17503_10_gram1267_run0 :=
  box17503_10_gram1267_run0_eq

private def box17503_10_gram1267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1267_run0 0 0 1 10 (111268983051703) false).map Grid.toRows)
private def box17503_10_gram1267_left : Option (Grid 11) := box17503_10_gram1267_leftRows.map Grid.ofRows
private theorem box17503_10_gram1267_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1267_run0 0 0 1 10 (111268983051703) false = box17503_10_gram1267_left := by decide +kernel

private def box17503_10_gram1267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1267_run0 0 0 1 10 (111268983051703) true).map Grid.toRows)
private def box17503_10_gram1267_right : Option (Grid 11) := box17503_10_gram1267_rightRows.map Grid.ofRows
private theorem box17503_10_gram1267_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1267_run0 0 0 1 10 (111268983051703) true = box17503_10_gram1267_right := by decide +kernel

private def box17503_10_gram1268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1267_left.bind (run row17503Orientation.signs 4 0x9183938191839381))).map Grid.toRows)
private def box17503_10_gram1268_run0 : Option (Grid 11) := box17503_10_gram1268_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1268_run0_eq : (box17503_10_gram1267_left.bind (run row17503Orientation.signs 4 0x9183938191839381)) = box17503_10_gram1268_run0 := by decide +kernel

private theorem box17503_10_gram1268_run : box17503_10_gram1267_left.bind (run row17503Orientation.signs 4 0x9183938191839381) = box17503_10_gram1268_run0 :=
  box17503_10_gram1268_run0_eq

private def box17503_10_gram1268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1268_run0 0 0 8 10 (-61167687849078) false).map Grid.toRows)
private def box17503_10_gram1268_left : Option (Grid 11) := box17503_10_gram1268_leftRows.map Grid.ofRows
private theorem box17503_10_gram1268_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1268_run0 0 0 8 10 (-61167687849078) false = box17503_10_gram1268_left := by decide +kernel

private def box17503_10_gram1268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1268_run0 0 0 8 10 (-61167687849078) true).map Grid.toRows)
private def box17503_10_gram1268_right : Option (Grid 11) := box17503_10_gram1268_rightRows.map Grid.ofRows
private theorem box17503_10_gram1268_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1268_run0 0 0 8 10 (-61167687849078) true = box17503_10_gram1268_right := by decide +kernel

private def box17503_10_gram1269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1268_left.bind (run row17503Orientation.signs 2 0xa083a381))).map Grid.toRows)
private def box17503_10_gram1269_run0 : Option (Grid 11) := box17503_10_gram1269_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1269_run0_eq : (box17503_10_gram1268_left.bind (run row17503Orientation.signs 2 0xa083a381)) = box17503_10_gram1269_run0 := by decide +kernel

private theorem box17503_10_gram1269_run : box17503_10_gram1268_left.bind (run row17503Orientation.signs 2 0xa083a381) = box17503_10_gram1269_run0 :=
  box17503_10_gram1269_run0_eq

private def box17503_10_gram1269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1269_run0 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram1269_left : Option (Grid 11) := box17503_10_gram1269_leftRows.map Grid.ofRows
private theorem box17503_10_gram1269_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1269_run0 0 0 1 8 (186794272551659) false = box17503_10_gram1269_left := by decide +kernel

private def box17503_10_gram1269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1269_run0 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram1269_right : Option (Grid 11) := box17503_10_gram1269_rightRows.map Grid.ofRows
private theorem box17503_10_gram1269_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1269_run0 0 0 1 8 (186794272551659) true = box17503_10_gram1269_right := by decide +kernel

private def box17503_10_gram1270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1269_left.bind (run row17503Orientation.signs 8 0x809490a2905292a140a1a041a94040989052a285928595439381a94182a021a0a2859183938182a0a28582a09084918354a1938143814081a251903153a851a850a8918484a1a3819381a0818031))).map Grid.toRows)
private def box17503_10_gram1270_run0 : Option (Grid 11) := box17503_10_gram1270_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1270_run0_eq : (box17503_10_gram1269_left.bind (run row17503Orientation.signs 8 0x809490a2905292a140a1a041a94040989052a285928595439381a94182a021a0a2859183938182a0a28582a09084918354a1938143814081a251903153a851a850a8918484a1a3819381a0818031)) = box17503_10_gram1270_run0 := by decide +kernel

private def box17503_10_gram1270_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1270_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a140a1a041a94040989052a285928595439381a94182a021a0a2859183938182a0a28582a09084918354a1938143814081a251903153a8))).map Grid.toRows)
private def box17503_10_gram1270_run8 : Option (Grid 11) := box17503_10_gram1270_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1270_run8_eq : (box17503_10_gram1270_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a140a1a041a94040989052a285928595439381a94182a021a0a2859183938182a0a28582a09084918354a1938143814081a251903153a8)) = box17503_10_gram1270_run8 := by decide +kernel

private def box17503_10_gram1270_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1270_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a140a1a041a94040989052a285928595439381a94182a021a0a2859183938182a0a28582a09084))).map Grid.toRows)
private def box17503_10_gram1270_run16 : Option (Grid 11) := box17503_10_gram1270_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1270_run16_eq : (box17503_10_gram1270_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a140a1a041a94040989052a285928595439381a94182a021a0a2859183938182a0a28582a09084)) = box17503_10_gram1270_run16 := by decide +kernel

private def box17503_10_gram1270_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1270_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a140a1a041a94040989052a285928595439381a94182a0))).map Grid.toRows)
private def box17503_10_gram1270_run24 : Option (Grid 11) := box17503_10_gram1270_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1270_run24_eq : (box17503_10_gram1270_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a140a1a041a94040989052a285928595439381a94182a0)) = box17503_10_gram1270_run24 := by decide +kernel

private def box17503_10_gram1270_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1270_run24.bind (run row17503Orientation.signs 7 0x809490a2905292a140a1a041a940))).map Grid.toRows)
private def box17503_10_gram1270_run32 : Option (Grid 11) := box17503_10_gram1270_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1270_run32_eq : (box17503_10_gram1270_run24.bind (run row17503Orientation.signs 7 0x809490a2905292a140a1a041a940)) = box17503_10_gram1270_run32 := by decide +kernel

private theorem box17503_10_gram1270_run : box17503_10_gram1269_left.bind (run row17503Orientation.signs 39 0x809490a2905292a140a1a041a94040989052a285928595439381a94182a021a0a2859183938182a0a28582a09084918354a1938143814081a251903153a851a850a8918484a1a3819381a0818031) = box17503_10_gram1270_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x809490a2905292a140a1a041a94040989052a285928595439381a94182a021a0a2859183938182a0a28582a09084918354a1938143814081a251903153a851a850a8918484a1a3819381a0818031 box17503_10_gram1270_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x809490a2905292a140a1a041a94040989052a285928595439381a94182a021a0a2859183938182a0a28582a09084918354a1938143814081a251903153a8 box17503_10_gram1270_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x809490a2905292a140a1a041a94040989052a285928595439381a94182a021a0a2859183938182a0a28582a09084 box17503_10_gram1270_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x809490a2905292a140a1a041a94040989052a285928595439381a94182a0 box17503_10_gram1270_run24_eq (box17503_10_gram1270_run32_eq))))

def box17503_10_gram1270 : Tree 11 := .close 39 0x809490a2905292a140a1a041a94040989052a285928595439381a94182a021a0a2859183938182a0a28582a09084918354a1938143814081a251903153a851a850a8918484a1a3819381a0818031
private theorem box17503_10_gram1270_checked : box17503_10_gram1270.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1269_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1270_run (by decide +kernel)

private def box17503_10_gram1271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1269_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a25121a075a193814381a251215091a851a850a890a4918484a140a1a0818031))).map Grid.toRows)
private def box17503_10_gram1271_run0 : Option (Grid 11) := box17503_10_gram1271_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1271_run0_eq : (box17503_10_gram1269_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a25121a075a193814381a251215091a851a850a890a4918484a140a1a0818031)) = box17503_10_gram1271_run0 := by decide +kernel

private def box17503_10_gram1271_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1271_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a25121a075a193814381a251215091a8))).map Grid.toRows)
private def box17503_10_gram1271_run8 : Option (Grid 11) := box17503_10_gram1271_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1271_run8_eq : (box17503_10_gram1271_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a25121a075a193814381a251215091a8)) = box17503_10_gram1271_run8 := by decide +kernel

private def box17503_10_gram1271_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1271_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_10_gram1271_run16 : Option (Grid 11) := box17503_10_gram1271_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1271_run16_eq : (box17503_10_gram1271_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0)) = box17503_10_gram1271_run16 := by decide +kernel

private def box17503_10_gram1271_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1271_run16.bind (run row17503Orientation.signs 2 0xa28582a0))).map Grid.toRows)
private def box17503_10_gram1271_run24 : Option (Grid 11) := box17503_10_gram1271_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1271_run24_eq : (box17503_10_gram1271_run16.bind (run row17503Orientation.signs 2 0xa28582a0)) = box17503_10_gram1271_run24 := by decide +kernel

private theorem box17503_10_gram1271_run : box17503_10_gram1269_right.bind (run row17503Orientation.signs 26 0xa28582a0a28582a0a28582a0a28582a0a28582a0a25121a075a193814381a251215091a851a850a890a4918484a140a1a0818031) = box17503_10_gram1271_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa28582a0a28582a0a28582a0a28582a0a28582a0a25121a075a193814381a251215091a851a850a890a4918484a140a1a0818031 box17503_10_gram1271_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa28582a0a28582a0a28582a0a28582a0a28582a0a25121a075a193814381a251215091a8 box17503_10_gram1271_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa28582a0a28582a0a28582a0a28582a0a28582a0 box17503_10_gram1271_run16_eq (box17503_10_gram1271_run24_eq)))

private def box17503_10_gram1271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1271_run24 0 0 1 10 (105006321151375) false).map Grid.toRows)
private def box17503_10_gram1271_left : Option (Grid 11) := box17503_10_gram1271_leftRows.map Grid.ofRows
private theorem box17503_10_gram1271_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1271_run24 0 0 1 10 (105006321151375) false = box17503_10_gram1271_left := by decide +kernel

private def box17503_10_gram1271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1271_run24 0 0 1 10 (105006321151375) true).map Grid.toRows)
private def box17503_10_gram1271_right : Option (Grid 11) := box17503_10_gram1271_rightRows.map Grid.ofRows
private theorem box17503_10_gram1271_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1271_run24 0 0 1 10 (105006321151375) true = box17503_10_gram1271_right := by decide +kernel

private def box17503_10_gram1272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1271_left.bind (run row17503Orientation.signs 8 0x8094905292a1a251a941502121a051a850a892769184954397a184a154a140a1a0817251a94121a0))).map Grid.toRows)
private def box17503_10_gram1272_run0 : Option (Grid 11) := box17503_10_gram1272_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1272_run0_eq : (box17503_10_gram1271_left.bind (run row17503Orientation.signs 8 0x8094905292a1a251a941502121a051a850a892769184954397a184a154a140a1a0817251a94121a0)) = box17503_10_gram1272_run0 := by decide +kernel

private def box17503_10_gram1272_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1272_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a251a941502121a051a850a8927691849543))).map Grid.toRows)
private def box17503_10_gram1272_run8 : Option (Grid 11) := box17503_10_gram1272_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1272_run8_eq : (box17503_10_gram1272_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a251a941502121a051a850a8927691849543)) = box17503_10_gram1272_run8 := by decide +kernel

private def box17503_10_gram1272_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1272_run8.bind (run row17503Orientation.signs 4 0x8094905292a1a251))).map Grid.toRows)
private def box17503_10_gram1272_run16 : Option (Grid 11) := box17503_10_gram1272_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1272_run16_eq : (box17503_10_gram1272_run8.bind (run row17503Orientation.signs 4 0x8094905292a1a251)) = box17503_10_gram1272_run16 := by decide +kernel

private theorem box17503_10_gram1272_run : box17503_10_gram1271_left.bind (run row17503Orientation.signs 20 0x8094905292a1a251a941502121a051a850a892769184954397a184a154a140a1a0817251a94121a0) = box17503_10_gram1272_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x8094905292a1a251a941502121a051a850a892769184954397a184a154a140a1a0817251a94121a0 box17503_10_gram1272_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x8094905292a1a251a941502121a051a850a8927691849543 box17503_10_gram1272_run8_eq (box17503_10_gram1272_run16_eq))

def box17503_10_gram1272 : Tree 11 := .close 20 0x8094905292a1a251a941502121a051a850a892769184954397a184a154a140a1a0817251a94121a0
private theorem box17503_10_gram1272_checked : box17503_10_gram1272.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1271_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1272_run (by decide +kernel)

private def box17503_10_gram1273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1271_right.bind (run row17503Orientation.signs 8 0x312032a921a993a8a2989276a94397a192a14381a2517251a94121a093a891a851a89184a94384a1a381a081a941))).map Grid.toRows)
private def box17503_10_gram1273_run0 : Option (Grid 11) := box17503_10_gram1273_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1273_run0_eq : (box17503_10_gram1271_right.bind (run row17503Orientation.signs 8 0x312032a921a993a8a2989276a94397a192a14381a2517251a94121a093a891a851a89184a94384a1a381a081a941)) = box17503_10_gram1273_run0 := by decide +kernel

private def box17503_10_gram1273_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1273_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a2989276a94397a192a14381a2517251a94121a093a8))).map Grid.toRows)
private def box17503_10_gram1273_run8 : Option (Grid 11) := box17503_10_gram1273_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1273_run8_eq : (box17503_10_gram1273_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a2989276a94397a192a14381a2517251a94121a093a8)) = box17503_10_gram1273_run8 := by decide +kernel

private def box17503_10_gram1273_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1273_run8.bind (run row17503Orientation.signs 7 0x312032a921a993a8a2989276a943))).map Grid.toRows)
private def box17503_10_gram1273_run16 : Option (Grid 11) := box17503_10_gram1273_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1273_run16_eq : (box17503_10_gram1273_run8.bind (run row17503Orientation.signs 7 0x312032a921a993a8a2989276a943)) = box17503_10_gram1273_run16 := by decide +kernel

private theorem box17503_10_gram1273_run : box17503_10_gram1271_right.bind (run row17503Orientation.signs 23 0x312032a921a993a8a2989276a94397a192a14381a2517251a94121a093a891a851a89184a94384a1a381a081a941) = box17503_10_gram1273_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x312032a921a993a8a2989276a94397a192a14381a2517251a94121a093a891a851a89184a94384a1a381a081a941 box17503_10_gram1273_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x312032a921a993a8a2989276a94397a192a14381a2517251a94121a093a8 box17503_10_gram1273_run8_eq (box17503_10_gram1273_run16_eq))

def box17503_10_gram1273 : Tree 11 := .close 23 0x312032a921a993a8a2989276a94397a192a14381a2517251a94121a093a891a851a89184a94384a1a381a081a941
private theorem box17503_10_gram1273_checked : box17503_10_gram1273.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1271_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1273_run (by decide +kernel)

def box17503_10_gram1271 : Tree 11 := .split 26 0xa28582a0a28582a0a28582a0a28582a0a28582a0a25121a075a193814381a251215091a851a850a890a4918484a140a1a0818031 1 10 (105006321151375) box17503_10_gram1272 box17503_10_gram1273
private theorem box17503_10_gram1271_checked : box17503_10_gram1271.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1269_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1271_run box17503_10_gram1271_left_eq box17503_10_gram1271_right_eq box17503_10_gram1272_checked box17503_10_gram1273_checked

def box17503_10_gram1269 : Tree 11 := .split 2 0xa083a381 1 8 (186794272551659) box17503_10_gram1270 box17503_10_gram1271
private theorem box17503_10_gram1269_checked : box17503_10_gram1269.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1268_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1269_run box17503_10_gram1269_left_eq box17503_10_gram1269_right_eq box17503_10_gram1270_checked box17503_10_gram1271_checked

private def box17503_10_gram1274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1268_right.bind (run row17503Orientation.signs 5 0x87a575a151a8a083a381))).map Grid.toRows)
private def box17503_10_gram1274_run0 : Option (Grid 11) := box17503_10_gram1274_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1274_run0_eq : (box17503_10_gram1268_right.bind (run row17503Orientation.signs 5 0x87a575a151a8a083a381)) = box17503_10_gram1274_run0 := by decide +kernel

private theorem box17503_10_gram1274_run : box17503_10_gram1268_right.bind (run row17503Orientation.signs 5 0x87a575a151a8a083a381) = box17503_10_gram1274_run0 :=
  box17503_10_gram1274_run0_eq

private def box17503_10_gram1274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1274_run0 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram1274_left : Option (Grid 11) := box17503_10_gram1274_leftRows.map Grid.ofRows
private theorem box17503_10_gram1274_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1274_run0 0 0 1 8 (186794272551659) false = box17503_10_gram1274_left := by decide +kernel

private def box17503_10_gram1274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1274_run0 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram1274_right : Option (Grid 11) := box17503_10_gram1274_rightRows.map Grid.ofRows
private theorem box17503_10_gram1274_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1274_run0 0 0 1 8 (186794272551659) true = box17503_10_gram1274_right := by decide +kernel

private def box17503_10_gram1275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1274_left.bind (run row17503Orientation.signs 8 0x1043439242a1938142a02130321021a942989276a285928572859183954397a197819381a94182a0918375a154a1938143814081a251215075a853a851a850a89184918387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_10_gram1275_run0 : Option (Grid 11) := box17503_10_gram1275_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1275_run0_eq : (box17503_10_gram1274_left.bind (run row17503Orientation.signs 8 0x1043439242a1938142a02130321021a942989276a285928572859183954397a197819381a94182a0918375a154a1938143814081a251215075a853a851a850a89184918387a184a1a3819381a0818031)) = box17503_10_gram1275_run0 := by decide +kernel

private def box17503_10_gram1275_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1275_run0.bind (run row17503Orientation.signs 8 0x1043439242a1938142a02130321021a942989276a285928572859183954397a197819381a94182a0918375a154a1938143814081a251215075a853a851a850a8))).map Grid.toRows)
private def box17503_10_gram1275_run8 : Option (Grid 11) := box17503_10_gram1275_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1275_run8_eq : (box17503_10_gram1275_run0.bind (run row17503Orientation.signs 8 0x1043439242a1938142a02130321021a942989276a285928572859183954397a197819381a94182a0918375a154a1938143814081a251215075a853a851a850a8)) = box17503_10_gram1275_run8 := by decide +kernel

private def box17503_10_gram1275_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1275_run8.bind (run row17503Orientation.signs 8 0x1043439242a1938142a02130321021a942989276a285928572859183954397a197819381a94182a0918375a154a19381))).map Grid.toRows)
private def box17503_10_gram1275_run16 : Option (Grid 11) := box17503_10_gram1275_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1275_run16_eq : (box17503_10_gram1275_run8.bind (run row17503Orientation.signs 8 0x1043439242a1938142a02130321021a942989276a285928572859183954397a197819381a94182a0918375a154a19381)) = box17503_10_gram1275_run16 := by decide +kernel

private def box17503_10_gram1275_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1275_run16.bind (run row17503Orientation.signs 8 0x1043439242a1938142a02130321021a942989276a285928572859183954397a1))).map Grid.toRows)
private def box17503_10_gram1275_run24 : Option (Grid 11) := box17503_10_gram1275_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1275_run24_eq : (box17503_10_gram1275_run16.bind (run row17503Orientation.signs 8 0x1043439242a1938142a02130321021a942989276a285928572859183954397a1)) = box17503_10_gram1275_run24 := by decide +kernel

private def box17503_10_gram1275_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1275_run24.bind (run row17503Orientation.signs 8 0x1043439242a1938142a02130321021a9))).map Grid.toRows)
private def box17503_10_gram1275_run32 : Option (Grid 11) := box17503_10_gram1275_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1275_run32_eq : (box17503_10_gram1275_run24.bind (run row17503Orientation.signs 8 0x1043439242a1938142a02130321021a9)) = box17503_10_gram1275_run32 := by decide +kernel

private theorem box17503_10_gram1275_run : box17503_10_gram1274_left.bind (run row17503Orientation.signs 40 0x1043439242a1938142a02130321021a942989276a285928572859183954397a197819381a94182a0918375a154a1938143814081a251215075a853a851a850a89184918387a184a1a3819381a0818031) = box17503_10_gram1275_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x1043439242a1938142a02130321021a942989276a285928572859183954397a197819381a94182a0918375a154a1938143814081a251215075a853a851a850a89184918387a184a1a3819381a0818031 box17503_10_gram1275_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x1043439242a1938142a02130321021a942989276a285928572859183954397a197819381a94182a0918375a154a1938143814081a251215075a853a851a850a8 box17503_10_gram1275_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x1043439242a1938142a02130321021a942989276a285928572859183954397a197819381a94182a0918375a154a19381 box17503_10_gram1275_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x1043439242a1938142a02130321021a942989276a285928572859183954397a1 box17503_10_gram1275_run24_eq (box17503_10_gram1275_run32_eq))))

def box17503_10_gram1275 : Tree 11 := .close 40 0x1043439242a1938142a02130321021a942989276a285928572859183954397a197819381a94182a0918375a154a1938143814081a251215075a853a851a850a89184918387a184a1a3819381a0818031
private theorem box17503_10_gram1275_checked : box17503_10_gram1275.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1274_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1275_run (by decide +kernel)

private def box17503_10_gram1276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1274_right.bind (run row17503Orientation.signs 8 0x809490a2905240a1a271a941a04121a0409872969276a285928591839543905297a17251a94182a021a093a89276a28592859183954397a17251a94182a021a093a8a2859183a94182a093a8a28591839381a94182a0918375a154a193814381a2519031215053a891a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_10_gram1276_run0 : Option (Grid 11) := box17503_10_gram1276_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1276_run0_eq : (box17503_10_gram1274_right.bind (run row17503Orientation.signs 8 0x809490a2905240a1a271a941a04121a0409872969276a285928591839543905297a17251a94182a021a093a89276a28592859183954397a17251a94182a021a093a8a2859183a94182a093a8a28591839381a94182a0918375a154a193814381a2519031215053a891a851a850a8918484a1a381a0818031)) = box17503_10_gram1276_run0 := by decide +kernel

private def box17503_10_gram1276_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1276_run0.bind (run row17503Orientation.signs 8 0x809490a2905240a1a271a941a04121a0409872969276a285928591839543905297a17251a94182a021a093a89276a28592859183954397a17251a94182a021a093a8a2859183a94182a093a8a28591839381a94182a0918375a154a193814381a2519031215053a8))).map Grid.toRows)
private def box17503_10_gram1276_run8 : Option (Grid 11) := box17503_10_gram1276_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1276_run8_eq : (box17503_10_gram1276_run0.bind (run row17503Orientation.signs 8 0x809490a2905240a1a271a941a04121a0409872969276a285928591839543905297a17251a94182a021a093a89276a28592859183954397a17251a94182a021a093a8a2859183a94182a093a8a28591839381a94182a0918375a154a193814381a2519031215053a8)) = box17503_10_gram1276_run8 := by decide +kernel

private def box17503_10_gram1276_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1276_run8.bind (run row17503Orientation.signs 8 0x809490a2905240a1a271a941a04121a0409872969276a285928591839543905297a17251a94182a021a093a89276a28592859183954397a17251a94182a021a093a8a2859183a94182a093a8a28591839381a94182a09183))).map Grid.toRows)
private def box17503_10_gram1276_run16 : Option (Grid 11) := box17503_10_gram1276_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1276_run16_eq : (box17503_10_gram1276_run8.bind (run row17503Orientation.signs 8 0x809490a2905240a1a271a941a04121a0409872969276a285928591839543905297a17251a94182a021a093a89276a28592859183954397a17251a94182a021a093a8a2859183a94182a093a8a28591839381a94182a09183)) = box17503_10_gram1276_run16 := by decide +kernel

private def box17503_10_gram1276_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1276_run16.bind (run row17503Orientation.signs 8 0x809490a2905240a1a271a941a04121a0409872969276a285928591839543905297a17251a94182a021a093a89276a28592859183954397a17251a94182a021a093a8a2859183a941))).map Grid.toRows)
private def box17503_10_gram1276_run24 : Option (Grid 11) := box17503_10_gram1276_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1276_run24_eq : (box17503_10_gram1276_run16.bind (run row17503Orientation.signs 8 0x809490a2905240a1a271a941a04121a0409872969276a285928591839543905297a17251a94182a021a093a89276a28592859183954397a17251a94182a021a093a8a2859183a941)) = box17503_10_gram1276_run24 := by decide +kernel

private def box17503_10_gram1276_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1276_run24.bind (run row17503Orientation.signs 8 0x809490a2905240a1a271a941a04121a0409872969276a285928591839543905297a17251a94182a021a093a89276a28592859183954397a1))).map Grid.toRows)
private def box17503_10_gram1276_run32 : Option (Grid 11) := box17503_10_gram1276_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1276_run32_eq : (box17503_10_gram1276_run24.bind (run row17503Orientation.signs 8 0x809490a2905240a1a271a941a04121a0409872969276a285928591839543905297a17251a94182a021a093a89276a28592859183954397a1)) = box17503_10_gram1276_run32 := by decide +kernel

private def box17503_10_gram1276_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1276_run32.bind (run row17503Orientation.signs 8 0x809490a2905240a1a271a941a04121a0409872969276a285928591839543905297a17251a94182a0))).map Grid.toRows)
private def box17503_10_gram1276_run40 : Option (Grid 11) := box17503_10_gram1276_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1276_run40_eq : (box17503_10_gram1276_run32.bind (run row17503Orientation.signs 8 0x809490a2905240a1a271a941a04121a0409872969276a285928591839543905297a17251a94182a0)) = box17503_10_gram1276_run40 := by decide +kernel

private def box17503_10_gram1276_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1276_run40.bind (run row17503Orientation.signs 8 0x809490a2905240a1a271a941a04121a0409872969276a285))).map Grid.toRows)
private def box17503_10_gram1276_run48 : Option (Grid 11) := box17503_10_gram1276_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1276_run48_eq : (box17503_10_gram1276_run40.bind (run row17503Orientation.signs 8 0x809490a2905240a1a271a941a04121a0409872969276a285)) = box17503_10_gram1276_run48 := by decide +kernel

private def box17503_10_gram1276_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1276_run48.bind (run row17503Orientation.signs 4 0x809490a2905240a1))).map Grid.toRows)
private def box17503_10_gram1276_run56 : Option (Grid 11) := box17503_10_gram1276_run56Rows.map Grid.ofRows
private theorem box17503_10_gram1276_run56_eq : (box17503_10_gram1276_run48.bind (run row17503Orientation.signs 4 0x809490a2905240a1)) = box17503_10_gram1276_run56 := by decide +kernel

private theorem box17503_10_gram1276_run : box17503_10_gram1274_right.bind (run row17503Orientation.signs 60 0x809490a2905240a1a271a941a04121a0409872969276a285928591839543905297a17251a94182a021a093a89276a28592859183954397a17251a94182a021a093a8a2859183a94182a093a8a28591839381a94182a0918375a154a193814381a2519031215053a891a851a850a8918484a1a381a0818031) = box17503_10_gram1276_run56 :=
  run_from_eq row17503Orientation.signs 8 52 0x809490a2905240a1a271a941a04121a0409872969276a285928591839543905297a17251a94182a021a093a89276a28592859183954397a17251a94182a021a093a8a2859183a94182a093a8a28591839381a94182a0918375a154a193814381a2519031215053a891a851a850a8918484a1a381a0818031 box17503_10_gram1276_run0_eq (run_from_eq row17503Orientation.signs 8 44 0x809490a2905240a1a271a941a04121a0409872969276a285928591839543905297a17251a94182a021a093a89276a28592859183954397a17251a94182a021a093a8a2859183a94182a093a8a28591839381a94182a0918375a154a193814381a2519031215053a8 box17503_10_gram1276_run8_eq (run_from_eq row17503Orientation.signs 8 36 0x809490a2905240a1a271a941a04121a0409872969276a285928591839543905297a17251a94182a021a093a89276a28592859183954397a17251a94182a021a093a8a2859183a94182a093a8a28591839381a94182a09183 box17503_10_gram1276_run16_eq (run_from_eq row17503Orientation.signs 8 28 0x809490a2905240a1a271a941a04121a0409872969276a285928591839543905297a17251a94182a021a093a89276a28592859183954397a17251a94182a021a093a8a2859183a941 box17503_10_gram1276_run24_eq (run_from_eq row17503Orientation.signs 8 20 0x809490a2905240a1a271a941a04121a0409872969276a285928591839543905297a17251a94182a021a093a89276a28592859183954397a1 box17503_10_gram1276_run32_eq (run_from_eq row17503Orientation.signs 8 12 0x809490a2905240a1a271a941a04121a0409872969276a285928591839543905297a17251a94182a0 box17503_10_gram1276_run40_eq (run_from_eq row17503Orientation.signs 8 4 0x809490a2905240a1a271a941a04121a0409872969276a285 box17503_10_gram1276_run48_eq (box17503_10_gram1276_run56_eq)))))))

def box17503_10_gram1276 : Tree 11 := .close 60 0x809490a2905240a1a271a941a04121a0409872969276a285928591839543905297a17251a94182a021a093a89276a28592859183954397a17251a94182a021a093a8a2859183a94182a093a8a28591839381a94182a0918375a154a193814381a2519031215053a891a851a850a8918484a1a381a0818031
private theorem box17503_10_gram1276_checked : box17503_10_gram1276.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1274_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1276_run (by decide +kernel)

def box17503_10_gram1274 : Tree 11 := .split 5 0x87a575a151a8a083a381 1 8 (186794272551659) box17503_10_gram1275 box17503_10_gram1276
private theorem box17503_10_gram1274_checked : box17503_10_gram1274.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1268_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1274_run box17503_10_gram1274_left_eq box17503_10_gram1274_right_eq box17503_10_gram1275_checked box17503_10_gram1276_checked

def box17503_10_gram1268 : Tree 11 := .split 4 0x9183938191839381 8 10 (-61167687849078) box17503_10_gram1269 box17503_10_gram1274
private theorem box17503_10_gram1268_checked : box17503_10_gram1268.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1267_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1268_run box17503_10_gram1268_left_eq box17503_10_gram1268_right_eq box17503_10_gram1269_checked box17503_10_gram1274_checked

private def box17503_10_gram1277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1267_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_10_gram1277_run0 : Option (Grid 11) := box17503_10_gram1277_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1277_run0_eq : (box17503_10_gram1267_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_10_gram1277_run0 := by decide +kernel

private theorem box17503_10_gram1277_run : box17503_10_gram1267_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_10_gram1277_run0 :=
  box17503_10_gram1277_run0_eq

private def box17503_10_gram1277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1277_run0 0 0 8 10 (-61167687849078) false).map Grid.toRows)
private def box17503_10_gram1277_left : Option (Grid 11) := box17503_10_gram1277_leftRows.map Grid.ofRows
private theorem box17503_10_gram1277_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1277_run0 0 0 8 10 (-61167687849078) false = box17503_10_gram1277_left := by decide +kernel

private def box17503_10_gram1277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1277_run0 0 0 8 10 (-61167687849078) true).map Grid.toRows)
private def box17503_10_gram1277_right : Option (Grid 11) := box17503_10_gram1277_rightRows.map Grid.ofRows
private theorem box17503_10_gram1277_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1277_run0 0 0 8 10 (-61167687849078) true = box17503_10_gram1277_right := by decide +kernel

private def box17503_10_gram1278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1277_left.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_10_gram1278_run0 : Option (Grid 11) := box17503_10_gram1278_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1278_run0_eq : (box17503_10_gram1277_left.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_10_gram1278_run0 := by decide +kernel

private theorem box17503_10_gram1278_run : box17503_10_gram1277_left.bind (run row17503Orientation.signs 1 0x91a8) = box17503_10_gram1278_run0 :=
  box17503_10_gram1278_run0_eq

private def box17503_10_gram1278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1278_run0 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram1278_left : Option (Grid 11) := box17503_10_gram1278_leftRows.map Grid.ofRows
private theorem box17503_10_gram1278_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1278_run0 0 0 1 8 (186794272551659) false = box17503_10_gram1278_left := by decide +kernel

private def box17503_10_gram1278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1278_run0 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram1278_right : Option (Grid 11) := box17503_10_gram1278_rightRows.map Grid.ofRows
private theorem box17503_10_gram1278_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1278_run0 0 0 1 8 (186794272551659) true = box17503_10_gram1278_right := by decide +kernel

private def box17503_10_gram1279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1278_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a093814381a25151a884a1a0818031))).map Grid.toRows)
private def box17503_10_gram1279_run0 : Option (Grid 11) := box17503_10_gram1279_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1279_run0_eq : (box17503_10_gram1278_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a093814381a25151a884a1a0818031)) = box17503_10_gram1279_run0 := by decide +kernel

private def box17503_10_gram1279_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1279_run0.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285))).map Grid.toRows)
private def box17503_10_gram1279_run8 : Option (Grid 11) := box17503_10_gram1279_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1279_run8_eq : (box17503_10_gram1279_run0.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285)) = box17503_10_gram1279_run8 := by decide +kernel

private theorem box17503_10_gram1279_run : box17503_10_gram1278_left.bind (run row17503Orientation.signs 13 0xa28582a0a28582a0a28582a093814381a25151a884a1a0818031) = box17503_10_gram1279_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa28582a0a28582a0a28582a093814381a25151a884a1a0818031 box17503_10_gram1279_run0_eq (box17503_10_gram1279_run8_eq)

private def box17503_10_gram1279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1279_run8 0 0 1 10 (117531644952031) false).map Grid.toRows)
private def box17503_10_gram1279_left : Option (Grid 11) := box17503_10_gram1279_leftRows.map Grid.ofRows
private theorem box17503_10_gram1279_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1279_run8 0 0 1 10 (117531644952031) false = box17503_10_gram1279_left := by decide +kernel

private def box17503_10_gram1279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1279_run8 0 0 1 10 (117531644952031) true).map Grid.toRows)
private def box17503_10_gram1279_right : Option (Grid 11) := box17503_10_gram1279_rightRows.map Grid.ofRows
private theorem box17503_10_gram1279_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1279_run8 0 0 1 10 (117531644952031) true = box17503_10_gram1279_right := by decide +kernel

private def box17503_10_gram1280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1279_left.bind (run row17503Orientation.signs 8 0x92769285954397a154a17251a94182a021a053a851a89384918475a184a1a381a081))).map Grid.toRows)
private def box17503_10_gram1280_run0 : Option (Grid 11) := box17503_10_gram1280_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1280_run0_eq : (box17503_10_gram1279_left.bind (run row17503Orientation.signs 8 0x92769285954397a154a17251a94182a021a053a851a89384918475a184a1a381a081)) = box17503_10_gram1280_run0 := by decide +kernel

private def box17503_10_gram1280_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1280_run0.bind (run row17503Orientation.signs 8 0x92769285954397a154a17251a94182a021a0))).map Grid.toRows)
private def box17503_10_gram1280_run8 : Option (Grid 11) := box17503_10_gram1280_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1280_run8_eq : (box17503_10_gram1280_run0.bind (run row17503Orientation.signs 8 0x92769285954397a154a17251a94182a021a0)) = box17503_10_gram1280_run8 := by decide +kernel

private def box17503_10_gram1280_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1280_run8.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_10_gram1280_run16 : Option (Grid 11) := box17503_10_gram1280_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1280_run16_eq : (box17503_10_gram1280_run8.bind (run row17503Orientation.signs 1 0x9276)) = box17503_10_gram1280_run16 := by decide +kernel

private theorem box17503_10_gram1280_run : box17503_10_gram1279_left.bind (run row17503Orientation.signs 17 0x92769285954397a154a17251a94182a021a053a851a89384918475a184a1a381a081) = box17503_10_gram1280_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x92769285954397a154a17251a94182a021a053a851a89384918475a184a1a381a081 box17503_10_gram1280_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x92769285954397a154a17251a94182a021a0 box17503_10_gram1280_run8_eq (box17503_10_gram1280_run16_eq))

def box17503_10_gram1280 : Tree 11 := .close 17 0x92769285954397a154a17251a94182a021a053a851a89384918475a184a1a381a081
private theorem box17503_10_gram1280_checked : box17503_10_gram1280.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1279_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1280_run (by decide +kernel)

private def box17503_10_gram1281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1279_right.bind (run row17503Orientation.signs 8 0x312032a921a993a89276a285a94397a14381725182a021a093a89184a94375a184a1a381a081a941))).map Grid.toRows)
private def box17503_10_gram1281_run0 : Option (Grid 11) := box17503_10_gram1281_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1281_run0_eq : (box17503_10_gram1279_right.bind (run row17503Orientation.signs 8 0x312032a921a993a89276a285a94397a14381725182a021a093a89184a94375a184a1a381a081a941)) = box17503_10_gram1281_run0 := by decide +kernel

private def box17503_10_gram1281_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1281_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a89276a285a94397a14381725182a021a0))).map Grid.toRows)
private def box17503_10_gram1281_run8 : Option (Grid 11) := box17503_10_gram1281_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1281_run8_eq : (box17503_10_gram1281_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a89276a285a94397a14381725182a021a0)) = box17503_10_gram1281_run8 := by decide +kernel

private def box17503_10_gram1281_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1281_run8.bind (run row17503Orientation.signs 4 0x312032a921a993a8))).map Grid.toRows)
private def box17503_10_gram1281_run16 : Option (Grid 11) := box17503_10_gram1281_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1281_run16_eq : (box17503_10_gram1281_run8.bind (run row17503Orientation.signs 4 0x312032a921a993a8)) = box17503_10_gram1281_run16 := by decide +kernel

private theorem box17503_10_gram1281_run : box17503_10_gram1279_right.bind (run row17503Orientation.signs 20 0x312032a921a993a89276a285a94397a14381725182a021a093a89184a94375a184a1a381a081a941) = box17503_10_gram1281_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x312032a921a993a89276a285a94397a14381725182a021a093a89184a94375a184a1a381a081a941 box17503_10_gram1281_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x312032a921a993a89276a285a94397a14381725182a021a0 box17503_10_gram1281_run8_eq (box17503_10_gram1281_run16_eq))

def box17503_10_gram1281 : Tree 11 := .close 20 0x312032a921a993a89276a285a94397a14381725182a021a093a89184a94375a184a1a381a081a941
private theorem box17503_10_gram1281_checked : box17503_10_gram1281.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1279_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1281_run (by decide +kernel)

def box17503_10_gram1279 : Tree 11 := .split 13 0xa28582a0a28582a0a28582a093814381a25151a884a1a0818031 1 10 (117531644952031) box17503_10_gram1280 box17503_10_gram1281
private theorem box17503_10_gram1279_checked : box17503_10_gram1279.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1278_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1279_run box17503_10_gram1279_left_eq box17503_10_gram1279_right_eq box17503_10_gram1280_checked box17503_10_gram1281_checked

private def box17503_10_gram1282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1278_right.bind (run row17503Orientation.signs 8 0x215050a8954354a193814381a081903153a891a851a8a083a38193818031))).map Grid.toRows)
private def box17503_10_gram1282_run0 : Option (Grid 11) := box17503_10_gram1282_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1282_run0_eq : (box17503_10_gram1278_right.bind (run row17503Orientation.signs 8 0x215050a8954354a193814381a081903153a891a851a8a083a38193818031)) = box17503_10_gram1282_run0 := by decide +kernel

private def box17503_10_gram1282_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1282_run0.bind (run row17503Orientation.signs 7 0x215050a8954354a193814381a081))).map Grid.toRows)
private def box17503_10_gram1282_run8 : Option (Grid 11) := box17503_10_gram1282_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1282_run8_eq : (box17503_10_gram1282_run0.bind (run row17503Orientation.signs 7 0x215050a8954354a193814381a081)) = box17503_10_gram1282_run8 := by decide +kernel

private theorem box17503_10_gram1282_run : box17503_10_gram1278_right.bind (run row17503Orientation.signs 15 0x215050a8954354a193814381a081903153a891a851a8a083a38193818031) = box17503_10_gram1282_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x215050a8954354a193814381a081903153a891a851a8a083a38193818031 box17503_10_gram1282_run0_eq (box17503_10_gram1282_run8_eq)

private def box17503_10_gram1282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1282_run8 0 0 1 10 (117531644952031) false).map Grid.toRows)
private def box17503_10_gram1282_left : Option (Grid 11) := box17503_10_gram1282_leftRows.map Grid.ofRows
private theorem box17503_10_gram1282_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1282_run8 0 0 1 10 (117531644952031) false = box17503_10_gram1282_left := by decide +kernel

private def box17503_10_gram1282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1282_run8 0 0 1 10 (117531644952031) true).map Grid.toRows)
private def box17503_10_gram1282_right : Option (Grid 11) := box17503_10_gram1282_rightRows.map Grid.ofRows
private theorem box17503_10_gram1282_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1282_run8 0 0 1 10 (117531644952031) true = box17503_10_gram1282_right := by decide +kernel

private def box17503_10_gram1283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1282_left.bind (run row17503Orientation.signs 8 0xa9329381a251a941a3413290914091302130431032104098927632949043905292a142a1a25172514251502121a097a895a893a89276a943a251725121a097a893a8a94397a1a25121a093a8a943954387a175a14381a25121a093a851a850a8918487a384a140a1a381a081a251a941))).map Grid.toRows)
private def box17503_10_gram1283_run0 : Option (Grid 11) := box17503_10_gram1283_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1283_run0_eq : (box17503_10_gram1282_left.bind (run row17503Orientation.signs 8 0xa9329381a251a941a3413290914091302130431032104098927632949043905292a142a1a25172514251502121a097a895a893a89276a943a251725121a097a893a8a94397a1a25121a093a8a943954387a175a14381a25121a093a851a850a8918487a384a140a1a381a081a251a941)) = box17503_10_gram1283_run0 := by decide +kernel

private def box17503_10_gram1283_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1283_run0.bind (run row17503Orientation.signs 8 0xa9329381a251a941a3413290914091302130431032104098927632949043905292a142a1a25172514251502121a097a895a893a89276a943a251725121a097a893a8a94397a1a25121a093a8a943954387a175a14381a25121a093a851a850a8))).map Grid.toRows)
private def box17503_10_gram1283_run8 : Option (Grid 11) := box17503_10_gram1283_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1283_run8_eq : (box17503_10_gram1283_run0.bind (run row17503Orientation.signs 8 0xa9329381a251a941a3413290914091302130431032104098927632949043905292a142a1a25172514251502121a097a895a893a89276a943a251725121a097a893a8a94397a1a25121a093a8a943954387a175a14381a25121a093a851a850a8)) = box17503_10_gram1283_run8 := by decide +kernel

private def box17503_10_gram1283_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1283_run8.bind (run row17503Orientation.signs 8 0xa9329381a251a941a3413290914091302130431032104098927632949043905292a142a1a25172514251502121a097a895a893a89276a943a251725121a097a893a8a94397a1a25121a093a8a9439543))).map Grid.toRows)
private def box17503_10_gram1283_run16 : Option (Grid 11) := box17503_10_gram1283_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1283_run16_eq : (box17503_10_gram1283_run8.bind (run row17503Orientation.signs 8 0xa9329381a251a941a3413290914091302130431032104098927632949043905292a142a1a25172514251502121a097a895a893a89276a943a251725121a097a893a8a94397a1a25121a093a8a9439543)) = box17503_10_gram1283_run16 := by decide +kernel

private def box17503_10_gram1283_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1283_run16.bind (run row17503Orientation.signs 8 0xa9329381a251a941a3413290914091302130431032104098927632949043905292a142a1a25172514251502121a097a895a893a89276a943a251725121a097a8))).map Grid.toRows)
private def box17503_10_gram1283_run24 : Option (Grid 11) := box17503_10_gram1283_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1283_run24_eq : (box17503_10_gram1283_run16.bind (run row17503Orientation.signs 8 0xa9329381a251a941a3413290914091302130431032104098927632949043905292a142a1a25172514251502121a097a895a893a89276a943a251725121a097a8)) = box17503_10_gram1283_run24 := by decide +kernel

private def box17503_10_gram1283_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1283_run24.bind (run row17503Orientation.signs 8 0xa9329381a251a941a3413290914091302130431032104098927632949043905292a142a1a25172514251502121a097a8))).map Grid.toRows)
private def box17503_10_gram1283_run32 : Option (Grid 11) := box17503_10_gram1283_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1283_run32_eq : (box17503_10_gram1283_run24.bind (run row17503Orientation.signs 8 0xa9329381a251a941a3413290914091302130431032104098927632949043905292a142a1a25172514251502121a097a8)) = box17503_10_gram1283_run32 := by decide +kernel

private def box17503_10_gram1283_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1283_run32.bind (run row17503Orientation.signs 8 0xa9329381a251a941a34132909140913021304310321040989276329490439052))).map Grid.toRows)
private def box17503_10_gram1283_run40 : Option (Grid 11) := box17503_10_gram1283_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1283_run40_eq : (box17503_10_gram1283_run32.bind (run row17503Orientation.signs 8 0xa9329381a251a941a34132909140913021304310321040989276329490439052)) = box17503_10_gram1283_run40 := by decide +kernel

private def box17503_10_gram1283_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1283_run40.bind (run row17503Orientation.signs 8 0xa9329381a251a941a341329091409130))).map Grid.toRows)
private def box17503_10_gram1283_run48 : Option (Grid 11) := box17503_10_gram1283_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1283_run48_eq : (box17503_10_gram1283_run40.bind (run row17503Orientation.signs 8 0xa9329381a251a941a341329091409130)) = box17503_10_gram1283_run48 := by decide +kernel

private theorem box17503_10_gram1283_run : box17503_10_gram1282_left.bind (run row17503Orientation.signs 56 0xa9329381a251a941a3413290914091302130431032104098927632949043905292a142a1a25172514251502121a097a895a893a89276a943a251725121a097a893a8a94397a1a25121a093a8a943954387a175a14381a25121a093a851a850a8918487a384a140a1a381a081a251a941) = box17503_10_gram1283_run48 :=
  run_from_eq row17503Orientation.signs 8 48 0xa9329381a251a941a3413290914091302130431032104098927632949043905292a142a1a25172514251502121a097a895a893a89276a943a251725121a097a893a8a94397a1a25121a093a8a943954387a175a14381a25121a093a851a850a8918487a384a140a1a381a081a251a941 box17503_10_gram1283_run0_eq (run_from_eq row17503Orientation.signs 8 40 0xa9329381a251a941a3413290914091302130431032104098927632949043905292a142a1a25172514251502121a097a895a893a89276a943a251725121a097a893a8a94397a1a25121a093a8a943954387a175a14381a25121a093a851a850a8 box17503_10_gram1283_run8_eq (run_from_eq row17503Orientation.signs 8 32 0xa9329381a251a941a3413290914091302130431032104098927632949043905292a142a1a25172514251502121a097a895a893a89276a943a251725121a097a893a8a94397a1a25121a093a8a9439543 box17503_10_gram1283_run16_eq (run_from_eq row17503Orientation.signs 8 24 0xa9329381a251a941a3413290914091302130431032104098927632949043905292a142a1a25172514251502121a097a895a893a89276a943a251725121a097a8 box17503_10_gram1283_run24_eq (run_from_eq row17503Orientation.signs 8 16 0xa9329381a251a941a3413290914091302130431032104098927632949043905292a142a1a25172514251502121a097a8 box17503_10_gram1283_run32_eq (run_from_eq row17503Orientation.signs 8 8 0xa9329381a251a941a34132909140913021304310321040989276329490439052 box17503_10_gram1283_run40_eq (box17503_10_gram1283_run48_eq))))))

def box17503_10_gram1283 : Tree 11 := .close 56 0xa9329381a251a941a3413290914091302130431032104098927632949043905292a142a1a25172514251502121a097a895a893a89276a943a251725121a097a893a8a94397a1a25121a093a8a943954387a175a14381a25121a093a851a850a8918487a384a140a1a381a081a251a941
private theorem box17503_10_gram1283_checked : box17503_10_gram1283.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1282_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1283_run (by decide +kernel)

private def box17503_10_gram1284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1282_right.bind (run row17503Orientation.signs 8 0xa25121a093a8a943a25121a093a875a14381a25151a891a484a1a381a081a941))).map Grid.toRows)
private def box17503_10_gram1284_run0 : Option (Grid 11) := box17503_10_gram1284_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1284_run0_eq : (box17503_10_gram1282_right.bind (run row17503Orientation.signs 8 0xa25121a093a8a943a25121a093a875a14381a25151a891a484a1a381a081a941)) = box17503_10_gram1284_run0 := by decide +kernel

private def box17503_10_gram1284_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1284_run0.bind (run row17503Orientation.signs 8 0xa25121a093a8a943a25121a093a875a1))).map Grid.toRows)
private def box17503_10_gram1284_run8 : Option (Grid 11) := box17503_10_gram1284_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1284_run8_eq : (box17503_10_gram1284_run0.bind (run row17503Orientation.signs 8 0xa25121a093a8a943a25121a093a875a1)) = box17503_10_gram1284_run8 := by decide +kernel

private theorem box17503_10_gram1284_run : box17503_10_gram1282_right.bind (run row17503Orientation.signs 16 0xa25121a093a8a943a25121a093a875a14381a25151a891a484a1a381a081a941) = box17503_10_gram1284_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa25121a093a8a943a25121a093a875a14381a25151a891a484a1a381a081a941 box17503_10_gram1284_run0_eq (box17503_10_gram1284_run8_eq)

private def box17503_10_gram1284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1284_run8 0 0 8 10 (-67430349749406) false).map Grid.toRows)
private def box17503_10_gram1284_left : Option (Grid 11) := box17503_10_gram1284_leftRows.map Grid.ofRows
private theorem box17503_10_gram1284_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1284_run8 0 0 8 10 (-67430349749406) false = box17503_10_gram1284_left := by decide +kernel

private def box17503_10_gram1284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1284_run8 0 0 8 10 (-67430349749406) true).map Grid.toRows)
private def box17503_10_gram1284_right : Option (Grid 11) := box17503_10_gram1284_rightRows.map Grid.ofRows
private theorem box17503_10_gram1284_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1284_run8 0 0 8 10 (-67430349749406) true = box17503_10_gram1284_right := by decide +kernel

private def box17503_10_gram1285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1284_left.bind (run row17503Orientation.signs 8 0x84208410421082a9409882a5905292a142a1a2514251a9415021918091302130321095a832a8509882a58295a285a9439043905292a1a251502121a095a893a88295a94392a14381a25121a095a893a891a851a850a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_10_gram1285_run0 : Option (Grid 11) := box17503_10_gram1285_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1285_run0_eq : (box17503_10_gram1284_left.bind (run row17503Orientation.signs 8 0x84208410421082a9409882a5905292a142a1a2514251a9415021918091302130321095a832a8509882a58295a285a9439043905292a1a251502121a095a893a88295a94392a14381a25121a095a893a891a851a850a8a94384a140a1a381a081)) = box17503_10_gram1285_run0 := by decide +kernel

private def box17503_10_gram1285_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1285_run0.bind (run row17503Orientation.signs 8 0x84208410421082a9409882a5905292a142a1a2514251a9415021918091302130321095a832a8509882a58295a285a9439043905292a1a251502121a095a893a88295a94392a14381a25121a095a893a8))).map Grid.toRows)
private def box17503_10_gram1285_run8 : Option (Grid 11) := box17503_10_gram1285_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1285_run8_eq : (box17503_10_gram1285_run0.bind (run row17503Orientation.signs 8 0x84208410421082a9409882a5905292a142a1a2514251a9415021918091302130321095a832a8509882a58295a285a9439043905292a1a251502121a095a893a88295a94392a14381a25121a095a893a8)) = box17503_10_gram1285_run8 := by decide +kernel

private def box17503_10_gram1285_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1285_run8.bind (run row17503Orientation.signs 8 0x84208410421082a9409882a5905292a142a1a2514251a9415021918091302130321095a832a8509882a58295a285a9439043905292a1a251502121a095a893a8))).map Grid.toRows)
private def box17503_10_gram1285_run16 : Option (Grid 11) := box17503_10_gram1285_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1285_run16_eq : (box17503_10_gram1285_run8.bind (run row17503Orientation.signs 8 0x84208410421082a9409882a5905292a142a1a2514251a9415021918091302130321095a832a8509882a58295a285a9439043905292a1a251502121a095a893a8)) = box17503_10_gram1285_run16 := by decide +kernel

private def box17503_10_gram1285_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1285_run16.bind (run row17503Orientation.signs 8 0x84208410421082a9409882a5905292a142a1a2514251a9415021918091302130321095a832a8509882a58295a285a943))).map Grid.toRows)
private def box17503_10_gram1285_run24 : Option (Grid 11) := box17503_10_gram1285_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1285_run24_eq : (box17503_10_gram1285_run16.bind (run row17503Orientation.signs 8 0x84208410421082a9409882a5905292a142a1a2514251a9415021918091302130321095a832a8509882a58295a285a943)) = box17503_10_gram1285_run24 := by decide +kernel

private def box17503_10_gram1285_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1285_run24.bind (run row17503Orientation.signs 8 0x84208410421082a9409882a5905292a142a1a2514251a9415021918091302130))).map Grid.toRows)
private def box17503_10_gram1285_run32 : Option (Grid 11) := box17503_10_gram1285_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1285_run32_eq : (box17503_10_gram1285_run24.bind (run row17503Orientation.signs 8 0x84208410421082a9409882a5905292a142a1a2514251a9415021918091302130)) = box17503_10_gram1285_run32 := by decide +kernel

private def box17503_10_gram1285_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1285_run32.bind (run row17503Orientation.signs 8 0x84208410421082a9409882a5905292a1))).map Grid.toRows)
private def box17503_10_gram1285_run40 : Option (Grid 11) := box17503_10_gram1285_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1285_run40_eq : (box17503_10_gram1285_run32.bind (run row17503Orientation.signs 8 0x84208410421082a9409882a5905292a1)) = box17503_10_gram1285_run40 := by decide +kernel

private theorem box17503_10_gram1285_run : box17503_10_gram1284_left.bind (run row17503Orientation.signs 48 0x84208410421082a9409882a5905292a142a1a2514251a9415021918091302130321095a832a8509882a58295a285a9439043905292a1a251502121a095a893a88295a94392a14381a25121a095a893a891a851a850a8a94384a140a1a381a081) = box17503_10_gram1285_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x84208410421082a9409882a5905292a142a1a2514251a9415021918091302130321095a832a8509882a58295a285a9439043905292a1a251502121a095a893a88295a94392a14381a25121a095a893a891a851a850a8a94384a140a1a381a081 box17503_10_gram1285_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x84208410421082a9409882a5905292a142a1a2514251a9415021918091302130321095a832a8509882a58295a285a9439043905292a1a251502121a095a893a88295a94392a14381a25121a095a893a8 box17503_10_gram1285_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x84208410421082a9409882a5905292a142a1a2514251a9415021918091302130321095a832a8509882a58295a285a9439043905292a1a251502121a095a893a8 box17503_10_gram1285_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x84208410421082a9409882a5905292a142a1a2514251a9415021918091302130321095a832a8509882a58295a285a943 box17503_10_gram1285_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x84208410421082a9409882a5905292a142a1a2514251a9415021918091302130 box17503_10_gram1285_run32_eq (box17503_10_gram1285_run40_eq)))))

def box17503_10_gram1285 : Tree 11 := .close 48 0x84208410421082a9409882a5905292a142a1a2514251a9415021918091302130321095a832a8509882a58295a285a9439043905292a1a251502121a095a893a88295a94392a14381a25121a095a893a891a851a850a8a94384a140a1a381a081
private theorem box17503_10_gram1285_checked : box17503_10_gram1285.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1284_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1285_run (by decide +kernel)

private def box17503_10_gram1286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1284_right.bind (run row17503Orientation.signs 8 0x934242a1a25132902130321032a993a8a2984298927682a582959285a9439043905292a14381a25172514251502182a021a097a895a893a851a850a887a3a94384a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_10_gram1286_run0 : Option (Grid 11) := box17503_10_gram1286_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1286_run0_eq : (box17503_10_gram1284_right.bind (run row17503Orientation.signs 8 0x934242a1a25132902130321032a993a8a2984298927682a582959285a9439043905292a14381a25172514251502182a021a097a895a893a851a850a887a3a94384a140a1a381a081a25121a0)) = box17503_10_gram1286_run0 := by decide +kernel

private def box17503_10_gram1286_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1286_run0.bind (run row17503Orientation.signs 8 0x934242a1a25132902130321032a993a8a2984298927682a582959285a9439043905292a14381a25172514251502182a021a097a895a893a851a850a8))).map Grid.toRows)
private def box17503_10_gram1286_run8 : Option (Grid 11) := box17503_10_gram1286_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1286_run8_eq : (box17503_10_gram1286_run0.bind (run row17503Orientation.signs 8 0x934242a1a25132902130321032a993a8a2984298927682a582959285a9439043905292a14381a25172514251502182a021a097a895a893a851a850a8)) = box17503_10_gram1286_run8 := by decide +kernel

private def box17503_10_gram1286_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1286_run8.bind (run row17503Orientation.signs 8 0x934242a1a25132902130321032a993a8a2984298927682a582959285a9439043905292a14381a25172514251))).map Grid.toRows)
private def box17503_10_gram1286_run16 : Option (Grid 11) := box17503_10_gram1286_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1286_run16_eq : (box17503_10_gram1286_run8.bind (run row17503Orientation.signs 8 0x934242a1a25132902130321032a993a8a2984298927682a582959285a9439043905292a14381a25172514251)) = box17503_10_gram1286_run16 := by decide +kernel

private def box17503_10_gram1286_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1286_run16.bind (run row17503Orientation.signs 8 0x934242a1a25132902130321032a993a8a2984298927682a582959285))).map Grid.toRows)
private def box17503_10_gram1286_run24 : Option (Grid 11) := box17503_10_gram1286_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1286_run24_eq : (box17503_10_gram1286_run16.bind (run row17503Orientation.signs 8 0x934242a1a25132902130321032a993a8a2984298927682a582959285)) = box17503_10_gram1286_run24 := by decide +kernel

private def box17503_10_gram1286_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1286_run24.bind (run row17503Orientation.signs 6 0x934242a1a251329021303210))).map Grid.toRows)
private def box17503_10_gram1286_run32 : Option (Grid 11) := box17503_10_gram1286_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1286_run32_eq : (box17503_10_gram1286_run24.bind (run row17503Orientation.signs 6 0x934242a1a251329021303210)) = box17503_10_gram1286_run32 := by decide +kernel

private theorem box17503_10_gram1286_run : box17503_10_gram1284_right.bind (run row17503Orientation.signs 38 0x934242a1a25132902130321032a993a8a2984298927682a582959285a9439043905292a14381a25172514251502182a021a097a895a893a851a850a887a3a94384a140a1a381a081a25121a0) = box17503_10_gram1286_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x934242a1a25132902130321032a993a8a2984298927682a582959285a9439043905292a14381a25172514251502182a021a097a895a893a851a850a887a3a94384a140a1a381a081a25121a0 box17503_10_gram1286_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x934242a1a25132902130321032a993a8a2984298927682a582959285a9439043905292a14381a25172514251502182a021a097a895a893a851a850a8 box17503_10_gram1286_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x934242a1a25132902130321032a993a8a2984298927682a582959285a9439043905292a14381a25172514251 box17503_10_gram1286_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x934242a1a25132902130321032a993a8a2984298927682a582959285 box17503_10_gram1286_run24_eq (box17503_10_gram1286_run32_eq))))

def box17503_10_gram1286 : Tree 11 := .close 38 0x934242a1a25132902130321032a993a8a2984298927682a582959285a9439043905292a14381a25172514251502182a021a097a895a893a851a850a887a3a94384a140a1a381a081a25121a0
private theorem box17503_10_gram1286_checked : box17503_10_gram1286.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1284_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1286_run (by decide +kernel)

def box17503_10_gram1284 : Tree 11 := .split 16 0xa25121a093a8a943a25121a093a875a14381a25151a891a484a1a381a081a941 8 10 (-67430349749406) box17503_10_gram1285 box17503_10_gram1286
private theorem box17503_10_gram1284_checked : box17503_10_gram1284.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1282_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1284_run box17503_10_gram1284_left_eq box17503_10_gram1284_right_eq box17503_10_gram1285_checked box17503_10_gram1286_checked

def box17503_10_gram1282 : Tree 11 := .split 15 0x215050a8954354a193814381a081903153a891a851a8a083a38193818031 1 10 (117531644952031) box17503_10_gram1283 box17503_10_gram1284
private theorem box17503_10_gram1282_checked : box17503_10_gram1282.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1278_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1282_run box17503_10_gram1282_left_eq box17503_10_gram1282_right_eq box17503_10_gram1283_checked box17503_10_gram1284_checked

def box17503_10_gram1278 : Tree 11 := .split 1 0x91a8 1 8 (186794272551659) box17503_10_gram1279 box17503_10_gram1282
private theorem box17503_10_gram1278_checked : box17503_10_gram1278.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1277_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1278_run box17503_10_gram1278_left_eq box17503_10_gram1278_right_eq box17503_10_gram1279_checked box17503_10_gram1282_checked

private def box17503_10_gram1287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1277_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_10_gram1287_run0 : Option (Grid 11) := box17503_10_gram1287_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1287_run0_eq : (box17503_10_gram1277_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_10_gram1287_run0 := by decide +kernel

private theorem box17503_10_gram1287_run : box17503_10_gram1277_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_10_gram1287_run0 :=
  box17503_10_gram1287_run0_eq

private def box17503_10_gram1287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1287_run0 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram1287_left : Option (Grid 11) := box17503_10_gram1287_leftRows.map Grid.ofRows
private theorem box17503_10_gram1287_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1287_run0 0 0 1 8 (186794272551659) false = box17503_10_gram1287_left := by decide +kernel

private def box17503_10_gram1287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1287_run0 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram1287_right : Option (Grid 11) := box17503_10_gram1287_rightRows.map Grid.ofRows
private theorem box17503_10_gram1287_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1287_run0 0 0 1 8 (186794272551659) true = box17503_10_gram1287_right := by decide +kernel

private def box17503_10_gram1288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1287_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928591a49543976297a14381725182a021a08490a980a94093a840989052a9417296a28592859183954382a093a8a285a94182a0a285918382a093a8908475a154a1938143814081a251a9419031215053a851a850a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_10_gram1288_run0 : Option (Grid 11) := box17503_10_gram1288_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1288_run0_eq : (box17503_10_gram1287_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928591a49543976297a14381725182a021a08490a980a94093a840989052a9417296a28592859183954382a093a8a285a94182a0a285918382a093a8908475a154a1938143814081a251a9419031215053a851a850a89184918384a1a3819381a0818031)) = box17503_10_gram1288_run0 := by decide +kernel

private def box17503_10_gram1288_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1288_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928591a49543976297a14381725182a021a08490a980a94093a840989052a9417296a28592859183954382a093a8a285a94182a0a285918382a093a8908475a154a1938143814081a251a9419031215053a851a8))).map Grid.toRows)
private def box17503_10_gram1288_run8 : Option (Grid 11) := box17503_10_gram1288_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1288_run8_eq : (box17503_10_gram1288_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928591a49543976297a14381725182a021a08490a980a94093a840989052a9417296a28592859183954382a093a8a285a94182a0a285918382a093a8908475a154a1938143814081a251a9419031215053a851a8)) = box17503_10_gram1288_run8 := by decide +kernel

private def box17503_10_gram1288_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1288_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928591a49543976297a14381725182a021a08490a980a94093a840989052a9417296a28592859183954382a093a8a285a94182a0a285918382a093a8908475a154a19381))).map Grid.toRows)
private def box17503_10_gram1288_run16 : Option (Grid 11) := box17503_10_gram1288_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1288_run16_eq : (box17503_10_gram1288_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928591a49543976297a14381725182a021a08490a980a94093a840989052a9417296a28592859183954382a093a8a285a94182a0a285918382a093a8908475a154a19381)) = box17503_10_gram1288_run16 := by decide +kernel

private def box17503_10_gram1288_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1288_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928591a49543976297a14381725182a021a08490a980a94093a840989052a9417296a28592859183954382a093a8a285a94182a0))).map Grid.toRows)
private def box17503_10_gram1288_run24 : Option (Grid 11) := box17503_10_gram1288_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1288_run24_eq : (box17503_10_gram1288_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928591a49543976297a14381725182a021a08490a980a94093a840989052a9417296a28592859183954382a093a8a285a94182a0)) = box17503_10_gram1288_run24 := by decide +kernel

private def box17503_10_gram1288_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1288_run24.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928591a49543976297a14381725182a021a08490a980a94093a840989052a9417296a285))).map Grid.toRows)
private def box17503_10_gram1288_run32 : Option (Grid 11) := box17503_10_gram1288_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1288_run32_eq : (box17503_10_gram1288_run24.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928591a49543976297a14381725182a021a08490a980a94093a840989052a9417296a285)) = box17503_10_gram1288_run32 := by decide +kernel

private def box17503_10_gram1288_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1288_run32.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928591a49543976297a14381725182a021a08490))).map Grid.toRows)
private def box17503_10_gram1288_run40 : Option (Grid 11) := box17503_10_gram1288_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1288_run40_eq : (box17503_10_gram1288_run32.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928591a49543976297a14381725182a021a08490)) = box17503_10_gram1288_run40 := by decide +kernel

private def box17503_10_gram1288_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1288_run40.bind (run row17503Orientation.signs 7 0x21a7219772969276a285928591a4))).map Grid.toRows)
private def box17503_10_gram1288_run48 : Option (Grid 11) := box17503_10_gram1288_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1288_run48_eq : (box17503_10_gram1288_run40.bind (run row17503Orientation.signs 7 0x21a7219772969276a285928591a4)) = box17503_10_gram1288_run48 := by decide +kernel

private theorem box17503_10_gram1288_run : box17503_10_gram1287_left.bind (run row17503Orientation.signs 55 0x21a7219772969276a285928591a49543976297a14381725182a021a08490a980a94093a840989052a9417296a28592859183954382a093a8a285a94182a0a285918382a093a8908475a154a1938143814081a251a9419031215053a851a850a89184918384a1a3819381a0818031) = box17503_10_gram1288_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x21a7219772969276a285928591a49543976297a14381725182a021a08490a980a94093a840989052a9417296a28592859183954382a093a8a285a94182a0a285918382a093a8908475a154a1938143814081a251a9419031215053a851a850a89184918384a1a3819381a0818031 box17503_10_gram1288_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x21a7219772969276a285928591a49543976297a14381725182a021a08490a980a94093a840989052a9417296a28592859183954382a093a8a285a94182a0a285918382a093a8908475a154a1938143814081a251a9419031215053a851a8 box17503_10_gram1288_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x21a7219772969276a285928591a49543976297a14381725182a021a08490a980a94093a840989052a9417296a28592859183954382a093a8a285a94182a0a285918382a093a8908475a154a19381 box17503_10_gram1288_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x21a7219772969276a285928591a49543976297a14381725182a021a08490a980a94093a840989052a9417296a28592859183954382a093a8a285a94182a0 box17503_10_gram1288_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x21a7219772969276a285928591a49543976297a14381725182a021a08490a980a94093a840989052a9417296a285 box17503_10_gram1288_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x21a7219772969276a285928591a49543976297a14381725182a021a08490 box17503_10_gram1288_run40_eq (box17503_10_gram1288_run48_eq))))))

def box17503_10_gram1288 : Tree 11 := .close 55 0x21a7219772969276a285928591a49543976297a14381725182a021a08490a980a94093a840989052a9417296a28592859183954382a093a8a285a94182a0a285918382a093a8908475a154a1938143814081a251a9419031215053a851a850a89184918384a1a3819381a0818031
private theorem box17503_10_gram1288_checked : box17503_10_gram1288.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1287_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1288_run (by decide +kernel)

private def box17503_10_gram1289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1287_right.bind (run row17503Orientation.signs 8 0x918393a8a94393a887a575a193814381a251a941215091a851a850a890a484a140a1a381a0818031))).map Grid.toRows)
private def box17503_10_gram1289_run0 : Option (Grid 11) := box17503_10_gram1289_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1289_run0_eq : (box17503_10_gram1287_right.bind (run row17503Orientation.signs 8 0x918393a8a94393a887a575a193814381a251a941215091a851a850a890a484a140a1a381a0818031)) = box17503_10_gram1289_run0 := by decide +kernel

private def box17503_10_gram1289_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1289_run0.bind (run row17503Orientation.signs 8 0x918393a8a94393a887a575a193814381a251a941215091a8))).map Grid.toRows)
private def box17503_10_gram1289_run8 : Option (Grid 11) := box17503_10_gram1289_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1289_run8_eq : (box17503_10_gram1289_run0.bind (run row17503Orientation.signs 8 0x918393a8a94393a887a575a193814381a251a941215091a8)) = box17503_10_gram1289_run8 := by decide +kernel

private def box17503_10_gram1289_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1289_run8.bind (run row17503Orientation.signs 4 0x918393a8a94393a8))).map Grid.toRows)
private def box17503_10_gram1289_run16 : Option (Grid 11) := box17503_10_gram1289_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1289_run16_eq : (box17503_10_gram1289_run8.bind (run row17503Orientation.signs 4 0x918393a8a94393a8)) = box17503_10_gram1289_run16 := by decide +kernel

private theorem box17503_10_gram1289_run : box17503_10_gram1287_right.bind (run row17503Orientation.signs 20 0x918393a8a94393a887a575a193814381a251a941215091a851a850a890a484a140a1a381a0818031) = box17503_10_gram1289_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x918393a8a94393a887a575a193814381a251a941215091a851a850a890a484a140a1a381a0818031 box17503_10_gram1289_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x918393a8a94393a887a575a193814381a251a941215091a8 box17503_10_gram1289_run8_eq (box17503_10_gram1289_run16_eq))

private def box17503_10_gram1289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1289_run16 0 0 1 10 (117531644952031) false).map Grid.toRows)
private def box17503_10_gram1289_left : Option (Grid 11) := box17503_10_gram1289_leftRows.map Grid.ofRows
private theorem box17503_10_gram1289_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1289_run16 0 0 1 10 (117531644952031) false = box17503_10_gram1289_left := by decide +kernel

private def box17503_10_gram1289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1289_run16 0 0 1 10 (117531644952031) true).map Grid.toRows)
private def box17503_10_gram1289_right : Option (Grid 11) := box17503_10_gram1289_rightRows.map Grid.ofRows
private theorem box17503_10_gram1289_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1289_run16 0 0 1 10 (117531644952031) true = box17503_10_gram1289_right := by decide +kernel

private def box17503_10_gram1290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1289_left.bind (run row17503Orientation.signs 8 0x907370929762905292a190a1a271a2517251a941a04121a021a995a893a8409872969276a285928591839543905292a1a2517251a94182a021a097a895a893a89276a2859183954397a175a154a143817251a94182a021a093a853a851a850a8918487a175a184a1a381a081a251a941))).map Grid.toRows)
private def box17503_10_gram1290_run0 : Option (Grid 11) := box17503_10_gram1290_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1290_run0_eq : (box17503_10_gram1289_left.bind (run row17503Orientation.signs 8 0x907370929762905292a190a1a271a2517251a941a04121a021a995a893a8409872969276a285928591839543905292a1a2517251a94182a021a097a895a893a89276a2859183954397a175a154a143817251a94182a021a093a853a851a850a8918487a175a184a1a381a081a251a941)) = box17503_10_gram1290_run0 := by decide +kernel

private def box17503_10_gram1290_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1290_run0.bind (run row17503Orientation.signs 8 0x907370929762905292a190a1a271a2517251a941a04121a021a995a893a8409872969276a285928591839543905292a1a2517251a94182a021a097a895a893a89276a2859183954397a175a154a143817251a94182a021a093a853a851a850a8))).map Grid.toRows)
private def box17503_10_gram1290_run8 : Option (Grid 11) := box17503_10_gram1290_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1290_run8_eq : (box17503_10_gram1290_run0.bind (run row17503Orientation.signs 8 0x907370929762905292a190a1a271a2517251a941a04121a021a995a893a8409872969276a285928591839543905292a1a2517251a94182a021a097a895a893a89276a2859183954397a175a154a143817251a94182a021a093a853a851a850a8)) = box17503_10_gram1290_run8 := by decide +kernel

private def box17503_10_gram1290_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1290_run8.bind (run row17503Orientation.signs 8 0x907370929762905292a190a1a271a2517251a941a04121a021a995a893a8409872969276a285928591839543905292a1a2517251a94182a021a097a895a893a89276a2859183954397a175a154a14381))).map Grid.toRows)
private def box17503_10_gram1290_run16 : Option (Grid 11) := box17503_10_gram1290_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1290_run16_eq : (box17503_10_gram1290_run8.bind (run row17503Orientation.signs 8 0x907370929762905292a190a1a271a2517251a941a04121a021a995a893a8409872969276a285928591839543905292a1a2517251a94182a021a097a895a893a89276a2859183954397a175a154a14381)) = box17503_10_gram1290_run16 := by decide +kernel

private def box17503_10_gram1290_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1290_run16.bind (run row17503Orientation.signs 8 0x907370929762905292a190a1a271a2517251a941a04121a021a995a893a8409872969276a285928591839543905292a1a2517251a94182a021a097a895a893a8))).map Grid.toRows)
private def box17503_10_gram1290_run24 : Option (Grid 11) := box17503_10_gram1290_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1290_run24_eq : (box17503_10_gram1290_run16.bind (run row17503Orientation.signs 8 0x907370929762905292a190a1a271a2517251a941a04121a021a995a893a8409872969276a285928591839543905292a1a2517251a94182a021a097a895a893a8)) = box17503_10_gram1290_run24 := by decide +kernel

private def box17503_10_gram1290_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1290_run24.bind (run row17503Orientation.signs 8 0x907370929762905292a190a1a271a2517251a941a04121a021a995a893a8409872969276a285928591839543905292a1))).map Grid.toRows)
private def box17503_10_gram1290_run32 : Option (Grid 11) := box17503_10_gram1290_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1290_run32_eq : (box17503_10_gram1290_run24.bind (run row17503Orientation.signs 8 0x907370929762905292a190a1a271a2517251a941a04121a021a995a893a8409872969276a285928591839543905292a1)) = box17503_10_gram1290_run32 := by decide +kernel

private def box17503_10_gram1290_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1290_run32.bind (run row17503Orientation.signs 8 0x907370929762905292a190a1a271a2517251a941a04121a021a995a893a84098))).map Grid.toRows)
private def box17503_10_gram1290_run40 : Option (Grid 11) := box17503_10_gram1290_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1290_run40_eq : (box17503_10_gram1290_run32.bind (run row17503Orientation.signs 8 0x907370929762905292a190a1a271a2517251a941a04121a021a995a893a84098)) = box17503_10_gram1290_run40 := by decide +kernel

private def box17503_10_gram1290_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1290_run40.bind (run row17503Orientation.signs 8 0x907370929762905292a190a1a271a251))).map Grid.toRows)
private def box17503_10_gram1290_run48 : Option (Grid 11) := box17503_10_gram1290_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1290_run48_eq : (box17503_10_gram1290_run40.bind (run row17503Orientation.signs 8 0x907370929762905292a190a1a271a251)) = box17503_10_gram1290_run48 := by decide +kernel

private theorem box17503_10_gram1290_run : box17503_10_gram1289_left.bind (run row17503Orientation.signs 56 0x907370929762905292a190a1a271a2517251a941a04121a021a995a893a8409872969276a285928591839543905292a1a2517251a94182a021a097a895a893a89276a2859183954397a175a154a143817251a94182a021a093a853a851a850a8918487a175a184a1a381a081a251a941) = box17503_10_gram1290_run48 :=
  run_from_eq row17503Orientation.signs 8 48 0x907370929762905292a190a1a271a2517251a941a04121a021a995a893a8409872969276a285928591839543905292a1a2517251a94182a021a097a895a893a89276a2859183954397a175a154a143817251a94182a021a093a853a851a850a8918487a175a184a1a381a081a251a941 box17503_10_gram1290_run0_eq (run_from_eq row17503Orientation.signs 8 40 0x907370929762905292a190a1a271a2517251a941a04121a021a995a893a8409872969276a285928591839543905292a1a2517251a94182a021a097a895a893a89276a2859183954397a175a154a143817251a94182a021a093a853a851a850a8 box17503_10_gram1290_run8_eq (run_from_eq row17503Orientation.signs 8 32 0x907370929762905292a190a1a271a2517251a941a04121a021a995a893a8409872969276a285928591839543905292a1a2517251a94182a021a097a895a893a89276a2859183954397a175a154a14381 box17503_10_gram1290_run16_eq (run_from_eq row17503Orientation.signs 8 24 0x907370929762905292a190a1a271a2517251a941a04121a021a995a893a8409872969276a285928591839543905292a1a2517251a94182a021a097a895a893a8 box17503_10_gram1290_run24_eq (run_from_eq row17503Orientation.signs 8 16 0x907370929762905292a190a1a271a2517251a941a04121a021a995a893a8409872969276a285928591839543905292a1 box17503_10_gram1290_run32_eq (run_from_eq row17503Orientation.signs 8 8 0x907370929762905292a190a1a271a2517251a941a04121a021a995a893a84098 box17503_10_gram1290_run40_eq (box17503_10_gram1290_run48_eq))))))

def box17503_10_gram1290 : Tree 11 := .close 56 0x907370929762905292a190a1a271a2517251a941a04121a021a995a893a8409872969276a285928591839543905292a1a2517251a94182a021a097a895a893a89276a2859183954397a175a154a143817251a94182a021a093a853a851a850a8918487a175a184a1a381a081a251a941
private theorem box17503_10_gram1290_checked : box17503_10_gram1290.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1289_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1290_run (by decide +kernel)

private def box17503_10_gram1291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1289_right.bind (run row17503Orientation.signs 8 0x9052504292a190a150a1a271a251a941a041a98091402140913042984098729692768295928590527251425182a021a09276a2859285725182a021a097a895a8a9439043a25121a093a8a9439543504397a175a154a14381a25121a093a853a851a890a850a8918487a184a140a1a381a081a941))).map Grid.toRows)
private def box17503_10_gram1291_run0 : Option (Grid 11) := box17503_10_gram1291_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1291_run0_eq : (box17503_10_gram1289_right.bind (run row17503Orientation.signs 8 0x9052504292a190a150a1a271a251a941a041a98091402140913042984098729692768295928590527251425182a021a09276a2859285725182a021a097a895a8a9439043a25121a093a8a9439543504397a175a154a14381a25121a093a853a851a890a850a8918487a184a140a1a381a081a941)) = box17503_10_gram1291_run0 := by decide +kernel

private def box17503_10_gram1291_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1291_run0.bind (run row17503Orientation.signs 8 0x9052504292a190a150a1a271a251a941a041a98091402140913042984098729692768295928590527251425182a021a09276a2859285725182a021a097a895a8a9439043a25121a093a8a9439543504397a175a154a14381a25121a093a853a851a890a8))).map Grid.toRows)
private def box17503_10_gram1291_run8 : Option (Grid 11) := box17503_10_gram1291_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1291_run8_eq : (box17503_10_gram1291_run0.bind (run row17503Orientation.signs 8 0x9052504292a190a150a1a271a251a941a041a98091402140913042984098729692768295928590527251425182a021a09276a2859285725182a021a097a895a8a9439043a25121a093a8a9439543504397a175a154a14381a25121a093a853a851a890a8)) = box17503_10_gram1291_run8 := by decide +kernel

private def box17503_10_gram1291_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1291_run8.bind (run row17503Orientation.signs 8 0x9052504292a190a150a1a271a251a941a041a98091402140913042984098729692768295928590527251425182a021a09276a2859285725182a021a097a895a8a9439043a25121a093a8a9439543504397a175a1))).map Grid.toRows)
private def box17503_10_gram1291_run16 : Option (Grid 11) := box17503_10_gram1291_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1291_run16_eq : (box17503_10_gram1291_run8.bind (run row17503Orientation.signs 8 0x9052504292a190a150a1a271a251a941a041a98091402140913042984098729692768295928590527251425182a021a09276a2859285725182a021a097a895a8a9439043a25121a093a8a9439543504397a175a1)) = box17503_10_gram1291_run16 := by decide +kernel

private def box17503_10_gram1291_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1291_run16.bind (run row17503Orientation.signs 8 0x9052504292a190a150a1a271a251a941a041a98091402140913042984098729692768295928590527251425182a021a09276a2859285725182a021a097a895a8a9439043))).map Grid.toRows)
private def box17503_10_gram1291_run24 : Option (Grid 11) := box17503_10_gram1291_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1291_run24_eq : (box17503_10_gram1291_run16.bind (run row17503Orientation.signs 8 0x9052504292a190a150a1a271a251a941a041a98091402140913042984098729692768295928590527251425182a021a09276a2859285725182a021a097a895a8a9439043)) = box17503_10_gram1291_run24 := by decide +kernel

private def box17503_10_gram1291_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1291_run24.bind (run row17503Orientation.signs 8 0x9052504292a190a150a1a271a251a941a041a98091402140913042984098729692768295928590527251425182a021a09276a285))).map Grid.toRows)
private def box17503_10_gram1291_run32 : Option (Grid 11) := box17503_10_gram1291_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1291_run32_eq : (box17503_10_gram1291_run24.bind (run row17503Orientation.signs 8 0x9052504292a190a150a1a271a251a941a041a98091402140913042984098729692768295928590527251425182a021a09276a285)) = box17503_10_gram1291_run32 := by decide +kernel

private def box17503_10_gram1291_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1291_run32.bind (run row17503Orientation.signs 8 0x9052504292a190a150a1a271a251a941a041a98091402140913042984098729692768295))).map Grid.toRows)
private def box17503_10_gram1291_run40 : Option (Grid 11) := box17503_10_gram1291_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1291_run40_eq : (box17503_10_gram1291_run32.bind (run row17503Orientation.signs 8 0x9052504292a190a150a1a271a251a941a041a98091402140913042984098729692768295)) = box17503_10_gram1291_run40 := by decide +kernel

private def box17503_10_gram1291_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1291_run40.bind (run row17503Orientation.signs 8 0x9052504292a190a150a1a271a251a941a041a980))).map Grid.toRows)
private def box17503_10_gram1291_run48 : Option (Grid 11) := box17503_10_gram1291_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1291_run48_eq : (box17503_10_gram1291_run40.bind (run row17503Orientation.signs 8 0x9052504292a190a150a1a271a251a941a041a980)) = box17503_10_gram1291_run48 := by decide +kernel

private def box17503_10_gram1291_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1291_run48.bind (run row17503Orientation.signs 2 0x90525042))).map Grid.toRows)
private def box17503_10_gram1291_run56 : Option (Grid 11) := box17503_10_gram1291_run56Rows.map Grid.ofRows
private theorem box17503_10_gram1291_run56_eq : (box17503_10_gram1291_run48.bind (run row17503Orientation.signs 2 0x90525042)) = box17503_10_gram1291_run56 := by decide +kernel

private theorem box17503_10_gram1291_run : box17503_10_gram1289_right.bind (run row17503Orientation.signs 58 0x9052504292a190a150a1a271a251a941a041a98091402140913042984098729692768295928590527251425182a021a09276a2859285725182a021a097a895a8a9439043a25121a093a8a9439543504397a175a154a14381a25121a093a853a851a890a850a8918487a184a140a1a381a081a941) = box17503_10_gram1291_run56 :=
  run_from_eq row17503Orientation.signs 8 50 0x9052504292a190a150a1a271a251a941a041a98091402140913042984098729692768295928590527251425182a021a09276a2859285725182a021a097a895a8a9439043a25121a093a8a9439543504397a175a154a14381a25121a093a853a851a890a850a8918487a184a140a1a381a081a941 box17503_10_gram1291_run0_eq (run_from_eq row17503Orientation.signs 8 42 0x9052504292a190a150a1a271a251a941a041a98091402140913042984098729692768295928590527251425182a021a09276a2859285725182a021a097a895a8a9439043a25121a093a8a9439543504397a175a154a14381a25121a093a853a851a890a8 box17503_10_gram1291_run8_eq (run_from_eq row17503Orientation.signs 8 34 0x9052504292a190a150a1a271a251a941a041a98091402140913042984098729692768295928590527251425182a021a09276a2859285725182a021a097a895a8a9439043a25121a093a8a9439543504397a175a1 box17503_10_gram1291_run16_eq (run_from_eq row17503Orientation.signs 8 26 0x9052504292a190a150a1a271a251a941a041a98091402140913042984098729692768295928590527251425182a021a09276a2859285725182a021a097a895a8a9439043 box17503_10_gram1291_run24_eq (run_from_eq row17503Orientation.signs 8 18 0x9052504292a190a150a1a271a251a941a041a98091402140913042984098729692768295928590527251425182a021a09276a285 box17503_10_gram1291_run32_eq (run_from_eq row17503Orientation.signs 8 10 0x9052504292a190a150a1a271a251a941a041a98091402140913042984098729692768295 box17503_10_gram1291_run40_eq (run_from_eq row17503Orientation.signs 8 2 0x9052504292a190a150a1a271a251a941a041a980 box17503_10_gram1291_run48_eq (box17503_10_gram1291_run56_eq)))))))

def box17503_10_gram1291 : Tree 11 := .close 58 0x9052504292a190a150a1a271a251a941a041a98091402140913042984098729692768295928590527251425182a021a09276a2859285725182a021a097a895a8a9439043a25121a093a8a9439543504397a175a154a14381a25121a093a853a851a890a850a8918487a184a140a1a381a081a941
private theorem box17503_10_gram1291_checked : box17503_10_gram1291.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1289_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1291_run (by decide +kernel)

def box17503_10_gram1289 : Tree 11 := .split 20 0x918393a8a94393a887a575a193814381a251a941215091a851a850a890a484a140a1a381a0818031 1 10 (117531644952031) box17503_10_gram1290 box17503_10_gram1291
private theorem box17503_10_gram1289_checked : box17503_10_gram1289.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1287_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1289_run box17503_10_gram1289_left_eq box17503_10_gram1289_right_eq box17503_10_gram1290_checked box17503_10_gram1291_checked

def box17503_10_gram1287 : Tree 11 := .split 1 0x91a8 1 8 (186794272551659) box17503_10_gram1288 box17503_10_gram1289
private theorem box17503_10_gram1287_checked : box17503_10_gram1287.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1277_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1287_run box17503_10_gram1287_left_eq box17503_10_gram1287_right_eq box17503_10_gram1288_checked box17503_10_gram1289_checked

def box17503_10_gram1277 : Tree 11 := .split 2 0x91a451a4 8 10 (-61167687849078) box17503_10_gram1278 box17503_10_gram1287
private theorem box17503_10_gram1277_checked : box17503_10_gram1277.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1267_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1277_run box17503_10_gram1277_left_eq box17503_10_gram1277_right_eq box17503_10_gram1278_checked box17503_10_gram1287_checked

def box17503_10_gram1267 : Tree 11 := .split 2 0x91838431 1 10 (111268983051703) box17503_10_gram1268 box17503_10_gram1277
theorem box17503_10_gram1267_checked : box17503_10_gram1267.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1253_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1267_run box17503_10_gram1267_left_eq box17503_10_gram1267_right_eq box17503_10_gram1268_checked box17503_10_gram1277_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
