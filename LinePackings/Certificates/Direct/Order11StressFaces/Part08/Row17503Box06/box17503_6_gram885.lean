module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

/-! # Gram checks for row 17503 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_6_gram885_run : box17503_6_gram857_right.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram857_right :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram857_right

private def box17503_6_gram885_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram857_right 0 0 1 8 (172583114980650) false).map Grid.toRows)
private def box17503_6_gram885_left : Option (Grid 11) := box17503_6_gram885_leftRows.map Grid.ofRows
private theorem box17503_6_gram885_left_eq : splitChild? row17503Orientation.signs box17503_6_gram857_right 0 0 1 8 (172583114980650) false = box17503_6_gram885_left := by decide +kernel

private def box17503_6_gram885_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram857_right 0 0 1 8 (172583114980650) true).map Grid.toRows)
private def box17503_6_gram885_right : Option (Grid 11) := box17503_6_gram885_rightRows.map Grid.ofRows
private theorem box17503_6_gram885_right_eq : splitChild? row17503Orientation.signs box17503_6_gram857_right 0 0 1 8 (172583114980650) true = box17503_6_gram885_right := by decide +kernel

private def box17503_6_gram886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram885_left.bind (run row17503Orientation.signs 4 0xa081a083a3818031))).map Grid.toRows)
private def box17503_6_gram886_run0 : Option (Grid 11) := box17503_6_gram886_run0Rows.map Grid.ofRows
private theorem box17503_6_gram886_run0_eq : (box17503_6_gram885_left.bind (run row17503Orientation.signs 4 0xa081a083a3818031)) = box17503_6_gram886_run0 := by decide +kernel

private theorem box17503_6_gram886_run : box17503_6_gram885_left.bind (run row17503Orientation.signs 4 0xa081a083a3818031) = box17503_6_gram886_run0 :=
  box17503_6_gram886_run0_eq

private def box17503_6_gram886_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram886_run0 0 0 1 10 (108188775249349) false).map Grid.toRows)
private def box17503_6_gram886_left : Option (Grid 11) := box17503_6_gram886_leftRows.map Grid.ofRows
private theorem box17503_6_gram886_left_eq : splitChild? row17503Orientation.signs box17503_6_gram886_run0 0 0 1 10 (108188775249349) false = box17503_6_gram886_left := by decide +kernel

private def box17503_6_gram886_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram886_run0 0 0 1 10 (108188775249349) true).map Grid.toRows)
private def box17503_6_gram886_right : Option (Grid 11) := box17503_6_gram886_rightRows.map Grid.ofRows
private theorem box17503_6_gram886_right_eq : splitChild? row17503Orientation.signs box17503_6_gram886_run0 0 0 1 10 (108188775249349) true = box17503_6_gram886_right := by decide +kernel

private def box17503_6_gram887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram886_left.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a950a89276a2857285a97475a174a19781745182a075a871a85187a087918387a175a154a19381a25151a8918487a384a1a381a081a371))).map Grid.toRows)
private def box17503_6_gram887_run0 : Option (Grid 11) := box17503_6_gram887_run0Rows.map Grid.ofRows
private theorem box17503_6_gram887_run0_eq : (box17503_6_gram886_left.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a950a89276a2857285a97475a174a19781745182a075a871a85187a087918387a175a154a19381a25151a8918487a384a1a381a081a371)) = box17503_6_gram887_run0 := by decide +kernel

private def box17503_6_gram887_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram887_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a950a89276a2857285a97475a174a19781745182a075a871a85187a087918387a175a154a19381))).map Grid.toRows)
private def box17503_6_gram887_run8 : Option (Grid 11) := box17503_6_gram887_run8Rows.map Grid.ofRows
private theorem box17503_6_gram887_run8_eq : (box17503_6_gram887_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a950a89276a2857285a97475a174a19781745182a075a871a85187a087918387a175a154a19381)) = box17503_6_gram887_run8 := by decide +kernel

private def box17503_6_gram887_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram887_run8.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a950a89276a2857285a97475a174a19781745182a075a8))).map Grid.toRows)
private def box17503_6_gram887_run16 : Option (Grid 11) := box17503_6_gram887_run16Rows.map Grid.ofRows
private theorem box17503_6_gram887_run16_eq : (box17503_6_gram887_run8.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a950a89276a2857285a97475a174a19781745182a075a8)) = box17503_6_gram887_run16 := by decide +kernel

private def box17503_6_gram887_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram887_run16.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a950a89276a285))).map Grid.toRows)
private def box17503_6_gram887_run24 : Option (Grid 11) := box17503_6_gram887_run24Rows.map Grid.ofRows
private theorem box17503_6_gram887_run24_eq : (box17503_6_gram887_run16.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a950a89276a285)) = box17503_6_gram887_run24 := by decide +kernel

private theorem box17503_6_gram887_run : box17503_6_gram886_left.bind (run row17503Orientation.signs 32 0xa52121a05120a21021a950a89276a2857285a97475a174a19781745182a075a871a85187a087918387a175a154a19381a25151a8918487a384a1a381a081a371) = box17503_6_gram887_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa52121a05120a21021a950a89276a2857285a97475a174a19781745182a075a871a85187a087918387a175a154a19381a25151a8918487a384a1a381a081a371 box17503_6_gram887_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa52121a05120a21021a950a89276a2857285a97475a174a19781745182a075a871a85187a087918387a175a154a19381 box17503_6_gram887_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa52121a05120a21021a950a89276a2857285a97475a174a19781745182a075a8 box17503_6_gram887_run16_eq (box17503_6_gram887_run24_eq)))

def box17503_6_gram887 : Tree 11 := .close 32 0xa52121a05120a21021a950a89276a2857285a97475a174a19781745182a075a871a85187a087918387a175a154a19381a25151a8918487a384a1a381a081a371
private theorem box17503_6_gram887_checked : box17503_6_gram887.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram886_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram887_run (by decide +kernel)

private def box17503_6_gram888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram886_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a08771a4918387a174a193817451425187a5918375a154a1a25175a851a851a4918487a384a1a381a371))).map Grid.toRows)
private def box17503_6_gram888_run0 : Option (Grid 11) := box17503_6_gram888_run0Rows.map Grid.ofRows
private theorem box17503_6_gram888_run0_eq : (box17503_6_gram886_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a08771a4918387a174a193817451425187a5918375a154a1a25175a851a851a4918487a384a1a381a371)) = box17503_6_gram888_run0 := by decide +kernel

private def box17503_6_gram888_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram888_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a08771a4918387a174a193817451425187a5918375a154a1a251))).map Grid.toRows)
private def box17503_6_gram888_run8 : Option (Grid 11) := box17503_6_gram888_run8Rows.map Grid.ofRows
private theorem box17503_6_gram888_run8_eq : (box17503_6_gram888_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a08771a4918387a174a193817451425187a5918375a154a1a251)) = box17503_6_gram888_run8 := by decide +kernel

private def box17503_6_gram888_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram888_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a08771a4918387a174a1))).map Grid.toRows)
private def box17503_6_gram888_run16 : Option (Grid 11) := box17503_6_gram888_run16Rows.map Grid.ofRows
private theorem box17503_6_gram888_run16_eq : (box17503_6_gram888_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a08771a4918387a174a1)) = box17503_6_gram888_run16 := by decide +kernel

private def box17503_6_gram888_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram888_run16.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_6_gram888_run24 : Option (Grid 11) := box17503_6_gram888_run24Rows.map Grid.ofRows
private theorem box17503_6_gram888_run24_eq : (box17503_6_gram888_run16.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a0a285)) = box17503_6_gram888_run24 := by decide +kernel

private theorem box17503_6_gram888_run : box17503_6_gram886_right.bind (run row17503Orientation.signs 31 0xa28582a0a28582a0a28582a0a28582a0a28582a0a08771a4918387a174a193817451425187a5918375a154a1a25175a851a851a4918487a384a1a381a371) = box17503_6_gram888_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa28582a0a28582a0a28582a0a28582a0a28582a0a08771a4918387a174a193817451425187a5918375a154a1a25175a851a851a4918487a384a1a381a371 box17503_6_gram888_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa28582a0a28582a0a28582a0a28582a0a28582a0a08771a4918387a174a193817451425187a5918375a154a1a251 box17503_6_gram888_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa28582a0a28582a0a28582a0a28582a0a28582a0a08771a4918387a174a1 box17503_6_gram888_run16_eq (box17503_6_gram888_run24_eq)))

private def box17503_6_gram888_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram888_run24 0 0 8 10 (-57309910024797) false).map Grid.toRows)
private def box17503_6_gram888_left : Option (Grid 11) := box17503_6_gram888_leftRows.map Grid.ofRows
private theorem box17503_6_gram888_left_eq : splitChild? row17503Orientation.signs box17503_6_gram888_run24 0 0 8 10 (-57309910024797) false = box17503_6_gram888_left := by decide +kernel

private def box17503_6_gram888_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram888_run24 0 0 8 10 (-57309910024797) true).map Grid.toRows)
private def box17503_6_gram888_right : Option (Grid 11) := box17503_6_gram888_rightRows.map Grid.ofRows
private theorem box17503_6_gram888_right_eq : splitChild? row17503Orientation.signs box17503_6_gram888_run24 0 0 8 10 (-57309910024797) true = box17503_6_gram888_right := by decide +kernel

private def box17503_6_gram889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram888_left.bind (run row17503Orientation.signs 8 0x9183934242a132104298927621a472a1978142989276a28592859183954354a172a197819381438182a021a053a851a8a285918484a1))).map Grid.toRows)
private def box17503_6_gram889_run0 : Option (Grid 11) := box17503_6_gram889_run0Rows.map Grid.ofRows
private theorem box17503_6_gram889_run0_eq : (box17503_6_gram888_left.bind (run row17503Orientation.signs 8 0x9183934242a132104298927621a472a1978142989276a28592859183954354a172a197819381438182a021a053a851a8a285918484a1)) = box17503_6_gram889_run0 := by decide +kernel

private def box17503_6_gram889_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram889_run0.bind (run row17503Orientation.signs 8 0x9183934242a132104298927621a472a1978142989276a28592859183954354a172a197819381))).map Grid.toRows)
private def box17503_6_gram889_run8 : Option (Grid 11) := box17503_6_gram889_run8Rows.map Grid.ofRows
private theorem box17503_6_gram889_run8_eq : (box17503_6_gram889_run0.bind (run row17503Orientation.signs 8 0x9183934242a132104298927621a472a1978142989276a28592859183954354a172a197819381)) = box17503_6_gram889_run8 := by decide +kernel

private def box17503_6_gram889_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram889_run8.bind (run row17503Orientation.signs 8 0x9183934242a132104298927621a472a1978142989276))).map Grid.toRows)
private def box17503_6_gram889_run16 : Option (Grid 11) := box17503_6_gram889_run16Rows.map Grid.ofRows
private theorem box17503_6_gram889_run16_eq : (box17503_6_gram889_run8.bind (run row17503Orientation.signs 8 0x9183934242a132104298927621a472a1978142989276)) = box17503_6_gram889_run16 := by decide +kernel

private def box17503_6_gram889_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram889_run16.bind (run row17503Orientation.signs 3 0x9183934242a1))).map Grid.toRows)
private def box17503_6_gram889_run24 : Option (Grid 11) := box17503_6_gram889_run24Rows.map Grid.ofRows
private theorem box17503_6_gram889_run24_eq : (box17503_6_gram889_run16.bind (run row17503Orientation.signs 3 0x9183934242a1)) = box17503_6_gram889_run24 := by decide +kernel

private theorem box17503_6_gram889_run : box17503_6_gram888_left.bind (run row17503Orientation.signs 27 0x9183934242a132104298927621a472a1978142989276a28592859183954354a172a197819381438182a021a053a851a8a285918484a1) = box17503_6_gram889_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x9183934242a132104298927621a472a1978142989276a28592859183954354a172a197819381438182a021a053a851a8a285918484a1 box17503_6_gram889_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x9183934242a132104298927621a472a1978142989276a28592859183954354a172a197819381 box17503_6_gram889_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x9183934242a132104298927621a472a1978142989276 box17503_6_gram889_run16_eq (box17503_6_gram889_run24_eq)))

def box17503_6_gram889 : Tree 11 := .close 27 0x9183934242a132104298927621a472a1978142989276a28592859183954354a172a197819381438182a021a053a851a8a285918484a1
private theorem box17503_6_gram889_checked : box17503_6_gram889.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram888_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram889_run (by decide +kernel)

private def box17503_6_gram890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram888_right.bind (run row17503Orientation.signs 8 0x542121a05120a21021a950a842989276a2859184a97454a192a197817251a94184a082a021a075a851a8a087a285918487a184a140a1a08182a0))).map Grid.toRows)
private def box17503_6_gram890_run0 : Option (Grid 11) := box17503_6_gram890_run0Rows.map Grid.ofRows
private theorem box17503_6_gram890_run0_eq : (box17503_6_gram888_right.bind (run row17503Orientation.signs 8 0x542121a05120a21021a950a842989276a2859184a97454a192a197817251a94184a082a021a075a851a8a087a285918487a184a140a1a08182a0)) = box17503_6_gram890_run0 := by decide +kernel

private def box17503_6_gram890_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram890_run0.bind (run row17503Orientation.signs 8 0x542121a05120a21021a950a842989276a2859184a97454a192a197817251a94184a082a021a075a851a8))).map Grid.toRows)
private def box17503_6_gram890_run8 : Option (Grid 11) := box17503_6_gram890_run8Rows.map Grid.ofRows
private theorem box17503_6_gram890_run8_eq : (box17503_6_gram890_run0.bind (run row17503Orientation.signs 8 0x542121a05120a21021a950a842989276a2859184a97454a192a197817251a94184a082a021a075a851a8)) = box17503_6_gram890_run8 := by decide +kernel

private def box17503_6_gram890_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram890_run8.bind (run row17503Orientation.signs 8 0x542121a05120a21021a950a842989276a2859184a97454a192a1))).map Grid.toRows)
private def box17503_6_gram890_run16 : Option (Grid 11) := box17503_6_gram890_run16Rows.map Grid.ofRows
private theorem box17503_6_gram890_run16_eq : (box17503_6_gram890_run8.bind (run row17503Orientation.signs 8 0x542121a05120a21021a950a842989276a2859184a97454a192a1)) = box17503_6_gram890_run16 := by decide +kernel

private def box17503_6_gram890_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram890_run16.bind (run row17503Orientation.signs 5 0x542121a05120a21021a9))).map Grid.toRows)
private def box17503_6_gram890_run24 : Option (Grid 11) := box17503_6_gram890_run24Rows.map Grid.ofRows
private theorem box17503_6_gram890_run24_eq : (box17503_6_gram890_run16.bind (run row17503Orientation.signs 5 0x542121a05120a21021a9)) = box17503_6_gram890_run24 := by decide +kernel

private theorem box17503_6_gram890_run : box17503_6_gram888_right.bind (run row17503Orientation.signs 29 0x542121a05120a21021a950a842989276a2859184a97454a192a197817251a94184a082a021a075a851a8a087a285918487a184a140a1a08182a0) = box17503_6_gram890_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x542121a05120a21021a950a842989276a2859184a97454a192a197817251a94184a082a021a075a851a8a087a285918487a184a140a1a08182a0 box17503_6_gram890_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x542121a05120a21021a950a842989276a2859184a97454a192a197817251a94184a082a021a075a851a8 box17503_6_gram890_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x542121a05120a21021a950a842989276a2859184a97454a192a1 box17503_6_gram890_run16_eq (box17503_6_gram890_run24_eq)))

def box17503_6_gram890 : Tree 11 := .close 29 0x542121a05120a21021a950a842989276a2859184a97454a192a197817251a94184a082a021a075a851a8a087a285918487a184a140a1a08182a0
private theorem box17503_6_gram890_checked : box17503_6_gram890.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram888_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram890_run (by decide +kernel)

def box17503_6_gram888 : Tree 11 := .split 31 0xa28582a0a28582a0a28582a0a28582a0a28582a0a08771a4918387a174a193817451425187a5918375a154a1a25175a851a851a4918487a384a1a381a371 8 10 (-57309910024797) box17503_6_gram889 box17503_6_gram890
private theorem box17503_6_gram888_checked : box17503_6_gram888.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram886_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram888_run box17503_6_gram888_left_eq box17503_6_gram888_right_eq box17503_6_gram889_checked box17503_6_gram890_checked

def box17503_6_gram886 : Tree 11 := .split 4 0xa081a083a3818031 1 10 (108188775249349) box17503_6_gram887 box17503_6_gram888
private theorem box17503_6_gram886_checked : box17503_6_gram886.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram885_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram886_run box17503_6_gram886_left_eq box17503_6_gram886_right_eq box17503_6_gram887_checked box17503_6_gram888_checked

private def box17503_6_gram891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram885_right.bind (run row17503Orientation.signs 2 0x91838431))).map Grid.toRows)
private def box17503_6_gram891_run0 : Option (Grid 11) := box17503_6_gram891_run0Rows.map Grid.ofRows
private theorem box17503_6_gram891_run0_eq : (box17503_6_gram885_right.bind (run row17503Orientation.signs 2 0x91838431)) = box17503_6_gram891_run0 := by decide +kernel

private theorem box17503_6_gram891_run : box17503_6_gram885_right.bind (run row17503Orientation.signs 2 0x91838431) = box17503_6_gram891_run0 :=
  box17503_6_gram891_run0_eq

private def box17503_6_gram891_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram891_run0 0 0 1 10 (108188775249349) false).map Grid.toRows)
private def box17503_6_gram891_left : Option (Grid 11) := box17503_6_gram891_leftRows.map Grid.ofRows
private theorem box17503_6_gram891_left_eq : splitChild? row17503Orientation.signs box17503_6_gram891_run0 0 0 1 10 (108188775249349) false = box17503_6_gram891_left := by decide +kernel

private def box17503_6_gram891_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram891_run0 0 0 1 10 (108188775249349) true).map Grid.toRows)
private def box17503_6_gram891_right : Option (Grid 11) := box17503_6_gram891_rightRows.map Grid.ofRows
private theorem box17503_6_gram891_right_eq : splitChild? row17503Orientation.signs box17503_6_gram891_run0 0 0 1 10 (108188775249349) true = box17503_6_gram891_right := by decide +kernel

private def box17503_6_gram892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram891_left.bind (run row17503Orientation.signs 8 0x71a4745187a575a154a151a89183a083a3819381))).map Grid.toRows)
private def box17503_6_gram892_run0 : Option (Grid 11) := box17503_6_gram892_run0Rows.map Grid.ofRows
private theorem box17503_6_gram892_run0_eq : (box17503_6_gram891_left.bind (run row17503Orientation.signs 8 0x71a4745187a575a154a151a89183a083a3819381)) = box17503_6_gram892_run0 := by decide +kernel

private def box17503_6_gram892_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram892_run0.bind (run row17503Orientation.signs 2 0x71a47451))).map Grid.toRows)
private def box17503_6_gram892_run8 : Option (Grid 11) := box17503_6_gram892_run8Rows.map Grid.ofRows
private theorem box17503_6_gram892_run8_eq : (box17503_6_gram892_run0.bind (run row17503Orientation.signs 2 0x71a47451)) = box17503_6_gram892_run8 := by decide +kernel

private theorem box17503_6_gram892_run : box17503_6_gram891_left.bind (run row17503Orientation.signs 10 0x71a4745187a575a154a151a89183a083a3819381) = box17503_6_gram892_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x71a4745187a575a154a151a89183a083a3819381 box17503_6_gram892_run0_eq (box17503_6_gram892_run8_eq)

private def box17503_6_gram892_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram892_run8 0 0 8 10 (-57309910024797) false).map Grid.toRows)
private def box17503_6_gram892_left : Option (Grid 11) := box17503_6_gram892_leftRows.map Grid.ofRows
private theorem box17503_6_gram892_left_eq : splitChild? row17503Orientation.signs box17503_6_gram892_run8 0 0 8 10 (-57309910024797) false = box17503_6_gram892_left := by decide +kernel

private def box17503_6_gram892_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram892_run8 0 0 8 10 (-57309910024797) true).map Grid.toRows)
private def box17503_6_gram892_right : Option (Grid 11) := box17503_6_gram892_rightRows.map Grid.ofRows
private theorem box17503_6_gram892_right_eq : splitChild? row17503Orientation.signs box17503_6_gram892_run8 0 0 8 10 (-57309910024797) true = box17503_6_gram892_right := by decide +kernel

private def box17503_6_gram893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram892_left.bind (run row17503Orientation.signs 2 0xa25151a8))).map Grid.toRows)
private def box17503_6_gram893_run0 : Option (Grid 11) := box17503_6_gram893_run0Rows.map Grid.ofRows
private theorem box17503_6_gram893_run0_eq : (box17503_6_gram892_left.bind (run row17503Orientation.signs 2 0xa25151a8)) = box17503_6_gram893_run0 := by decide +kernel

private theorem box17503_6_gram893_run : box17503_6_gram892_left.bind (run row17503Orientation.signs 2 0xa25151a8) = box17503_6_gram893_run0 :=
  box17503_6_gram893_run0_eq

private def box17503_6_gram893_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram893_run0 0 0 1 8 (184904952186484) false).map Grid.toRows)
private def box17503_6_gram893_left : Option (Grid 11) := box17503_6_gram893_leftRows.map Grid.ofRows
private theorem box17503_6_gram893_left_eq : splitChild? row17503Orientation.signs box17503_6_gram893_run0 0 0 1 8 (184904952186484) false = box17503_6_gram893_left := by decide +kernel

private def box17503_6_gram893_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram893_run0 0 0 1 8 (184904952186484) true).map Grid.toRows)
private def box17503_6_gram893_right : Option (Grid 11) := box17503_6_gram893_rightRows.map Grid.ofRows
private theorem box17503_6_gram893_right_eq : splitChild? row17503Orientation.signs box17503_6_gram893_run0 0 0 1 8 (184904952186484) true = box17503_6_gram893_right := by decide +kernel

private def box17503_6_gram894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram893_left.bind (run row17503Orientation.signs 8 0x21a921a7a28772969276a2859285954397a154a19781938143817251a94182a0215075a853a851a850a89184918387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_6_gram894_run0 : Option (Grid 11) := box17503_6_gram894_run0Rows.map Grid.ofRows
private theorem box17503_6_gram894_run0_eq : (box17503_6_gram893_left.bind (run row17503Orientation.signs 8 0x21a921a7a28772969276a2859285954397a154a19781938143817251a94182a0215075a853a851a850a89184918387a184a1a3819381a0818031)) = box17503_6_gram894_run0 := by decide +kernel

private def box17503_6_gram894_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram894_run0.bind (run row17503Orientation.signs 8 0x21a921a7a28772969276a2859285954397a154a19781938143817251a94182a0215075a853a851a850a8))).map Grid.toRows)
private def box17503_6_gram894_run8 : Option (Grid 11) := box17503_6_gram894_run8Rows.map Grid.ofRows
private theorem box17503_6_gram894_run8_eq : (box17503_6_gram894_run0.bind (run row17503Orientation.signs 8 0x21a921a7a28772969276a2859285954397a154a19781938143817251a94182a0215075a853a851a850a8)) = box17503_6_gram894_run8 := by decide +kernel

private def box17503_6_gram894_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram894_run8.bind (run row17503Orientation.signs 8 0x21a921a7a28772969276a2859285954397a154a1978193814381))).map Grid.toRows)
private def box17503_6_gram894_run16 : Option (Grid 11) := box17503_6_gram894_run16Rows.map Grid.ofRows
private theorem box17503_6_gram894_run16_eq : (box17503_6_gram894_run8.bind (run row17503Orientation.signs 8 0x21a921a7a28772969276a2859285954397a154a1978193814381)) = box17503_6_gram894_run16 := by decide +kernel

private def box17503_6_gram894_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram894_run16.bind (run row17503Orientation.signs 5 0x21a921a7a28772969276))).map Grid.toRows)
private def box17503_6_gram894_run24 : Option (Grid 11) := box17503_6_gram894_run24Rows.map Grid.ofRows
private theorem box17503_6_gram894_run24_eq : (box17503_6_gram894_run16.bind (run row17503Orientation.signs 5 0x21a921a7a28772969276)) = box17503_6_gram894_run24 := by decide +kernel

private theorem box17503_6_gram894_run : box17503_6_gram893_left.bind (run row17503Orientation.signs 29 0x21a921a7a28772969276a2859285954397a154a19781938143817251a94182a0215075a853a851a850a89184918387a184a1a3819381a0818031) = box17503_6_gram894_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x21a921a7a28772969276a2859285954397a154a19781938143817251a94182a0215075a853a851a850a89184918387a184a1a3819381a0818031 box17503_6_gram894_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x21a921a7a28772969276a2859285954397a154a19781938143817251a94182a0215075a853a851a850a8 box17503_6_gram894_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x21a921a7a28772969276a2859285954397a154a1978193814381 box17503_6_gram894_run16_eq (box17503_6_gram894_run24_eq)))

def box17503_6_gram894 : Tree 11 := .close 29 0x21a921a7a28772969276a2859285954397a154a19781938143817251a94182a0215075a853a851a850a89184918387a184a1a3819381a0818031
private theorem box17503_6_gram894_checked : box17503_6_gram894.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram893_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram894_run (by decide +kernel)

private def box17503_6_gram895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram893_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976297a192a193817251a94182a021a0a285918375a154a19381438182a053a891a851a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_6_gram895_run0 : Option (Grid 11) := box17503_6_gram895_run0Rows.map Grid.ofRows
private theorem box17503_6_gram895_run0_eq : (box17503_6_gram893_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976297a192a193817251a94182a021a0a285918375a154a19381438182a053a891a851a8918484a1a381a0818031)) = box17503_6_gram895_run0 := by decide +kernel

private def box17503_6_gram895_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram895_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976297a192a193817251a94182a021a0a285918375a154a19381438182a0))).map Grid.toRows)
private def box17503_6_gram895_run8 : Option (Grid 11) := box17503_6_gram895_run8Rows.map Grid.ofRows
private theorem box17503_6_gram895_run8_eq : (box17503_6_gram895_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976297a192a193817251a94182a021a0a285918375a154a19381438182a0)) = box17503_6_gram895_run8 := by decide +kernel

private def box17503_6_gram895_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram895_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976297a192a193817251a94182a0))).map Grid.toRows)
private def box17503_6_gram895_run16 : Option (Grid 11) := box17503_6_gram895_run16Rows.map Grid.ofRows
private theorem box17503_6_gram895_run16_eq : (box17503_6_gram895_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976297a192a193817251a94182a0)) = box17503_6_gram895_run16 := by decide +kernel

private def box17503_6_gram895_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram895_run16.bind (run row17503Orientation.signs 6 0x21a7219772969276a2859285))).map Grid.toRows)
private def box17503_6_gram895_run24 : Option (Grid 11) := box17503_6_gram895_run24Rows.map Grid.ofRows
private theorem box17503_6_gram895_run24_eq : (box17503_6_gram895_run16.bind (run row17503Orientation.signs 6 0x21a7219772969276a2859285)) = box17503_6_gram895_run24 := by decide +kernel

private theorem box17503_6_gram895_run : box17503_6_gram893_right.bind (run row17503Orientation.signs 30 0x21a7219772969276a28592859543976297a192a193817251a94182a021a0a285918375a154a19381438182a053a891a851a8918484a1a381a0818031) = box17503_6_gram895_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x21a7219772969276a28592859543976297a192a193817251a94182a021a0a285918375a154a19381438182a053a891a851a8918484a1a381a0818031 box17503_6_gram895_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x21a7219772969276a28592859543976297a192a193817251a94182a021a0a285918375a154a19381438182a0 box17503_6_gram895_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x21a7219772969276a28592859543976297a192a193817251a94182a0 box17503_6_gram895_run16_eq (box17503_6_gram895_run24_eq)))

def box17503_6_gram895 : Tree 11 := .close 30 0x21a7219772969276a28592859543976297a192a193817251a94182a021a0a285918375a154a19381438182a053a891a851a8918484a1a381a0818031
private theorem box17503_6_gram895_checked : box17503_6_gram895.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram893_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram895_run (by decide +kernel)

def box17503_6_gram893 : Tree 11 := .split 2 0xa25151a8 1 8 (184904952186484) box17503_6_gram894 box17503_6_gram895
private theorem box17503_6_gram893_checked : box17503_6_gram893.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram892_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram893_run box17503_6_gram893_left_eq box17503_6_gram893_right_eq box17503_6_gram894_checked box17503_6_gram895_checked

private def box17503_6_gram896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram892_right.bind (run row17503Orientation.signs 8 0x91839381918375a19381a25175a851a8918487a184a1))).map Grid.toRows)
private def box17503_6_gram896_run0 : Option (Grid 11) := box17503_6_gram896_run0Rows.map Grid.ofRows
private theorem box17503_6_gram896_run0_eq : (box17503_6_gram892_right.bind (run row17503Orientation.signs 8 0x91839381918375a19381a25175a851a8918487a184a1)) = box17503_6_gram896_run0 := by decide +kernel

private def box17503_6_gram896_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram896_run0.bind (run row17503Orientation.signs 3 0x918393819183))).map Grid.toRows)
private def box17503_6_gram896_run8 : Option (Grid 11) := box17503_6_gram896_run8Rows.map Grid.ofRows
private theorem box17503_6_gram896_run8_eq : (box17503_6_gram896_run0.bind (run row17503Orientation.signs 3 0x918393819183)) = box17503_6_gram896_run8 := by decide +kernel

private theorem box17503_6_gram896_run : box17503_6_gram892_right.bind (run row17503Orientation.signs 11 0x91839381918375a19381a25175a851a8918487a184a1) = box17503_6_gram896_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x91839381918375a19381a25175a851a8918487a184a1 box17503_6_gram896_run0_eq (box17503_6_gram896_run8_eq)

private def box17503_6_gram896_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram896_run8 0 0 1 8 (184904952186484) false).map Grid.toRows)
private def box17503_6_gram896_left : Option (Grid 11) := box17503_6_gram896_leftRows.map Grid.ofRows
private theorem box17503_6_gram896_left_eq : splitChild? row17503Orientation.signs box17503_6_gram896_run8 0 0 1 8 (184904952186484) false = box17503_6_gram896_left := by decide +kernel

private def box17503_6_gram896_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram896_run8 0 0 1 8 (184904952186484) true).map Grid.toRows)
private def box17503_6_gram896_right : Option (Grid 11) := box17503_6_gram896_rightRows.map Grid.ofRows
private theorem box17503_6_gram896_right_eq : splitChild? row17503Orientation.signs box17503_6_gram896_run8 0 0 1 8 (184904952186484) true = box17503_6_gram896_right := by decide +kernel

private def box17503_6_gram897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram896_left.bind (run row17503Orientation.signs 8 0x9276978592857285954375a154a19381438182a053a851a8a087918487a184a1a381a0818031))).map Grid.toRows)
private def box17503_6_gram897_run0 : Option (Grid 11) := box17503_6_gram897_run0Rows.map Grid.ofRows
private theorem box17503_6_gram897_run0_eq : (box17503_6_gram896_left.bind (run row17503Orientation.signs 8 0x9276978592857285954375a154a19381438182a053a851a8a087918487a184a1a381a0818031)) = box17503_6_gram897_run0 := by decide +kernel

private def box17503_6_gram897_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram897_run0.bind (run row17503Orientation.signs 8 0x9276978592857285954375a154a19381438182a053a8))).map Grid.toRows)
private def box17503_6_gram897_run8 : Option (Grid 11) := box17503_6_gram897_run8Rows.map Grid.ofRows
private theorem box17503_6_gram897_run8_eq : (box17503_6_gram897_run0.bind (run row17503Orientation.signs 8 0x9276978592857285954375a154a19381438182a053a8)) = box17503_6_gram897_run8 := by decide +kernel

private def box17503_6_gram897_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram897_run8.bind (run row17503Orientation.signs 3 0x927697859285))).map Grid.toRows)
private def box17503_6_gram897_run16 : Option (Grid 11) := box17503_6_gram897_run16Rows.map Grid.ofRows
private theorem box17503_6_gram897_run16_eq : (box17503_6_gram897_run8.bind (run row17503Orientation.signs 3 0x927697859285)) = box17503_6_gram897_run16 := by decide +kernel

private theorem box17503_6_gram897_run : box17503_6_gram896_left.bind (run row17503Orientation.signs 19 0x9276978592857285954375a154a19381438182a053a851a8a087918487a184a1a381a0818031) = box17503_6_gram897_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x9276978592857285954375a154a19381438182a053a851a8a087918487a184a1a381a0818031 box17503_6_gram897_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x9276978592857285954375a154a19381438182a053a8 box17503_6_gram897_run8_eq (box17503_6_gram897_run16_eq))

def box17503_6_gram897 : Tree 11 := .close 19 0x9276978592857285954375a154a19381438182a053a851a8a087918487a184a1a381a0818031
private theorem box17503_6_gram897_checked : box17503_6_gram897.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram896_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram897_run (by decide +kernel)

private def box17503_6_gram898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram896_right.bind (run row17503Orientation.signs 8 0x439292a142a121a0321021a993a8429692769785a285954354a19381438172514251a94182a0215053a851a850a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_6_gram898_run0 : Option (Grid 11) := box17503_6_gram898_run0Rows.map Grid.ofRows
private theorem box17503_6_gram898_run0_eq : (box17503_6_gram896_right.bind (run row17503Orientation.signs 8 0x439292a142a121a0321021a993a8429692769785a285954354a19381438172514251a94182a0215053a851a850a89184918384a1a3819381a0818031)) = box17503_6_gram898_run0 := by decide +kernel

private def box17503_6_gram898_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram898_run0.bind (run row17503Orientation.signs 8 0x439292a142a121a0321021a993a8429692769785a285954354a19381438172514251a94182a0215053a851a8))).map Grid.toRows)
private def box17503_6_gram898_run8 : Option (Grid 11) := box17503_6_gram898_run8Rows.map Grid.ofRows
private theorem box17503_6_gram898_run8_eq : (box17503_6_gram898_run0.bind (run row17503Orientation.signs 8 0x439292a142a121a0321021a993a8429692769785a285954354a19381438172514251a94182a0215053a851a8)) = box17503_6_gram898_run8 := by decide +kernel

private def box17503_6_gram898_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram898_run8.bind (run row17503Orientation.signs 8 0x439292a142a121a0321021a993a8429692769785a285954354a19381))).map Grid.toRows)
private def box17503_6_gram898_run16 : Option (Grid 11) := box17503_6_gram898_run16Rows.map Grid.ofRows
private theorem box17503_6_gram898_run16_eq : (box17503_6_gram898_run8.bind (run row17503Orientation.signs 8 0x439292a142a121a0321021a993a8429692769785a285954354a19381)) = box17503_6_gram898_run16 := by decide +kernel

private def box17503_6_gram898_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram898_run16.bind (run row17503Orientation.signs 6 0x439292a142a121a0321021a9))).map Grid.toRows)
private def box17503_6_gram898_run24 : Option (Grid 11) := box17503_6_gram898_run24Rows.map Grid.ofRows
private theorem box17503_6_gram898_run24_eq : (box17503_6_gram898_run16.bind (run row17503Orientation.signs 6 0x439292a142a121a0321021a9)) = box17503_6_gram898_run24 := by decide +kernel

private theorem box17503_6_gram898_run : box17503_6_gram896_right.bind (run row17503Orientation.signs 30 0x439292a142a121a0321021a993a8429692769785a285954354a19381438172514251a94182a0215053a851a850a89184918384a1a3819381a0818031) = box17503_6_gram898_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x439292a142a121a0321021a993a8429692769785a285954354a19381438172514251a94182a0215053a851a850a89184918384a1a3819381a0818031 box17503_6_gram898_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x439292a142a121a0321021a993a8429692769785a285954354a19381438172514251a94182a0215053a851a8 box17503_6_gram898_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x439292a142a121a0321021a993a8429692769785a285954354a19381 box17503_6_gram898_run16_eq (box17503_6_gram898_run24_eq)))

def box17503_6_gram898 : Tree 11 := .close 30 0x439292a142a121a0321021a993a8429692769785a285954354a19381438172514251a94182a0215053a851a850a89184918384a1a3819381a0818031
private theorem box17503_6_gram898_checked : box17503_6_gram898.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram896_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram898_run (by decide +kernel)

def box17503_6_gram896 : Tree 11 := .split 11 0x91839381918375a19381a25175a851a8918487a184a1 1 8 (184904952186484) box17503_6_gram897 box17503_6_gram898
private theorem box17503_6_gram896_checked : box17503_6_gram896.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram892_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram896_run box17503_6_gram896_left_eq box17503_6_gram896_right_eq box17503_6_gram897_checked box17503_6_gram898_checked

def box17503_6_gram892 : Tree 11 := .split 10 0x71a4745187a575a154a151a89183a083a3819381 8 10 (-57309910024797) box17503_6_gram893 box17503_6_gram896
private theorem box17503_6_gram892_checked : box17503_6_gram892.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram891_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram892_run box17503_6_gram892_left_eq box17503_6_gram892_right_eq box17503_6_gram893_checked box17503_6_gram896_checked

private def box17503_6_gram899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram891_right.bind (run row17503Orientation.signs 8 0x918371a474a19381745175a154a151a891a451a4))).map Grid.toRows)
private def box17503_6_gram899_run0 : Option (Grid 11) := box17503_6_gram899_run0Rows.map Grid.ofRows
private theorem box17503_6_gram899_run0_eq : (box17503_6_gram891_right.bind (run row17503Orientation.signs 8 0x918371a474a19381745175a154a151a891a451a4)) = box17503_6_gram899_run0 := by decide +kernel

private def box17503_6_gram899_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram899_run0.bind (run row17503Orientation.signs 2 0x918371a4))).map Grid.toRows)
private def box17503_6_gram899_run8 : Option (Grid 11) := box17503_6_gram899_run8Rows.map Grid.ofRows
private theorem box17503_6_gram899_run8_eq : (box17503_6_gram899_run0.bind (run row17503Orientation.signs 2 0x918371a4)) = box17503_6_gram899_run8 := by decide +kernel

private theorem box17503_6_gram899_run : box17503_6_gram891_right.bind (run row17503Orientation.signs 10 0x918371a474a19381745175a154a151a891a451a4) = box17503_6_gram899_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x918371a474a19381745175a154a151a891a451a4 box17503_6_gram899_run0_eq (box17503_6_gram899_run8_eq)

private def box17503_6_gram899_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram899_run8 0 0 8 10 (-57309910024797) false).map Grid.toRows)
private def box17503_6_gram899_left : Option (Grid 11) := box17503_6_gram899_leftRows.map Grid.ofRows
private theorem box17503_6_gram899_left_eq : splitChild? row17503Orientation.signs box17503_6_gram899_run8 0 0 8 10 (-57309910024797) false = box17503_6_gram899_left := by decide +kernel

private def box17503_6_gram899_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram899_run8 0 0 8 10 (-57309910024797) true).map Grid.toRows)
private def box17503_6_gram899_right : Option (Grid 11) := box17503_6_gram899_rightRows.map Grid.ofRows
private theorem box17503_6_gram899_right_eq : splitChild? row17503Orientation.signs box17503_6_gram899_run8 0 0 8 10 (-57309910024797) true = box17503_6_gram899_right := by decide +kernel

private def box17503_6_gram900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram899_left.bind (run row17503Orientation.signs 5 0x87a575a1a25191a851a8))).map Grid.toRows)
private def box17503_6_gram900_run0 : Option (Grid 11) := box17503_6_gram900_run0Rows.map Grid.ofRows
private theorem box17503_6_gram900_run0_eq : (box17503_6_gram899_left.bind (run row17503Orientation.signs 5 0x87a575a1a25191a851a8)) = box17503_6_gram900_run0 := by decide +kernel

private theorem box17503_6_gram900_run : box17503_6_gram899_left.bind (run row17503Orientation.signs 5 0x87a575a1a25191a851a8) = box17503_6_gram900_run0 :=
  box17503_6_gram900_run0_eq

private def box17503_6_gram900_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram900_run0 0 0 1 8 (184904952186484) false).map Grid.toRows)
private def box17503_6_gram900_left : Option (Grid 11) := box17503_6_gram900_leftRows.map Grid.ofRows
private theorem box17503_6_gram900_left_eq : splitChild? row17503Orientation.signs box17503_6_gram900_run0 0 0 1 8 (184904952186484) false = box17503_6_gram900_left := by decide +kernel

private def box17503_6_gram900_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram900_run0 0 0 1 8 (184904952186484) true).map Grid.toRows)
private def box17503_6_gram900_right : Option (Grid 11) := box17503_6_gram900_rightRows.map Grid.ofRows
private theorem box17503_6_gram900_right_eq : splitChild? row17503Orientation.signs box17503_6_gram900_run0 0 0 1 8 (184904952186484) true = box17503_6_gram900_right := by decide +kernel

private def box17503_6_gram901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram900_left.bind (run row17503Orientation.signs 8 0xa24121a9429882a721a772969276a285928597a4954372514251a94182a021a093a8a985a2859183954375a154a193814381a94182a053a851a89184918387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_6_gram901_run0 : Option (Grid 11) := box17503_6_gram901_run0Rows.map Grid.ofRows
private theorem box17503_6_gram901_run0_eq : (box17503_6_gram900_left.bind (run row17503Orientation.signs 8 0xa24121a9429882a721a772969276a285928597a4954372514251a94182a021a093a8a985a2859183954375a154a193814381a94182a053a851a89184918387a184a1a3819381a0818031)) = box17503_6_gram901_run0 := by decide +kernel

private def box17503_6_gram901_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram901_run0.bind (run row17503Orientation.signs 8 0xa24121a9429882a721a772969276a285928597a4954372514251a94182a021a093a8a985a2859183954375a154a193814381a94182a053a851a8))).map Grid.toRows)
private def box17503_6_gram901_run8 : Option (Grid 11) := box17503_6_gram901_run8Rows.map Grid.ofRows
private theorem box17503_6_gram901_run8_eq : (box17503_6_gram901_run0.bind (run row17503Orientation.signs 8 0xa24121a9429882a721a772969276a285928597a4954372514251a94182a021a093a8a985a2859183954375a154a193814381a94182a053a851a8)) = box17503_6_gram901_run8 := by decide +kernel

private def box17503_6_gram901_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram901_run8.bind (run row17503Orientation.signs 8 0xa24121a9429882a721a772969276a285928597a4954372514251a94182a021a093a8a985a28591839543))).map Grid.toRows)
private def box17503_6_gram901_run16 : Option (Grid 11) := box17503_6_gram901_run16Rows.map Grid.ofRows
private theorem box17503_6_gram901_run16_eq : (box17503_6_gram901_run8.bind (run row17503Orientation.signs 8 0xa24121a9429882a721a772969276a285928597a4954372514251a94182a021a093a8a985a28591839543)) = box17503_6_gram901_run16 := by decide +kernel

private def box17503_6_gram901_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram901_run16.bind (run row17503Orientation.signs 8 0xa24121a9429882a721a772969276a285928597a4954372514251))).map Grid.toRows)
private def box17503_6_gram901_run24 : Option (Grid 11) := box17503_6_gram901_run24Rows.map Grid.ofRows
private theorem box17503_6_gram901_run24_eq : (box17503_6_gram901_run16.bind (run row17503Orientation.signs 8 0xa24121a9429882a721a772969276a285928597a4954372514251)) = box17503_6_gram901_run24 := by decide +kernel

private def box17503_6_gram901_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram901_run24.bind (run row17503Orientation.signs 5 0xa24121a9429882a721a7))).map Grid.toRows)
private def box17503_6_gram901_run32 : Option (Grid 11) := box17503_6_gram901_run32Rows.map Grid.ofRows
private theorem box17503_6_gram901_run32_eq : (box17503_6_gram901_run24.bind (run row17503Orientation.signs 5 0xa24121a9429882a721a7)) = box17503_6_gram901_run32 := by decide +kernel

private theorem box17503_6_gram901_run : box17503_6_gram900_left.bind (run row17503Orientation.signs 37 0xa24121a9429882a721a772969276a285928597a4954372514251a94182a021a093a8a985a2859183954375a154a193814381a94182a053a851a89184918387a184a1a3819381a0818031) = box17503_6_gram901_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0xa24121a9429882a721a772969276a285928597a4954372514251a94182a021a093a8a985a2859183954375a154a193814381a94182a053a851a89184918387a184a1a3819381a0818031 box17503_6_gram901_run0_eq (run_from_eq row17503Orientation.signs 8 21 0xa24121a9429882a721a772969276a285928597a4954372514251a94182a021a093a8a985a2859183954375a154a193814381a94182a053a851a8 box17503_6_gram901_run8_eq (run_from_eq row17503Orientation.signs 8 13 0xa24121a9429882a721a772969276a285928597a4954372514251a94182a021a093a8a985a28591839543 box17503_6_gram901_run16_eq (run_from_eq row17503Orientation.signs 8 5 0xa24121a9429882a721a772969276a285928597a4954372514251 box17503_6_gram901_run24_eq (box17503_6_gram901_run32_eq))))

def box17503_6_gram901 : Tree 11 := .close 37 0xa24121a9429882a721a772969276a285928597a4954372514251a94182a021a093a8a985a2859183954375a154a193814381a94182a053a851a89184918387a184a1a3819381a0818031
private theorem box17503_6_gram901_checked : box17503_6_gram901.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram900_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram901_run (by decide +kernel)

private def box17503_6_gram902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram900_right.bind (run row17503Orientation.signs 8 0x8051512021a99276a28597a17251a94182a021a0a28591a482a091a8a985a285954375a154a19381438182a053a891a851a850a884a1a381a0818031))).map Grid.toRows)
private def box17503_6_gram902_run0 : Option (Grid 11) := box17503_6_gram902_run0Rows.map Grid.ofRows
private theorem box17503_6_gram902_run0_eq : (box17503_6_gram900_right.bind (run row17503Orientation.signs 8 0x8051512021a99276a28597a17251a94182a021a0a28591a482a091a8a985a285954375a154a19381438182a053a891a851a850a884a1a381a0818031)) = box17503_6_gram902_run0 := by decide +kernel

private def box17503_6_gram902_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram902_run0.bind (run row17503Orientation.signs 8 0x8051512021a99276a28597a17251a94182a021a0a28591a482a091a8a985a285954375a154a19381438182a0))).map Grid.toRows)
private def box17503_6_gram902_run8 : Option (Grid 11) := box17503_6_gram902_run8Rows.map Grid.ofRows
private theorem box17503_6_gram902_run8_eq : (box17503_6_gram902_run0.bind (run row17503Orientation.signs 8 0x8051512021a99276a28597a17251a94182a021a0a28591a482a091a8a985a285954375a154a19381438182a0)) = box17503_6_gram902_run8 := by decide +kernel

private def box17503_6_gram902_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram902_run8.bind (run row17503Orientation.signs 8 0x8051512021a99276a28597a17251a94182a021a0a28591a482a091a8))).map Grid.toRows)
private def box17503_6_gram902_run16 : Option (Grid 11) := box17503_6_gram902_run16Rows.map Grid.ofRows
private theorem box17503_6_gram902_run16_eq : (box17503_6_gram902_run8.bind (run row17503Orientation.signs 8 0x8051512021a99276a28597a17251a94182a021a0a28591a482a091a8)) = box17503_6_gram902_run16 := by decide +kernel

private def box17503_6_gram902_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram902_run16.bind (run row17503Orientation.signs 6 0x8051512021a99276a28597a1))).map Grid.toRows)
private def box17503_6_gram902_run24 : Option (Grid 11) := box17503_6_gram902_run24Rows.map Grid.ofRows
private theorem box17503_6_gram902_run24_eq : (box17503_6_gram902_run16.bind (run row17503Orientation.signs 6 0x8051512021a99276a28597a1)) = box17503_6_gram902_run24 := by decide +kernel

private theorem box17503_6_gram902_run : box17503_6_gram900_right.bind (run row17503Orientation.signs 30 0x8051512021a99276a28597a17251a94182a021a0a28591a482a091a8a985a285954375a154a19381438182a053a891a851a850a884a1a381a0818031) = box17503_6_gram902_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x8051512021a99276a28597a17251a94182a021a0a28591a482a091a8a985a285954375a154a19381438182a053a891a851a850a884a1a381a0818031 box17503_6_gram902_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x8051512021a99276a28597a17251a94182a021a0a28591a482a091a8a985a285954375a154a19381438182a0 box17503_6_gram902_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x8051512021a99276a28597a17251a94182a021a0a28591a482a091a8 box17503_6_gram902_run16_eq (box17503_6_gram902_run24_eq)))

def box17503_6_gram902 : Tree 11 := .close 30 0x8051512021a99276a28597a17251a94182a021a0a28591a482a091a8a985a285954375a154a19381438182a053a891a851a850a884a1a381a0818031
private theorem box17503_6_gram902_checked : box17503_6_gram902.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram900_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram902_run (by decide +kernel)

def box17503_6_gram900 : Tree 11 := .split 5 0x87a575a1a25191a851a8 1 8 (184904952186484) box17503_6_gram901 box17503_6_gram902
private theorem box17503_6_gram900_checked : box17503_6_gram900.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram899_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram900_run box17503_6_gram900_left_eq box17503_6_gram900_right_eq box17503_6_gram901_checked box17503_6_gram902_checked

private def box17503_6_gram903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram899_right.bind (run row17503Orientation.signs 4 0x87a1a25151a887a5))).map Grid.toRows)
private def box17503_6_gram903_run0 : Option (Grid 11) := box17503_6_gram903_run0Rows.map Grid.ofRows
private theorem box17503_6_gram903_run0_eq : (box17503_6_gram899_right.bind (run row17503Orientation.signs 4 0x87a1a25151a887a5)) = box17503_6_gram903_run0 := by decide +kernel

private theorem box17503_6_gram903_run : box17503_6_gram899_right.bind (run row17503Orientation.signs 4 0x87a1a25151a887a5) = box17503_6_gram903_run0 :=
  box17503_6_gram903_run0_eq

private def box17503_6_gram903_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram903_run0 0 0 1 8 (184904952186484) false).map Grid.toRows)
private def box17503_6_gram903_left : Option (Grid 11) := box17503_6_gram903_leftRows.map Grid.ofRows
private theorem box17503_6_gram903_left_eq : splitChild? row17503Orientation.signs box17503_6_gram903_run0 0 0 1 8 (184904952186484) false = box17503_6_gram903_left := by decide +kernel

private def box17503_6_gram903_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram903_run0 0 0 1 8 (184904952186484) true).map Grid.toRows)
private def box17503_6_gram903_right : Option (Grid 11) := box17503_6_gram903_rightRows.map Grid.ofRows
private theorem box17503_6_gram903_right_eq : splitChild? row17503Orientation.signs box17503_6_gram903_run0 0 0 1 8 (184904952186484) true = box17503_6_gram903_right := by decide +kernel

private def box17503_6_gram904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram903_left.bind (run row17503Orientation.signs 8 0x21a772969276a2859285954397a197817251a94182a021a093a8a285918354a193814381a94182a053a851a89184918387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_6_gram904_run0 : Option (Grid 11) := box17503_6_gram904_run0Rows.map Grid.ofRows
private theorem box17503_6_gram904_run0_eq : (box17503_6_gram903_left.bind (run row17503Orientation.signs 8 0x21a772969276a2859285954397a197817251a94182a021a093a8a285918354a193814381a94182a053a851a89184918387a184a1a3819381a0818031)) = box17503_6_gram904_run0 := by decide +kernel

private def box17503_6_gram904_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram904_run0.bind (run row17503Orientation.signs 8 0x21a772969276a2859285954397a197817251a94182a021a093a8a285918354a193814381a94182a053a851a8))).map Grid.toRows)
private def box17503_6_gram904_run8 : Option (Grid 11) := box17503_6_gram904_run8Rows.map Grid.ofRows
private theorem box17503_6_gram904_run8_eq : (box17503_6_gram904_run0.bind (run row17503Orientation.signs 8 0x21a772969276a2859285954397a197817251a94182a021a093a8a285918354a193814381a94182a053a851a8)) = box17503_6_gram904_run8 := by decide +kernel

private def box17503_6_gram904_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram904_run8.bind (run row17503Orientation.signs 8 0x21a772969276a2859285954397a197817251a94182a021a093a8a285))).map Grid.toRows)
private def box17503_6_gram904_run16 : Option (Grid 11) := box17503_6_gram904_run16Rows.map Grid.ofRows
private theorem box17503_6_gram904_run16_eq : (box17503_6_gram904_run8.bind (run row17503Orientation.signs 8 0x21a772969276a2859285954397a197817251a94182a021a093a8a285)) = box17503_6_gram904_run16 := by decide +kernel

private def box17503_6_gram904_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram904_run16.bind (run row17503Orientation.signs 6 0x21a772969276a28592859543))).map Grid.toRows)
private def box17503_6_gram904_run24 : Option (Grid 11) := box17503_6_gram904_run24Rows.map Grid.ofRows
private theorem box17503_6_gram904_run24_eq : (box17503_6_gram904_run16.bind (run row17503Orientation.signs 6 0x21a772969276a28592859543)) = box17503_6_gram904_run24 := by decide +kernel

private theorem box17503_6_gram904_run : box17503_6_gram903_left.bind (run row17503Orientation.signs 30 0x21a772969276a2859285954397a197817251a94182a021a093a8a285918354a193814381a94182a053a851a89184918387a184a1a3819381a0818031) = box17503_6_gram904_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x21a772969276a2859285954397a197817251a94182a021a093a8a285918354a193814381a94182a053a851a89184918387a184a1a3819381a0818031 box17503_6_gram904_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x21a772969276a2859285954397a197817251a94182a021a093a8a285918354a193814381a94182a053a851a8 box17503_6_gram904_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x21a772969276a2859285954397a197817251a94182a021a093a8a285 box17503_6_gram904_run16_eq (box17503_6_gram904_run24_eq)))

def box17503_6_gram904 : Tree 11 := .close 30 0x21a772969276a2859285954397a197817251a94182a021a093a8a285918354a193814381a94182a053a851a89184918387a184a1a3819381a0818031
private theorem box17503_6_gram904_checked : box17503_6_gram904.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram903_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram904_run (by decide +kernel)

private def box17503_6_gram905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram903_right.bind (run row17503Orientation.signs 8 0x21a9a29882a721a772969276a285928597a17251a94182a021a095a8a28591839543a94182a093a8a285918375a154a193814381a94182a053a851a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_6_gram905_run0 : Option (Grid 11) := box17503_6_gram905_run0Rows.map Grid.ofRows
private theorem box17503_6_gram905_run0_eq : (box17503_6_gram903_right.bind (run row17503Orientation.signs 8 0x21a9a29882a721a772969276a285928597a17251a94182a021a095a8a28591839543a94182a093a8a285918375a154a193814381a94182a053a851a89184918384a1a3819381a0818031)) = box17503_6_gram905_run0 := by decide +kernel

private def box17503_6_gram905_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram905_run0.bind (run row17503Orientation.signs 8 0x21a9a29882a721a772969276a285928597a17251a94182a021a095a8a28591839543a94182a093a8a285918375a154a193814381a94182a053a8))).map Grid.toRows)
private def box17503_6_gram905_run8 : Option (Grid 11) := box17503_6_gram905_run8Rows.map Grid.ofRows
private theorem box17503_6_gram905_run8_eq : (box17503_6_gram905_run0.bind (run row17503Orientation.signs 8 0x21a9a29882a721a772969276a285928597a17251a94182a021a095a8a28591839543a94182a093a8a285918375a154a193814381a94182a053a8)) = box17503_6_gram905_run8 := by decide +kernel

private def box17503_6_gram905_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram905_run8.bind (run row17503Orientation.signs 8 0x21a9a29882a721a772969276a285928597a17251a94182a021a095a8a28591839543a94182a093a8a285))).map Grid.toRows)
private def box17503_6_gram905_run16 : Option (Grid 11) := box17503_6_gram905_run16Rows.map Grid.ofRows
private theorem box17503_6_gram905_run16_eq : (box17503_6_gram905_run8.bind (run row17503Orientation.signs 8 0x21a9a29882a721a772969276a285928597a17251a94182a021a095a8a28591839543a94182a093a8a285)) = box17503_6_gram905_run16 := by decide +kernel

private def box17503_6_gram905_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram905_run16.bind (run row17503Orientation.signs 8 0x21a9a29882a721a772969276a285928597a17251a94182a021a0))).map Grid.toRows)
private def box17503_6_gram905_run24 : Option (Grid 11) := box17503_6_gram905_run24Rows.map Grid.ofRows
private theorem box17503_6_gram905_run24_eq : (box17503_6_gram905_run16.bind (run row17503Orientation.signs 8 0x21a9a29882a721a772969276a285928597a17251a94182a021a0)) = box17503_6_gram905_run24 := by decide +kernel

private def box17503_6_gram905_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram905_run24.bind (run row17503Orientation.signs 5 0x21a9a29882a721a77296))).map Grid.toRows)
private def box17503_6_gram905_run32 : Option (Grid 11) := box17503_6_gram905_run32Rows.map Grid.ofRows
private theorem box17503_6_gram905_run32_eq : (box17503_6_gram905_run24.bind (run row17503Orientation.signs 5 0x21a9a29882a721a77296)) = box17503_6_gram905_run32 := by decide +kernel

private theorem box17503_6_gram905_run : box17503_6_gram903_right.bind (run row17503Orientation.signs 37 0x21a9a29882a721a772969276a285928597a17251a94182a021a095a8a28591839543a94182a093a8a285918375a154a193814381a94182a053a851a89184918384a1a3819381a0818031) = box17503_6_gram905_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x21a9a29882a721a772969276a285928597a17251a94182a021a095a8a28591839543a94182a093a8a285918375a154a193814381a94182a053a851a89184918384a1a3819381a0818031 box17503_6_gram905_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x21a9a29882a721a772969276a285928597a17251a94182a021a095a8a28591839543a94182a093a8a285918375a154a193814381a94182a053a8 box17503_6_gram905_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x21a9a29882a721a772969276a285928597a17251a94182a021a095a8a28591839543a94182a093a8a285 box17503_6_gram905_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x21a9a29882a721a772969276a285928597a17251a94182a021a0 box17503_6_gram905_run24_eq (box17503_6_gram905_run32_eq))))

def box17503_6_gram905 : Tree 11 := .close 37 0x21a9a29882a721a772969276a285928597a17251a94182a021a095a8a28591839543a94182a093a8a285918375a154a193814381a94182a053a851a89184918384a1a3819381a0818031
private theorem box17503_6_gram905_checked : box17503_6_gram905.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram903_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram905_run (by decide +kernel)

def box17503_6_gram903 : Tree 11 := .split 4 0x87a1a25151a887a5 1 8 (184904952186484) box17503_6_gram904 box17503_6_gram905
private theorem box17503_6_gram903_checked : box17503_6_gram903.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram899_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram903_run box17503_6_gram903_left_eq box17503_6_gram903_right_eq box17503_6_gram904_checked box17503_6_gram905_checked

def box17503_6_gram899 : Tree 11 := .split 10 0x918371a474a19381745175a154a151a891a451a4 8 10 (-57309910024797) box17503_6_gram900 box17503_6_gram903
private theorem box17503_6_gram899_checked : box17503_6_gram899.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram891_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram899_run box17503_6_gram899_left_eq box17503_6_gram899_right_eq box17503_6_gram900_checked box17503_6_gram903_checked

def box17503_6_gram891 : Tree 11 := .split 2 0x91838431 1 10 (108188775249349) box17503_6_gram892 box17503_6_gram899
private theorem box17503_6_gram891_checked : box17503_6_gram891.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram885_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram891_run box17503_6_gram891_left_eq box17503_6_gram891_right_eq box17503_6_gram892_checked box17503_6_gram899_checked

def box17503_6_gram885 : Tree 11 := .split 0 0x0 1 8 (172583114980650) box17503_6_gram886 box17503_6_gram891
theorem box17503_6_gram885_checked : box17503_6_gram885.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram857_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram885_run box17503_6_gram885_left_eq box17503_6_gram885_right_eq box17503_6_gram886_checked box17503_6_gram891_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
