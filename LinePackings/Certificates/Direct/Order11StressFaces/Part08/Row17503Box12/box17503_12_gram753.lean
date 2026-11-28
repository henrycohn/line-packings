module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_12_gram753_run : box17503_12_gram752_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram752_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram752_left

private def box17503_12_gram753_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram752_left 0 0 8 10 (-125243122861796) false).map Grid.toRows)
private def box17503_12_gram753_left : Option (Grid 11) := box17503_12_gram753_leftRows.map Grid.ofRows
private theorem box17503_12_gram753_left_eq : splitChild? row17503Orientation.signs box17503_12_gram752_left 0 0 8 10 (-125243122861796) false = box17503_12_gram753_left := by decide +kernel

private def box17503_12_gram753_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram752_left 0 0 8 10 (-125243122861796) true).map Grid.toRows)
private def box17503_12_gram753_right : Option (Grid 11) := box17503_12_gram753_rightRows.map Grid.ofRows
private theorem box17503_12_gram753_right_eq : splitChild? row17503Orientation.signs box17503_12_gram752_left 0 0 8 10 (-125243122861796) true = box17503_12_gram753_right := by decide +kernel

private def box17503_12_gram754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram753_left.bind (run row17503Orientation.signs 6 0x904191a4408182a5a28584a1))).map Grid.toRows)
private def box17503_12_gram754_run0 : Option (Grid 11) := box17503_12_gram754_run0Rows.map Grid.ofRows
private theorem box17503_12_gram754_run0_eq : (box17503_12_gram753_left.bind (run row17503Orientation.signs 6 0x904191a4408182a5a28584a1)) = box17503_12_gram754_run0 := by decide +kernel

private theorem box17503_12_gram754_run : box17503_12_gram753_left.bind (run row17503Orientation.signs 6 0x904191a4408182a5a28584a1) = box17503_12_gram754_run0 :=
  box17503_12_gram754_run0_eq

private def box17503_12_gram754_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram754_run0 0 0 1 8 (79149352817838) false).map Grid.toRows)
private def box17503_12_gram754_left : Option (Grid 11) := box17503_12_gram754_leftRows.map Grid.ofRows
private theorem box17503_12_gram754_left_eq : splitChild? row17503Orientation.signs box17503_12_gram754_run0 0 0 1 8 (79149352817838) false = box17503_12_gram754_left := by decide +kernel

private def box17503_12_gram754_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram754_run0 0 0 1 8 (79149352817838) true).map Grid.toRows)
private def box17503_12_gram754_right : Option (Grid 11) := box17503_12_gram754_rightRows.map Grid.ofRows
private theorem box17503_12_gram754_right_eq : splitChild? row17503Orientation.signs box17503_12_gram754_run0 0 0 1 8 (79149352817838) true = box17503_12_gram754_right := by decide +kernel

private def box17503_12_gram755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram754_left.bind (run row17503Orientation.signs 8 0xa28592a482549081428091a4428142a18490a9804210321090814081218053a891a484a1a981a38170818031))).map Grid.toRows)
private def box17503_12_gram755_run0 : Option (Grid 11) := box17503_12_gram755_run0Rows.map Grid.ofRows
private theorem box17503_12_gram755_run0_eq : (box17503_12_gram754_left.bind (run row17503Orientation.signs 8 0xa28592a482549081428091a4428142a18490a9804210321090814081218053a891a484a1a981a38170818031)) = box17503_12_gram755_run0 := by decide +kernel

private def box17503_12_gram755_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram755_run0.bind (run row17503Orientation.signs 8 0xa28592a482549081428091a4428142a18490a9804210321090814081))).map Grid.toRows)
private def box17503_12_gram755_run8 : Option (Grid 11) := box17503_12_gram755_run8Rows.map Grid.ofRows
private theorem box17503_12_gram755_run8_eq : (box17503_12_gram755_run0.bind (run row17503Orientation.signs 8 0xa28592a482549081428091a4428142a18490a9804210321090814081)) = box17503_12_gram755_run8 := by decide +kernel

private def box17503_12_gram755_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram755_run8.bind (run row17503Orientation.signs 6 0xa28592a482549081428091a4))).map Grid.toRows)
private def box17503_12_gram755_run16 : Option (Grid 11) := box17503_12_gram755_run16Rows.map Grid.ofRows
private theorem box17503_12_gram755_run16_eq : (box17503_12_gram755_run8.bind (run row17503Orientation.signs 6 0xa28592a482549081428091a4)) = box17503_12_gram755_run16 := by decide +kernel

private theorem box17503_12_gram755_run : box17503_12_gram754_left.bind (run row17503Orientation.signs 22 0xa28592a482549081428091a4428142a18490a9804210321090814081218053a891a484a1a981a38170818031) = box17503_12_gram755_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa28592a482549081428091a4428142a18490a9804210321090814081218053a891a484a1a981a38170818031 box17503_12_gram755_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa28592a482549081428091a4428142a18490a9804210321090814081 box17503_12_gram755_run8_eq (box17503_12_gram755_run16_eq))

private def box17503_12_gram755_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram755_run16 0 0 1 10 (162524551325042) false).map Grid.toRows)
private def box17503_12_gram755_left : Option (Grid 11) := box17503_12_gram755_leftRows.map Grid.ofRows
private theorem box17503_12_gram755_left_eq : splitChild? row17503Orientation.signs box17503_12_gram755_run16 0 0 1 10 (162524551325042) false = box17503_12_gram755_left := by decide +kernel

private def box17503_12_gram755_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram755_run16 0 0 1 10 (162524551325042) true).map Grid.toRows)
private def box17503_12_gram755_right : Option (Grid 11) := box17503_12_gram755_rightRows.map Grid.ofRows
private theorem box17503_12_gram755_right_eq : splitChild? row17503Orientation.signs box17503_12_gram755_run16 0 0 1 10 (162524551325042) true = box17503_12_gram755_right := by decide +kernel

private def box17503_12_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram755_left.bind (run row17503Orientation.signs 8 0x109891a491a290a2a920a2859052928182a0958050a8a285825484a1a081a041))).map Grid.toRows)
private def box17503_12_gram756_run0 : Option (Grid 11) := box17503_12_gram756_run0Rows.map Grid.ofRows
private theorem box17503_12_gram756_run0_eq : (box17503_12_gram755_left.bind (run row17503Orientation.signs 8 0x109891a491a290a2a920a2859052928182a0958050a8a285825484a1a081a041)) = box17503_12_gram756_run0 := by decide +kernel

private def box17503_12_gram756_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram756_run0.bind (run row17503Orientation.signs 8 0x109891a491a290a2a920a28590529281))).map Grid.toRows)
private def box17503_12_gram756_run8 : Option (Grid 11) := box17503_12_gram756_run8Rows.map Grid.ofRows
private theorem box17503_12_gram756_run8_eq : (box17503_12_gram756_run0.bind (run row17503Orientation.signs 8 0x109891a491a290a2a920a28590529281)) = box17503_12_gram756_run8 := by decide +kernel

private theorem box17503_12_gram756_run : box17503_12_gram755_left.bind (run row17503Orientation.signs 16 0x109891a491a290a2a920a2859052928182a0958050a8a285825484a1a081a041) = box17503_12_gram756_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x109891a491a290a2a920a2859052928182a0958050a8a285825484a1a081a041 box17503_12_gram756_run0_eq (box17503_12_gram756_run8_eq)

def box17503_12_gram756 : Tree 11 := .close 16 0x109891a491a290a2a920a2859052928182a0958050a8a285825484a1a081a041
private theorem box17503_12_gram756_checked : box17503_12_gram756.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram755_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram756_run (by decide +kernel)

private def box17503_12_gram757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram755_right.bind (run row17503Orientation.signs 8 0xa920a21021a991a4a0929081a94192a09180a94091a490a2905292a1a98095802180a285908182a050a891a4a253a381a081a071a041))).map Grid.toRows)
private def box17503_12_gram757_run0 : Option (Grid 11) := box17503_12_gram757_run0Rows.map Grid.ofRows
private theorem box17503_12_gram757_run0_eq : (box17503_12_gram755_right.bind (run row17503Orientation.signs 8 0xa920a21021a991a4a0929081a94192a09180a94091a490a2905292a1a98095802180a285908182a050a891a4a253a381a081a071a041)) = box17503_12_gram757_run0 := by decide +kernel

private def box17503_12_gram757_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram757_run0.bind (run row17503Orientation.signs 8 0xa920a21021a991a4a0929081a94192a09180a94091a490a2905292a1a98095802180a2859081))).map Grid.toRows)
private def box17503_12_gram757_run8 : Option (Grid 11) := box17503_12_gram757_run8Rows.map Grid.ofRows
private theorem box17503_12_gram757_run8_eq : (box17503_12_gram757_run0.bind (run row17503Orientation.signs 8 0xa920a21021a991a4a0929081a94192a09180a94091a490a2905292a1a98095802180a2859081)) = box17503_12_gram757_run8 := by decide +kernel

private def box17503_12_gram757_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram757_run8.bind (run row17503Orientation.signs 8 0xa920a21021a991a4a0929081a94192a09180a94091a4))).map Grid.toRows)
private def box17503_12_gram757_run16 : Option (Grid 11) := box17503_12_gram757_run16Rows.map Grid.ofRows
private theorem box17503_12_gram757_run16_eq : (box17503_12_gram757_run8.bind (run row17503Orientation.signs 8 0xa920a21021a991a4a0929081a94192a09180a94091a4)) = box17503_12_gram757_run16 := by decide +kernel

private def box17503_12_gram757_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram757_run16.bind (run row17503Orientation.signs 3 0xa920a21021a9))).map Grid.toRows)
private def box17503_12_gram757_run24 : Option (Grid 11) := box17503_12_gram757_run24Rows.map Grid.ofRows
private theorem box17503_12_gram757_run24_eq : (box17503_12_gram757_run16.bind (run row17503Orientation.signs 3 0xa920a21021a9)) = box17503_12_gram757_run24 := by decide +kernel

private theorem box17503_12_gram757_run : box17503_12_gram755_right.bind (run row17503Orientation.signs 27 0xa920a21021a991a4a0929081a94192a09180a94091a490a2905292a1a98095802180a285908182a050a891a4a253a381a081a071a041) = box17503_12_gram757_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa920a21021a991a4a0929081a94192a09180a94091a490a2905292a1a98095802180a285908182a050a891a4a253a381a081a071a041 box17503_12_gram757_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa920a21021a991a4a0929081a94192a09180a94091a490a2905292a1a98095802180a2859081 box17503_12_gram757_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa920a21021a991a4a0929081a94192a09180a94091a4 box17503_12_gram757_run16_eq (box17503_12_gram757_run24_eq)))

def box17503_12_gram757 : Tree 11 := .close 27 0xa920a21021a991a4a0929081a94192a09180a94091a490a2905292a1a98095802180a285908182a050a891a4a253a381a081a071a041
private theorem box17503_12_gram757_checked : box17503_12_gram757.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram755_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram757_run (by decide +kernel)

def box17503_12_gram755 : Tree 11 := .split 22 0xa28592a482549081428091a4428142a18490a9804210321090814081218053a891a484a1a981a38170818031 1 10 (162524551325042) box17503_12_gram756 box17503_12_gram757
private theorem box17503_12_gram755_checked : box17503_12_gram755.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram754_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram755_run box17503_12_gram755_left_eq box17503_12_gram755_right_eq box17503_12_gram756_checked box17503_12_gram757_checked

private def box17503_12_gram758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram754_right.bind (run row17503Orientation.signs 8 0x849091a49081a98091a4a9819081904191a840818031))).map Grid.toRows)
private def box17503_12_gram758_run0 : Option (Grid 11) := box17503_12_gram758_run0Rows.map Grid.ofRows
private theorem box17503_12_gram758_run0_eq : (box17503_12_gram754_right.bind (run row17503Orientation.signs 8 0x849091a49081a98091a4a9819081904191a840818031)) = box17503_12_gram758_run0 := by decide +kernel

private def box17503_12_gram758_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram758_run0.bind (run row17503Orientation.signs 3 0x849091a49081))).map Grid.toRows)
private def box17503_12_gram758_run8 : Option (Grid 11) := box17503_12_gram758_run8Rows.map Grid.ofRows
private theorem box17503_12_gram758_run8_eq : (box17503_12_gram758_run0.bind (run row17503Orientation.signs 3 0x849091a49081)) = box17503_12_gram758_run8 := by decide +kernel

private theorem box17503_12_gram758_run : box17503_12_gram754_right.bind (run row17503Orientation.signs 11 0x849091a49081a98091a4a9819081904191a840818031) = box17503_12_gram758_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x849091a49081a98091a4a9819081904191a840818031 box17503_12_gram758_run0_eq (box17503_12_gram758_run8_eq)

private def box17503_12_gram758_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram758_run8 0 0 1 10 (162524551325042) false).map Grid.toRows)
private def box17503_12_gram758_left : Option (Grid 11) := box17503_12_gram758_leftRows.map Grid.ofRows
private theorem box17503_12_gram758_left_eq : splitChild? row17503Orientation.signs box17503_12_gram758_run8 0 0 1 10 (162524551325042) false = box17503_12_gram758_left := by decide +kernel

private def box17503_12_gram758_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram758_run8 0 0 1 10 (162524551325042) true).map Grid.toRows)
private def box17503_12_gram758_right : Option (Grid 11) := box17503_12_gram758_rightRows.map Grid.ofRows
private theorem box17503_12_gram758_right_eq : splitChild? row17503Orientation.signs box17503_12_gram758_run8 0 0 1 10 (162524551325042) true = box17503_12_gram758_right := by decide +kernel

private def box17503_12_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram758_left.bind (run row17503Orientation.signs 4 0xa041408151a484a1))).map Grid.toRows)
private def box17503_12_gram759_run0 : Option (Grid 11) := box17503_12_gram759_run0Rows.map Grid.ofRows
private theorem box17503_12_gram759_run0_eq : (box17503_12_gram758_left.bind (run row17503Orientation.signs 4 0xa041408151a484a1)) = box17503_12_gram759_run0 := by decide +kernel

private theorem box17503_12_gram759_run : box17503_12_gram758_left.bind (run row17503Orientation.signs 4 0xa041408151a484a1) = box17503_12_gram759_run0 :=
  box17503_12_gram759_run0_eq

private def box17503_12_gram759_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram759_run0 0 0 8 10 (-137670265682879) false).map Grid.toRows)
private def box17503_12_gram759_left : Option (Grid 11) := box17503_12_gram759_leftRows.map Grid.ofRows
private theorem box17503_12_gram759_left_eq : splitChild? row17503Orientation.signs box17503_12_gram759_run0 0 0 8 10 (-137670265682879) false = box17503_12_gram759_left := by decide +kernel

private def box17503_12_gram759_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram759_run0 0 0 8 10 (-137670265682879) true).map Grid.toRows)
private def box17503_12_gram759_right : Option (Grid 11) := box17503_12_gram759_rightRows.map Grid.ofRows
private theorem box17503_12_gram759_right_eq : splitChild? row17503Orientation.signs box17503_12_gram759_run0 0 0 8 10 (-137670265682879) true = box17503_12_gram759_right := by decide +kernel

private def box17503_12_gram760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram759_left.bind (run row17503Orientation.signs 8 0x429664926482645292a186718271726184904280218082404296619454a3a253659264526152905292a143814081849042809180218053a8519891a4825495a354a3a2536592905292a1a941a321849091803210905254a192a1a9802180a28591a4825495a3938143819081a98042804210218053a891a850a882a591a487a184a1a381a081a980))).map Grid.toRows)
private def box17503_12_gram760_run0 : Option (Grid 11) := box17503_12_gram760_run0Rows.map Grid.ofRows
private theorem box17503_12_gram760_run0_eq : (box17503_12_gram759_left.bind (run row17503Orientation.signs 8 0x429664926482645292a186718271726184904280218082404296619454a3a253659264526152905292a143814081849042809180218053a8519891a4825495a354a3a2536592905292a1a941a321849091803210905254a192a1a9802180a28591a4825495a3938143819081a98042804210218053a891a850a882a591a487a184a1a381a081a980)) = box17503_12_gram760_run0 := by decide +kernel

private def box17503_12_gram760_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram760_run0.bind (run row17503Orientation.signs 8 0x429664926482645292a186718271726184904280218082404296619454a3a253659264526152905292a143814081849042809180218053a8519891a4825495a354a3a2536592905292a1a941a321849091803210905254a192a1a9802180a28591a4825495a3938143819081a98042804210218053a891a8))).map Grid.toRows)
private def box17503_12_gram760_run8 : Option (Grid 11) := box17503_12_gram760_run8Rows.map Grid.ofRows
private theorem box17503_12_gram760_run8_eq : (box17503_12_gram760_run0.bind (run row17503Orientation.signs 8 0x429664926482645292a186718271726184904280218082404296619454a3a253659264526152905292a143814081849042809180218053a8519891a4825495a354a3a2536592905292a1a941a321849091803210905254a192a1a9802180a28591a4825495a3938143819081a98042804210218053a891a8)) = box17503_12_gram760_run8 := by decide +kernel

private def box17503_12_gram760_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram760_run8.bind (run row17503Orientation.signs 8 0x429664926482645292a186718271726184904280218082404296619454a3a253659264526152905292a143814081849042809180218053a8519891a4825495a354a3a2536592905292a1a941a321849091803210905254a192a1a9802180a28591a4825495a39381))).map Grid.toRows)
private def box17503_12_gram760_run16 : Option (Grid 11) := box17503_12_gram760_run16Rows.map Grid.ofRows
private theorem box17503_12_gram760_run16_eq : (box17503_12_gram760_run8.bind (run row17503Orientation.signs 8 0x429664926482645292a186718271726184904280218082404296619454a3a253659264526152905292a143814081849042809180218053a8519891a4825495a354a3a2536592905292a1a941a321849091803210905254a192a1a9802180a28591a4825495a39381)) = box17503_12_gram760_run16 := by decide +kernel

private def box17503_12_gram760_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram760_run16.bind (run row17503Orientation.signs 8 0x429664926482645292a186718271726184904280218082404296619454a3a253659264526152905292a143814081849042809180218053a8519891a4825495a354a3a2536592905292a1a941a321849091803210905254a1))).map Grid.toRows)
private def box17503_12_gram760_run24 : Option (Grid 11) := box17503_12_gram760_run24Rows.map Grid.ofRows
private theorem box17503_12_gram760_run24_eq : (box17503_12_gram760_run16.bind (run row17503Orientation.signs 8 0x429664926482645292a186718271726184904280218082404296619454a3a253659264526152905292a143814081849042809180218053a8519891a4825495a354a3a2536592905292a1a941a321849091803210905254a1)) = box17503_12_gram760_run24 := by decide +kernel

private def box17503_12_gram760_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram760_run24.bind (run row17503Orientation.signs 8 0x429664926482645292a186718271726184904280218082404296619454a3a253659264526152905292a143814081849042809180218053a8519891a4825495a354a3a25365929052))).map Grid.toRows)
private def box17503_12_gram760_run32 : Option (Grid 11) := box17503_12_gram760_run32Rows.map Grid.ofRows
private theorem box17503_12_gram760_run32_eq : (box17503_12_gram760_run24.bind (run row17503Orientation.signs 8 0x429664926482645292a186718271726184904280218082404296619454a3a253659264526152905292a143814081849042809180218053a8519891a4825495a354a3a25365929052)) = box17503_12_gram760_run32 := by decide +kernel

private def box17503_12_gram760_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram760_run32.bind (run row17503Orientation.signs 8 0x429664926482645292a186718271726184904280218082404296619454a3a253659264526152905292a143814081849042809180218053a8))).map Grid.toRows)
private def box17503_12_gram760_run40 : Option (Grid 11) := box17503_12_gram760_run40Rows.map Grid.ofRows
private theorem box17503_12_gram760_run40_eq : (box17503_12_gram760_run32.bind (run row17503Orientation.signs 8 0x429664926482645292a186718271726184904280218082404296619454a3a253659264526152905292a143814081849042809180218053a8)) = box17503_12_gram760_run40 := by decide +kernel

private def box17503_12_gram760_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram760_run40.bind (run row17503Orientation.signs 8 0x429664926482645292a186718271726184904280218082404296619454a3a2536592645261529052))).map Grid.toRows)
private def box17503_12_gram760_run48 : Option (Grid 11) := box17503_12_gram760_run48Rows.map Grid.ofRows
private theorem box17503_12_gram760_run48_eq : (box17503_12_gram760_run40.bind (run row17503Orientation.signs 8 0x429664926482645292a186718271726184904280218082404296619454a3a2536592645261529052)) = box17503_12_gram760_run48 := by decide +kernel

private def box17503_12_gram760_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram760_run48.bind (run row17503Orientation.signs 8 0x429664926482645292a18671827172618490428021808240))).map Grid.toRows)
private def box17503_12_gram760_run56 : Option (Grid 11) := box17503_12_gram760_run56Rows.map Grid.ofRows
private theorem box17503_12_gram760_run56_eq : (box17503_12_gram760_run48.bind (run row17503Orientation.signs 8 0x429664926482645292a18671827172618490428021808240)) = box17503_12_gram760_run56 := by decide +kernel

private def box17503_12_gram760_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram760_run56.bind (run row17503Orientation.signs 4 0x4296649264826452))).map Grid.toRows)
private def box17503_12_gram760_run64 : Option (Grid 11) := box17503_12_gram760_run64Rows.map Grid.ofRows
private theorem box17503_12_gram760_run64_eq : (box17503_12_gram760_run56.bind (run row17503Orientation.signs 4 0x4296649264826452)) = box17503_12_gram760_run64 := by decide +kernel

private theorem box17503_12_gram760_run : box17503_12_gram759_left.bind (run row17503Orientation.signs 68 0x429664926482645292a186718271726184904280218082404296619454a3a253659264526152905292a143814081849042809180218053a8519891a4825495a354a3a2536592905292a1a941a321849091803210905254a192a1a9802180a28591a4825495a3938143819081a98042804210218053a891a850a882a591a487a184a1a381a081a980) = box17503_12_gram760_run64 :=
  run_from_eq row17503Orientation.signs 8 60 0x429664926482645292a186718271726184904280218082404296619454a3a253659264526152905292a143814081849042809180218053a8519891a4825495a354a3a2536592905292a1a941a321849091803210905254a192a1a9802180a28591a4825495a3938143819081a98042804210218053a891a850a882a591a487a184a1a381a081a980 box17503_12_gram760_run0_eq (run_from_eq row17503Orientation.signs 8 52 0x429664926482645292a186718271726184904280218082404296619454a3a253659264526152905292a143814081849042809180218053a8519891a4825495a354a3a2536592905292a1a941a321849091803210905254a192a1a9802180a28591a4825495a3938143819081a98042804210218053a891a8 box17503_12_gram760_run8_eq (run_from_eq row17503Orientation.signs 8 44 0x429664926482645292a186718271726184904280218082404296619454a3a253659264526152905292a143814081849042809180218053a8519891a4825495a354a3a2536592905292a1a941a321849091803210905254a192a1a9802180a28591a4825495a39381 box17503_12_gram760_run16_eq (run_from_eq row17503Orientation.signs 8 36 0x429664926482645292a186718271726184904280218082404296619454a3a253659264526152905292a143814081849042809180218053a8519891a4825495a354a3a2536592905292a1a941a321849091803210905254a1 box17503_12_gram760_run24_eq (run_from_eq row17503Orientation.signs 8 28 0x429664926482645292a186718271726184904280218082404296619454a3a253659264526152905292a143814081849042809180218053a8519891a4825495a354a3a25365929052 box17503_12_gram760_run32_eq (run_from_eq row17503Orientation.signs 8 20 0x429664926482645292a186718271726184904280218082404296619454a3a253659264526152905292a143814081849042809180218053a8 box17503_12_gram760_run40_eq (run_from_eq row17503Orientation.signs 8 12 0x429664926482645292a186718271726184904280218082404296619454a3a2536592645261529052 box17503_12_gram760_run48_eq (run_from_eq row17503Orientation.signs 8 4 0x429664926482645292a18671827172618490428021808240 box17503_12_gram760_run56_eq (box17503_12_gram760_run64_eq))))))))

def box17503_12_gram760 : Tree 11 := .close 68 0x429664926482645292a186718271726184904280218082404296619454a3a253659264526152905292a143814081849042809180218053a8519891a4825495a354a3a2536592905292a1a941a321849091803210905254a192a1a9802180a28591a4825495a3938143819081a98042804210218053a891a850a882a591a487a184a1a381a081a980
private theorem box17503_12_gram760_checked : box17503_12_gram760.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram759_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram760_run (by decide +kernel)

private def box17503_12_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram759_right.bind (run row17503Orientation.signs 6 0x605254a151a850a884a1a081))).map Grid.toRows)
private def box17503_12_gram761_run0 : Option (Grid 11) := box17503_12_gram761_run0Rows.map Grid.ofRows
private theorem box17503_12_gram761_run0_eq : (box17503_12_gram759_right.bind (run row17503Orientation.signs 6 0x605254a151a850a884a1a081)) = box17503_12_gram761_run0 := by decide +kernel

private theorem box17503_12_gram761_run : box17503_12_gram759_right.bind (run row17503Orientation.signs 6 0x605254a151a850a884a1a081) = box17503_12_gram761_run0 :=
  box17503_12_gram761_run0_eq

private def box17503_12_gram761_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram761_run0 0 0 1 8 (91215015514883) false).map Grid.toRows)
private def box17503_12_gram761_left : Option (Grid 11) := box17503_12_gram761_leftRows.map Grid.ofRows
private theorem box17503_12_gram761_left_eq : splitChild? row17503Orientation.signs box17503_12_gram761_run0 0 0 1 8 (91215015514883) false = box17503_12_gram761_left := by decide +kernel

private def box17503_12_gram761_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram761_run0 0 0 1 8 (91215015514883) true).map Grid.toRows)
private def box17503_12_gram761_right : Option (Grid 11) := box17503_12_gram761_rightRows.map Grid.ofRows
private theorem box17503_12_gram761_right_eq : splitChild? row17503Orientation.signs box17503_12_gram761_run0 0 0 1 8 (91215015514883) true = box17503_12_gram761_right := by decide +kernel

private def box17503_12_gram762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram761_left.bind (run row17503Orientation.signs 8 0xa920a2859052928182a0a98095802180a285825484a192a14281a0819081425180312180))).map Grid.toRows)
private def box17503_12_gram762_run0 : Option (Grid 11) := box17503_12_gram762_run0Rows.map Grid.ofRows
private theorem box17503_12_gram762_run0_eq : (box17503_12_gram761_left.bind (run row17503Orientation.signs 8 0xa920a2859052928182a0a98095802180a285825484a192a14281a0819081425180312180)) = box17503_12_gram762_run0 := by decide +kernel

private def box17503_12_gram762_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram762_run0.bind (run row17503Orientation.signs 8 0xa920a2859052928182a0a98095802180a2858254))).map Grid.toRows)
private def box17503_12_gram762_run8 : Option (Grid 11) := box17503_12_gram762_run8Rows.map Grid.ofRows
private theorem box17503_12_gram762_run8_eq : (box17503_12_gram762_run0.bind (run row17503Orientation.signs 8 0xa920a2859052928182a0a98095802180a2858254)) = box17503_12_gram762_run8 := by decide +kernel

private def box17503_12_gram762_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram762_run8.bind (run row17503Orientation.signs 2 0xa920a285))).map Grid.toRows)
private def box17503_12_gram762_run16 : Option (Grid 11) := box17503_12_gram762_run16Rows.map Grid.ofRows
private theorem box17503_12_gram762_run16_eq : (box17503_12_gram762_run8.bind (run row17503Orientation.signs 2 0xa920a285)) = box17503_12_gram762_run16 := by decide +kernel

private theorem box17503_12_gram762_run : box17503_12_gram761_left.bind (run row17503Orientation.signs 18 0xa920a2859052928182a0a98095802180a285825484a192a14281a0819081425180312180) = box17503_12_gram762_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa920a2859052928182a0a98095802180a285825484a192a14281a0819081425180312180 box17503_12_gram762_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa920a2859052928182a0a98095802180a2858254 box17503_12_gram762_run8_eq (box17503_12_gram762_run16_eq))

def box17503_12_gram762 : Tree 11 := .close 18 0xa920a2859052928182a0a98095802180a285825484a192a14281a0819081425180312180
private theorem box17503_12_gram762_checked : box17503_12_gram762.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram761_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram762_run (by decide +kernel)

private def box17503_12_gram763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram761_right.bind (run row17503Orientation.signs 8 0xa1422180824084204296a28592a1428182a042a0a9806480218091a884a1a081908140818031))).map Grid.toRows)
private def box17503_12_gram763_run0 : Option (Grid 11) := box17503_12_gram763_run0Rows.map Grid.ofRows
private theorem box17503_12_gram763_run0_eq : (box17503_12_gram761_right.bind (run row17503Orientation.signs 8 0xa1422180824084204296a28592a1428182a042a0a9806480218091a884a1a081908140818031)) = box17503_12_gram763_run0 := by decide +kernel

private def box17503_12_gram763_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram763_run0.bind (run row17503Orientation.signs 8 0xa1422180824084204296a28592a1428182a042a0a980))).map Grid.toRows)
private def box17503_12_gram763_run8 : Option (Grid 11) := box17503_12_gram763_run8Rows.map Grid.ofRows
private theorem box17503_12_gram763_run8_eq : (box17503_12_gram763_run0.bind (run row17503Orientation.signs 8 0xa1422180824084204296a28592a1428182a042a0a980)) = box17503_12_gram763_run8 := by decide +kernel

private def box17503_12_gram763_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram763_run8.bind (run row17503Orientation.signs 3 0xa14221808240))).map Grid.toRows)
private def box17503_12_gram763_run16 : Option (Grid 11) := box17503_12_gram763_run16Rows.map Grid.ofRows
private theorem box17503_12_gram763_run16_eq : (box17503_12_gram763_run8.bind (run row17503Orientation.signs 3 0xa14221808240)) = box17503_12_gram763_run16 := by decide +kernel

private theorem box17503_12_gram763_run : box17503_12_gram761_right.bind (run row17503Orientation.signs 19 0xa1422180824084204296a28592a1428182a042a0a9806480218091a884a1a081908140818031) = box17503_12_gram763_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa1422180824084204296a28592a1428182a042a0a9806480218091a884a1a081908140818031 box17503_12_gram763_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa1422180824084204296a28592a1428182a042a0a980 box17503_12_gram763_run8_eq (box17503_12_gram763_run16_eq))

def box17503_12_gram763 : Tree 11 := .close 19 0xa1422180824084204296a28592a1428182a042a0a9806480218091a884a1a081908140818031
private theorem box17503_12_gram763_checked : box17503_12_gram763.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram761_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram763_run (by decide +kernel)

def box17503_12_gram761 : Tree 11 := .split 6 0x605254a151a850a884a1a081 1 8 (91215015514883) box17503_12_gram762 box17503_12_gram763
private theorem box17503_12_gram761_checked : box17503_12_gram761.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram759_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram761_run box17503_12_gram761_left_eq box17503_12_gram761_right_eq box17503_12_gram762_checked box17503_12_gram763_checked

def box17503_12_gram759 : Tree 11 := .split 4 0xa041408151a484a1 8 10 (-137670265682879) box17503_12_gram760 box17503_12_gram761
private theorem box17503_12_gram759_checked : box17503_12_gram759.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram758_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram759_run box17503_12_gram759_left_eq box17503_12_gram759_right_eq box17503_12_gram760_checked box17503_12_gram761_checked

private def box17503_12_gram764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram758_right.bind (run row17503Orientation.signs 8 0xa0418490504354a143819081408153a891a451a487a184a1a381a081))).map Grid.toRows)
private def box17503_12_gram764_run0 : Option (Grid 11) := box17503_12_gram764_run0Rows.map Grid.ofRows
private theorem box17503_12_gram764_run0_eq : (box17503_12_gram758_right.bind (run row17503Orientation.signs 8 0xa0418490504354a143819081408153a891a451a487a184a1a381a081)) = box17503_12_gram764_run0 := by decide +kernel

private def box17503_12_gram764_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram764_run0.bind (run row17503Orientation.signs 6 0xa0418490504354a143819081))).map Grid.toRows)
private def box17503_12_gram764_run8 : Option (Grid 11) := box17503_12_gram764_run8Rows.map Grid.ofRows
private theorem box17503_12_gram764_run8_eq : (box17503_12_gram764_run0.bind (run row17503Orientation.signs 6 0xa0418490504354a143819081)) = box17503_12_gram764_run8 := by decide +kernel

private theorem box17503_12_gram764_run : box17503_12_gram758_right.bind (run row17503Orientation.signs 14 0xa0418490504354a143819081408153a891a451a487a184a1a381a081) = box17503_12_gram764_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa0418490504354a143819081408153a891a451a487a184a1a381a081 box17503_12_gram764_run0_eq (box17503_12_gram764_run8_eq)

private def box17503_12_gram764_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram764_run8 0 0 8 10 (-137670265682879) false).map Grid.toRows)
private def box17503_12_gram764_left : Option (Grid 11) := box17503_12_gram764_leftRows.map Grid.ofRows
private theorem box17503_12_gram764_left_eq : splitChild? row17503Orientation.signs box17503_12_gram764_run8 0 0 8 10 (-137670265682879) false = box17503_12_gram764_left := by decide +kernel

private def box17503_12_gram764_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram764_run8 0 0 8 10 (-137670265682879) true).map Grid.toRows)
private def box17503_12_gram764_right : Option (Grid 11) := box17503_12_gram764_rightRows.map Grid.ofRows
private theorem box17503_12_gram764_right_eq : splitChild? row17503Orientation.signs box17503_12_gram764_run8 0 0 8 10 (-137670265682879) true = box17503_12_gram764_right := by decide +kernel

private def box17503_12_gram765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram764_left.bind (run row17503Orientation.signs 8 0x8291928121808240429691a4928142814251a9416480218091a851a886a782a554a387a1a381))).map Grid.toRows)
private def box17503_12_gram765_run0 : Option (Grid 11) := box17503_12_gram765_run0Rows.map Grid.ofRows
private theorem box17503_12_gram765_run0_eq : (box17503_12_gram764_left.bind (run row17503Orientation.signs 8 0x8291928121808240429691a4928142814251a9416480218091a851a886a782a554a387a1a381)) = box17503_12_gram765_run0 := by decide +kernel

private def box17503_12_gram765_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram765_run0.bind (run row17503Orientation.signs 8 0x8291928121808240429691a4928142814251a9416480))).map Grid.toRows)
private def box17503_12_gram765_run8 : Option (Grid 11) := box17503_12_gram765_run8Rows.map Grid.ofRows
private theorem box17503_12_gram765_run8_eq : (box17503_12_gram765_run0.bind (run row17503Orientation.signs 8 0x8291928121808240429691a4928142814251a9416480)) = box17503_12_gram765_run8 := by decide +kernel

private def box17503_12_gram765_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram765_run8.bind (run row17503Orientation.signs 3 0x829192812180))).map Grid.toRows)
private def box17503_12_gram765_run16 : Option (Grid 11) := box17503_12_gram765_run16Rows.map Grid.ofRows
private theorem box17503_12_gram765_run16_eq : (box17503_12_gram765_run8.bind (run row17503Orientation.signs 3 0x829192812180)) = box17503_12_gram765_run16 := by decide +kernel

private theorem box17503_12_gram765_run : box17503_12_gram764_left.bind (run row17503Orientation.signs 19 0x8291928121808240429691a4928142814251a9416480218091a851a886a782a554a387a1a381) = box17503_12_gram765_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x8291928121808240429691a4928142814251a9416480218091a851a886a782a554a387a1a381 box17503_12_gram765_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x8291928121808240429691a4928142814251a9416480 box17503_12_gram765_run8_eq (box17503_12_gram765_run16_eq))

def box17503_12_gram765 : Tree 11 := .close 19 0x8291928121808240429691a4928142814251a9416480218091a851a886a782a554a387a1a381
private theorem box17503_12_gram765_checked : box17503_12_gram765.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram764_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram765_run (by decide +kernel)

private def box17503_12_gram766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram764_right.bind (run row17503Orientation.signs 8 0x51a454a3605253a851a850a886a7a381))).map Grid.toRows)
private def box17503_12_gram766_run0 : Option (Grid 11) := box17503_12_gram766_run0Rows.map Grid.ofRows
private theorem box17503_12_gram766_run0_eq : (box17503_12_gram764_right.bind (run row17503Orientation.signs 8 0x51a454a3605253a851a850a886a7a381)) = box17503_12_gram766_run0 := by decide +kernel

private theorem box17503_12_gram766_run : box17503_12_gram764_right.bind (run row17503Orientation.signs 8 0x51a454a3605253a851a850a886a7a381) = box17503_12_gram766_run0 :=
  box17503_12_gram766_run0_eq

private def box17503_12_gram766_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram766_run0 0 0 1 8 (91215015514883) false).map Grid.toRows)
private def box17503_12_gram766_left : Option (Grid 11) := box17503_12_gram766_leftRows.map Grid.ofRows
private theorem box17503_12_gram766_left_eq : splitChild? row17503Orientation.signs box17503_12_gram766_run0 0 0 1 8 (91215015514883) false = box17503_12_gram766_left := by decide +kernel

private def box17503_12_gram766_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram766_run0 0 0 1 8 (91215015514883) true).map Grid.toRows)
private def box17503_12_gram766_right : Option (Grid 11) := box17503_12_gram766_rightRows.map Grid.ofRows
private theorem box17503_12_gram766_right_eq : splitChild? row17503Orientation.signs box17503_12_gram766_run0 0 0 1 8 (91215015514883) true = box17503_12_gram766_right := by decide +kernel

private def box17503_12_gram767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram766_left.bind (run row17503Orientation.signs 8 0xa42121808240842021a94296a28591a49281408182a0a9806480a285825484a192a14281a08190814081425180312180))).map Grid.toRows)
private def box17503_12_gram767_run0 : Option (Grid 11) := box17503_12_gram767_run0Rows.map Grid.ofRows
private theorem box17503_12_gram767_run0_eq : (box17503_12_gram766_left.bind (run row17503Orientation.signs 8 0xa42121808240842021a94296a28591a49281408182a0a9806480a285825484a192a14281a08190814081425180312180)) = box17503_12_gram767_run0 := by decide +kernel

private def box17503_12_gram767_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram767_run0.bind (run row17503Orientation.signs 8 0xa42121808240842021a94296a28591a49281408182a0a9806480a285825484a1))).map Grid.toRows)
private def box17503_12_gram767_run8 : Option (Grid 11) := box17503_12_gram767_run8Rows.map Grid.ofRows
private theorem box17503_12_gram767_run8_eq : (box17503_12_gram767_run0.bind (run row17503Orientation.signs 8 0xa42121808240842021a94296a28591a49281408182a0a9806480a285825484a1)) = box17503_12_gram767_run8 := by decide +kernel

private def box17503_12_gram767_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram767_run8.bind (run row17503Orientation.signs 8 0xa42121808240842021a94296a28591a4))).map Grid.toRows)
private def box17503_12_gram767_run16 : Option (Grid 11) := box17503_12_gram767_run16Rows.map Grid.ofRows
private theorem box17503_12_gram767_run16_eq : (box17503_12_gram767_run8.bind (run row17503Orientation.signs 8 0xa42121808240842021a94296a28591a4)) = box17503_12_gram767_run16 := by decide +kernel

private theorem box17503_12_gram767_run : box17503_12_gram766_left.bind (run row17503Orientation.signs 24 0xa42121808240842021a94296a28591a49281408182a0a9806480a285825484a192a14281a08190814081425180312180) = box17503_12_gram767_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa42121808240842021a94296a28591a49281408182a0a9806480a285825484a192a14281a08190814081425180312180 box17503_12_gram767_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa42121808240842021a94296a28591a49281408182a0a9806480a285825484a1 box17503_12_gram767_run8_eq (box17503_12_gram767_run16_eq))

def box17503_12_gram767 : Tree 11 := .close 24 0xa42121808240842021a94296a28591a49281408182a0a9806480a285825484a192a14281a08190814081425180312180
private theorem box17503_12_gram767_checked : box17503_12_gram767.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram766_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram767_run (by decide +kernel)

private def box17503_12_gram768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram766_right.bind (run row17503Orientation.signs 8 0x98418420429692a14281408142518490a9806480218091a886a791a487a184a1a981a081908140818031))).map Grid.toRows)
private def box17503_12_gram768_run0 : Option (Grid 11) := box17503_12_gram768_run0Rows.map Grid.ofRows
private theorem box17503_12_gram768_run0_eq : (box17503_12_gram766_right.bind (run row17503Orientation.signs 8 0x98418420429692a14281408142518490a9806480218091a886a791a487a184a1a981a081908140818031)) = box17503_12_gram768_run0 := by decide +kernel

private def box17503_12_gram768_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram768_run0.bind (run row17503Orientation.signs 8 0x98418420429692a14281408142518490a9806480218091a886a7))).map Grid.toRows)
private def box17503_12_gram768_run8 : Option (Grid 11) := box17503_12_gram768_run8Rows.map Grid.ofRows
private theorem box17503_12_gram768_run8_eq : (box17503_12_gram768_run0.bind (run row17503Orientation.signs 8 0x98418420429692a14281408142518490a9806480218091a886a7)) = box17503_12_gram768_run8 := by decide +kernel

private def box17503_12_gram768_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram768_run8.bind (run row17503Orientation.signs 5 0x98418420429692a14281))).map Grid.toRows)
private def box17503_12_gram768_run16 : Option (Grid 11) := box17503_12_gram768_run16Rows.map Grid.ofRows
private theorem box17503_12_gram768_run16_eq : (box17503_12_gram768_run8.bind (run row17503Orientation.signs 5 0x98418420429692a14281)) = box17503_12_gram768_run16 := by decide +kernel

private theorem box17503_12_gram768_run : box17503_12_gram766_right.bind (run row17503Orientation.signs 21 0x98418420429692a14281408142518490a9806480218091a886a791a487a184a1a981a081908140818031) = box17503_12_gram768_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x98418420429692a14281408142518490a9806480218091a886a791a487a184a1a981a081908140818031 box17503_12_gram768_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x98418420429692a14281408142518490a9806480218091a886a7 box17503_12_gram768_run8_eq (box17503_12_gram768_run16_eq))

def box17503_12_gram768 : Tree 11 := .close 21 0x98418420429692a14281408142518490a9806480218091a886a791a487a184a1a981a081908140818031
private theorem box17503_12_gram768_checked : box17503_12_gram768.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram766_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram768_run (by decide +kernel)

def box17503_12_gram766 : Tree 11 := .split 8 0x51a454a3605253a851a850a886a7a381 1 8 (91215015514883) box17503_12_gram767 box17503_12_gram768
private theorem box17503_12_gram766_checked : box17503_12_gram766.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram764_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram766_run box17503_12_gram766_left_eq box17503_12_gram766_right_eq box17503_12_gram767_checked box17503_12_gram768_checked

def box17503_12_gram764 : Tree 11 := .split 14 0xa0418490504354a143819081408153a891a451a487a184a1a381a081 8 10 (-137670265682879) box17503_12_gram765 box17503_12_gram766
private theorem box17503_12_gram764_checked : box17503_12_gram764.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram758_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram764_run box17503_12_gram764_left_eq box17503_12_gram764_right_eq box17503_12_gram765_checked box17503_12_gram766_checked

def box17503_12_gram758 : Tree 11 := .split 11 0x849091a49081a98091a4a9819081904191a840818031 1 10 (162524551325042) box17503_12_gram759 box17503_12_gram764
private theorem box17503_12_gram758_checked : box17503_12_gram758.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram754_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram758_run box17503_12_gram758_left_eq box17503_12_gram758_right_eq box17503_12_gram759_checked box17503_12_gram764_checked

def box17503_12_gram754 : Tree 11 := .split 6 0x904191a4408182a5a28584a1 1 8 (79149352817838) box17503_12_gram755 box17503_12_gram758
private theorem box17503_12_gram754_checked : box17503_12_gram754.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram753_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram754_run box17503_12_gram754_left_eq box17503_12_gram754_right_eq box17503_12_gram755_checked box17503_12_gram758_checked

private theorem box17503_12_gram769_run : box17503_12_gram753_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram753_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram753_right

private def box17503_12_gram769_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram753_right 0 0 1 8 (79149352817838) false).map Grid.toRows)
private def box17503_12_gram769_left : Option (Grid 11) := box17503_12_gram769_leftRows.map Grid.ofRows
private theorem box17503_12_gram769_left_eq : splitChild? row17503Orientation.signs box17503_12_gram753_right 0 0 1 8 (79149352817838) false = box17503_12_gram769_left := by decide +kernel

private def box17503_12_gram769_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram753_right 0 0 1 8 (79149352817838) true).map Grid.toRows)
private def box17503_12_gram769_right : Option (Grid 11) := box17503_12_gram769_rightRows.map Grid.ofRows
private theorem box17503_12_gram769_right_eq : splitChild? row17503Orientation.signs box17503_12_gram753_right 0 0 1 8 (79149352817838) true = box17503_12_gram769_right := by decide +kernel

private def box17503_12_gram770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram769_left.bind (run row17503Orientation.signs 8 0x9081918484a0a0814081a071904191a484a17081408187318031))).map Grid.toRows)
private def box17503_12_gram770_run0 : Option (Grid 11) := box17503_12_gram770_run0Rows.map Grid.ofRows
private theorem box17503_12_gram770_run0_eq : (box17503_12_gram769_left.bind (run row17503Orientation.signs 8 0x9081918484a0a0814081a071904191a484a17081408187318031)) = box17503_12_gram770_run0 := by decide +kernel

private def box17503_12_gram770_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram770_run0.bind (run row17503Orientation.signs 5 0x9081918484a0a0814081))).map Grid.toRows)
private def box17503_12_gram770_run8 : Option (Grid 11) := box17503_12_gram770_run8Rows.map Grid.ofRows
private theorem box17503_12_gram770_run8_eq : (box17503_12_gram770_run0.bind (run row17503Orientation.signs 5 0x9081918484a0a0814081)) = box17503_12_gram770_run8 := by decide +kernel

private theorem box17503_12_gram770_run : box17503_12_gram769_left.bind (run row17503Orientation.signs 13 0x9081918484a0a0814081a071904191a484a17081408187318031) = box17503_12_gram770_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x9081918484a0a0814081a071904191a484a17081408187318031 box17503_12_gram770_run0_eq (box17503_12_gram770_run8_eq)

private def box17503_12_gram770_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram770_run8 0 0 1 10 (162524551325042) false).map Grid.toRows)
private def box17503_12_gram770_left : Option (Grid 11) := box17503_12_gram770_leftRows.map Grid.ofRows
private theorem box17503_12_gram770_left_eq : splitChild? row17503Orientation.signs box17503_12_gram770_run8 0 0 1 10 (162524551325042) false = box17503_12_gram770_left := by decide +kernel

private def box17503_12_gram770_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram770_run8 0 0 1 10 (162524551325042) true).map Grid.toRows)
private def box17503_12_gram770_right : Option (Grid 11) := box17503_12_gram770_rightRows.map Grid.ofRows
private theorem box17503_12_gram770_right_eq : splitChild? row17503Orientation.signs box17503_12_gram770_run8 0 0 1 10 (162524551325042) true = box17503_12_gram770_right := by decide +kernel

private def box17503_12_gram771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram770_left.bind (run row17503Orientation.signs 2 0x4081a081))).map Grid.toRows)
private def box17503_12_gram771_run0 : Option (Grid 11) := box17503_12_gram771_run0Rows.map Grid.ofRows
private theorem box17503_12_gram771_run0_eq : (box17503_12_gram770_left.bind (run row17503Orientation.signs 2 0x4081a081)) = box17503_12_gram771_run0 := by decide +kernel

private theorem box17503_12_gram771_run : box17503_12_gram770_left.bind (run row17503Orientation.signs 2 0x4081a081) = box17503_12_gram771_run0 :=
  box17503_12_gram771_run0_eq

private def box17503_12_gram771_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram771_run0 0 0 8 10 (-112815980040714) false).map Grid.toRows)
private def box17503_12_gram771_left : Option (Grid 11) := box17503_12_gram771_leftRows.map Grid.ofRows
private theorem box17503_12_gram771_left_eq : splitChild? row17503Orientation.signs box17503_12_gram771_run0 0 0 8 10 (-112815980040714) false = box17503_12_gram771_left := by decide +kernel

private def box17503_12_gram771_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram771_run0 0 0 8 10 (-112815980040714) true).map Grid.toRows)
private def box17503_12_gram771_right : Option (Grid 11) := box17503_12_gram771_rightRows.map Grid.ofRows
private theorem box17503_12_gram771_right_eq : splitChild? row17503Orientation.signs box17503_12_gram771_run0 0 0 8 10 (-112815980040714) true = box17503_12_gram771_right := by decide +kernel

private def box17503_12_gram772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram771_left.bind (run row17503Orientation.signs 8 0xa92121a0a94021a99076a2859184908460529781408184a082a0a25070a850a8408184a0a980))).map Grid.toRows)
private def box17503_12_gram772_run0 : Option (Grid 11) := box17503_12_gram772_run0Rows.map Grid.ofRows
private theorem box17503_12_gram772_run0_eq : (box17503_12_gram771_left.bind (run row17503Orientation.signs 8 0xa92121a0a94021a99076a2859184908460529781408184a082a0a25070a850a8408184a0a980)) = box17503_12_gram772_run0 := by decide +kernel

private def box17503_12_gram772_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram772_run0.bind (run row17503Orientation.signs 8 0xa92121a0a94021a99076a28591849084605297814081))).map Grid.toRows)
private def box17503_12_gram772_run8 : Option (Grid 11) := box17503_12_gram772_run8Rows.map Grid.ofRows
private theorem box17503_12_gram772_run8_eq : (box17503_12_gram772_run0.bind (run row17503Orientation.signs 8 0xa92121a0a94021a99076a28591849084605297814081)) = box17503_12_gram772_run8 := by decide +kernel

private def box17503_12_gram772_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram772_run8.bind (run row17503Orientation.signs 3 0xa92121a0a940))).map Grid.toRows)
private def box17503_12_gram772_run16 : Option (Grid 11) := box17503_12_gram772_run16Rows.map Grid.ofRows
private theorem box17503_12_gram772_run16_eq : (box17503_12_gram772_run8.bind (run row17503Orientation.signs 3 0xa92121a0a940)) = box17503_12_gram772_run16 := by decide +kernel

private theorem box17503_12_gram772_run : box17503_12_gram771_left.bind (run row17503Orientation.signs 19 0xa92121a0a94021a99076a2859184908460529781408184a082a0a25070a850a8408184a0a980) = box17503_12_gram772_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa92121a0a94021a99076a2859184908460529781408184a082a0a25070a850a8408184a0a980 box17503_12_gram772_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa92121a0a94021a99076a28591849084605297814081 box17503_12_gram772_run8_eq (box17503_12_gram772_run16_eq))

def box17503_12_gram772 : Tree 11 := .close 19 0xa92121a0a94021a99076a2859184908460529781408184a082a0a25070a850a8408184a0a980
private theorem box17503_12_gram772_checked : box17503_12_gram772.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram771_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram772_run (by decide +kernel)

private def box17503_12_gram773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram771_right.bind (run row17503Orientation.signs 8 0x905292819081923182a032a021a0958050a8a285938491844381a08184a082a0))).map Grid.toRows)
private def box17503_12_gram773_run0 : Option (Grid 11) := box17503_12_gram773_run0Rows.map Grid.ofRows
private theorem box17503_12_gram773_run0_eq : (box17503_12_gram771_right.bind (run row17503Orientation.signs 8 0x905292819081923182a032a021a0958050a8a285938491844381a08184a082a0)) = box17503_12_gram773_run0 := by decide +kernel

private def box17503_12_gram773_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram773_run0.bind (run row17503Orientation.signs 8 0x905292819081923182a032a021a09580))).map Grid.toRows)
private def box17503_12_gram773_run8 : Option (Grid 11) := box17503_12_gram773_run8Rows.map Grid.ofRows
private theorem box17503_12_gram773_run8_eq : (box17503_12_gram773_run0.bind (run row17503Orientation.signs 8 0x905292819081923182a032a021a09580)) = box17503_12_gram773_run8 := by decide +kernel

private theorem box17503_12_gram773_run : box17503_12_gram771_right.bind (run row17503Orientation.signs 16 0x905292819081923182a032a021a0958050a8a285938491844381a08184a082a0) = box17503_12_gram773_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x905292819081923182a032a021a0958050a8a285938491844381a08184a082a0 box17503_12_gram773_run0_eq (box17503_12_gram773_run8_eq)

def box17503_12_gram773 : Tree 11 := .close 16 0x905292819081923182a032a021a0958050a8a285938491844381a08184a082a0
private theorem box17503_12_gram773_checked : box17503_12_gram773.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram771_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram773_run (by decide +kernel)

def box17503_12_gram771 : Tree 11 := .split 2 0x4081a081 8 10 (-112815980040714) box17503_12_gram772 box17503_12_gram773
private theorem box17503_12_gram771_checked : box17503_12_gram771.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram770_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram771_run box17503_12_gram771_left_eq box17503_12_gram771_right_eq box17503_12_gram772_checked box17503_12_gram773_checked

private def box17503_12_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram770_right.bind (run row17503Orientation.signs 8 0xa940a920a285905292a1908182a021a0a2859184408184a082a0a9809580a25050a8a041))).map Grid.toRows)
private def box17503_12_gram774_run0 : Option (Grid 11) := box17503_12_gram774_run0Rows.map Grid.ofRows
private theorem box17503_12_gram774_run0_eq : (box17503_12_gram770_right.bind (run row17503Orientation.signs 8 0xa940a920a285905292a1908182a021a0a2859184408184a082a0a9809580a25050a8a041)) = box17503_12_gram774_run0 := by decide +kernel

private def box17503_12_gram774_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram774_run0.bind (run row17503Orientation.signs 8 0xa940a920a285905292a1908182a021a0a2859184))).map Grid.toRows)
private def box17503_12_gram774_run8 : Option (Grid 11) := box17503_12_gram774_run8Rows.map Grid.ofRows
private theorem box17503_12_gram774_run8_eq : (box17503_12_gram774_run0.bind (run row17503Orientation.signs 8 0xa940a920a285905292a1908182a021a0a2859184)) = box17503_12_gram774_run8 := by decide +kernel

private def box17503_12_gram774_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram774_run8.bind (run row17503Orientation.signs 2 0xa940a920))).map Grid.toRows)
private def box17503_12_gram774_run16 : Option (Grid 11) := box17503_12_gram774_run16Rows.map Grid.ofRows
private theorem box17503_12_gram774_run16_eq : (box17503_12_gram774_run8.bind (run row17503Orientation.signs 2 0xa940a920)) = box17503_12_gram774_run16 := by decide +kernel

private theorem box17503_12_gram774_run : box17503_12_gram770_right.bind (run row17503Orientation.signs 18 0xa940a920a285905292a1908182a021a0a2859184408184a082a0a9809580a25050a8a041) = box17503_12_gram774_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa940a920a285905292a1908182a021a0a2859184408184a082a0a9809580a25050a8a041 box17503_12_gram774_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa940a920a285905292a1908182a021a0a2859184 box17503_12_gram774_run8_eq (box17503_12_gram774_run16_eq))

def box17503_12_gram774 : Tree 11 := .close 18 0xa940a920a285905292a1908182a021a0a2859184408184a082a0a9809580a25050a8a041
private theorem box17503_12_gram774_checked : box17503_12_gram774.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram770_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram774_run (by decide +kernel)

def box17503_12_gram770 : Tree 11 := .split 13 0x9081918484a0a0814081a071904191a484a17081408187318031 1 10 (162524551325042) box17503_12_gram771 box17503_12_gram774
private theorem box17503_12_gram770_checked : box17503_12_gram770.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram769_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram770_run box17503_12_gram770_left_eq box17503_12_gram770_right_eq box17503_12_gram771_checked box17503_12_gram774_checked

private def box17503_12_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram769_right.bind (run row17503Orientation.signs 7 0x904191a4a981408191a484a18031))).map Grid.toRows)
private def box17503_12_gram775_run0 : Option (Grid 11) := box17503_12_gram775_run0Rows.map Grid.ofRows
private theorem box17503_12_gram775_run0_eq : (box17503_12_gram769_right.bind (run row17503Orientation.signs 7 0x904191a4a981408191a484a18031)) = box17503_12_gram775_run0 := by decide +kernel

private theorem box17503_12_gram775_run : box17503_12_gram769_right.bind (run row17503Orientation.signs 7 0x904191a4a981408191a484a18031) = box17503_12_gram775_run0 :=
  box17503_12_gram775_run0_eq

private def box17503_12_gram775_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram775_run0 0 0 1 10 (162524551325042) false).map Grid.toRows)
private def box17503_12_gram775_left : Option (Grid 11) := box17503_12_gram775_leftRows.map Grid.ofRows
private theorem box17503_12_gram775_left_eq : splitChild? row17503Orientation.signs box17503_12_gram775_run0 0 0 1 10 (162524551325042) false = box17503_12_gram775_left := by decide +kernel

private def box17503_12_gram775_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram775_run0 0 0 1 10 (162524551325042) true).map Grid.toRows)
private def box17503_12_gram775_right : Option (Grid 11) := box17503_12_gram775_rightRows.map Grid.ofRows
private theorem box17503_12_gram775_right_eq : splitChild? row17503Orientation.signs box17503_12_gram775_run0 0 0 1 10 (162524551325042) true = box17503_12_gram775_right := by decide +kernel

private def box17503_12_gram776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram775_left.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_12_gram776_run0 : Option (Grid 11) := box17503_12_gram776_run0Rows.map Grid.ofRows
private theorem box17503_12_gram776_run0_eq : (box17503_12_gram775_left.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_12_gram776_run0 := by decide +kernel

private theorem box17503_12_gram776_run : box17503_12_gram775_left.bind (run row17503Orientation.signs 1 0x51a4) = box17503_12_gram776_run0 :=
  box17503_12_gram776_run0_eq

private def box17503_12_gram776_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram776_run0 0 0 8 10 (-112815980040714) false).map Grid.toRows)
private def box17503_12_gram776_left : Option (Grid 11) := box17503_12_gram776_leftRows.map Grid.ofRows
private theorem box17503_12_gram776_left_eq : splitChild? row17503Orientation.signs box17503_12_gram776_run0 0 0 8 10 (-112815980040714) false = box17503_12_gram776_left := by decide +kernel

private def box17503_12_gram776_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram776_run0 0 0 8 10 (-112815980040714) true).map Grid.toRows)
private def box17503_12_gram776_right : Option (Grid 11) := box17503_12_gram776_rightRows.map Grid.ofRows
private theorem box17503_12_gram776_right_eq : splitChild? row17503Orientation.signs box17503_12_gram776_run0 0 0 8 10 (-112815980040714) true = box17503_12_gram776_right := by decide +kernel

private def box17503_12_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram776_left.bind (run row17503Orientation.signs 1 0x82a5))).map Grid.toRows)
private def box17503_12_gram777_run0 : Option (Grid 11) := box17503_12_gram777_run0Rows.map Grid.ofRows
private theorem box17503_12_gram777_run0_eq : (box17503_12_gram776_left.bind (run row17503Orientation.signs 1 0x82a5)) = box17503_12_gram777_run0 := by decide +kernel

private theorem box17503_12_gram777_run : box17503_12_gram776_left.bind (run row17503Orientation.signs 1 0x82a5) = box17503_12_gram777_run0 :=
  box17503_12_gram777_run0_eq

private def box17503_12_gram777_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram777_run0 0 0 1 8 (91215015514883) false).map Grid.toRows)
private def box17503_12_gram777_left : Option (Grid 11) := box17503_12_gram777_leftRows.map Grid.ofRows
private theorem box17503_12_gram777_left_eq : splitChild? row17503Orientation.signs box17503_12_gram777_run0 0 0 1 8 (91215015514883) false = box17503_12_gram777_left := by decide +kernel

private def box17503_12_gram777_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram777_run0 0 0 1 8 (91215015514883) true).map Grid.toRows)
private def box17503_12_gram777_right : Option (Grid 11) := box17503_12_gram777_rightRows.map Grid.ofRows
private theorem box17503_12_gram777_right_eq : splitChild? row17503Orientation.signs box17503_12_gram777_run0 0 0 1 8 (91215015514883) true = box17503_12_gram777_right := by decide +kernel

private def box17503_12_gram778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram777_left.bind (run row17503Orientation.signs 8 0x905292a19081a92195802180821021a9a285918484a082a0a9802180a250215051a850a8a081908140818031))).map Grid.toRows)
private def box17503_12_gram778_run0 : Option (Grid 11) := box17503_12_gram778_run0Rows.map Grid.ofRows
private theorem box17503_12_gram778_run0_eq : (box17503_12_gram777_left.bind (run row17503Orientation.signs 8 0x905292a19081a92195802180821021a9a285918484a082a0a9802180a250215051a850a8a081908140818031)) = box17503_12_gram778_run0 := by decide +kernel

private def box17503_12_gram778_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram778_run0.bind (run row17503Orientation.signs 8 0x905292a19081a92195802180821021a9a285918484a082a0a9802180))).map Grid.toRows)
private def box17503_12_gram778_run8 : Option (Grid 11) := box17503_12_gram778_run8Rows.map Grid.ofRows
private theorem box17503_12_gram778_run8_eq : (box17503_12_gram778_run0.bind (run row17503Orientation.signs 8 0x905292a19081a92195802180821021a9a285918484a082a0a9802180)) = box17503_12_gram778_run8 := by decide +kernel

private def box17503_12_gram778_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram778_run8.bind (run row17503Orientation.signs 6 0x905292a19081a92195802180))).map Grid.toRows)
private def box17503_12_gram778_run16 : Option (Grid 11) := box17503_12_gram778_run16Rows.map Grid.ofRows
private theorem box17503_12_gram778_run16_eq : (box17503_12_gram778_run8.bind (run row17503Orientation.signs 6 0x905292a19081a92195802180)) = box17503_12_gram778_run16 := by decide +kernel

private theorem box17503_12_gram778_run : box17503_12_gram777_left.bind (run row17503Orientation.signs 22 0x905292a19081a92195802180821021a9a285918484a082a0a9802180a250215051a850a8a081908140818031) = box17503_12_gram778_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x905292a19081a92195802180821021a9a285918484a082a0a9802180a250215051a850a8a081908140818031 box17503_12_gram778_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x905292a19081a92195802180821021a9a285918484a082a0a9802180 box17503_12_gram778_run8_eq (box17503_12_gram778_run16_eq))

def box17503_12_gram778 : Tree 11 := .close 22 0x905292a19081a92195802180821021a9a285918484a082a0a9802180a250215051a850a8a081908140818031
private theorem box17503_12_gram778_checked : box17503_12_gram778.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram777_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram778_run (by decide +kernel)

private def box17503_12_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram777_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1408184a02180a28582a0a9809580a250215051a850a8a08190818031))).map Grid.toRows)
private def box17503_12_gram779_run0 : Option (Grid 11) := box17503_12_gram779_run0Rows.map Grid.ofRows
private theorem box17503_12_gram779_run0_eq : (box17503_12_gram777_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1408184a02180a28582a0a9809580a250215051a850a8a08190818031)) = box17503_12_gram779_run0 := by decide +kernel

private def box17503_12_gram779_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram779_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1408184a02180a28582a0a980))).map Grid.toRows)
private def box17503_12_gram779_run8 : Option (Grid 11) := box17503_12_gram779_run8Rows.map Grid.ofRows
private theorem box17503_12_gram779_run8_eq : (box17503_12_gram779_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1408184a02180a28582a0a980)) = box17503_12_gram779_run8 := by decide +kernel

private def box17503_12_gram779_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram779_run8.bind (run row17503Orientation.signs 2 0x809490a2))).map Grid.toRows)
private def box17503_12_gram779_run16 : Option (Grid 11) := box17503_12_gram779_run16Rows.map Grid.ofRows
private theorem box17503_12_gram779_run16_eq : (box17503_12_gram779_run8.bind (run row17503Orientation.signs 2 0x809490a2)) = box17503_12_gram779_run16 := by decide +kernel

private theorem box17503_12_gram779_run : box17503_12_gram777_right.bind (run row17503Orientation.signs 18 0x809490a2905292a1408184a02180a28582a0a9809580a250215051a850a8a08190818031) = box17503_12_gram779_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x809490a2905292a1408184a02180a28582a0a9809580a250215051a850a8a08190818031 box17503_12_gram779_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x809490a2905292a1408184a02180a28582a0a980 box17503_12_gram779_run8_eq (box17503_12_gram779_run16_eq))

def box17503_12_gram779 : Tree 11 := .close 18 0x809490a2905292a1408184a02180a28582a0a9809580a250215051a850a8a08190818031
private theorem box17503_12_gram779_checked : box17503_12_gram779.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram777_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram779_run (by decide +kernel)

def box17503_12_gram777 : Tree 11 := .split 1 0x82a5 1 8 (91215015514883) box17503_12_gram778 box17503_12_gram779
private theorem box17503_12_gram777_checked : box17503_12_gram777.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram776_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram777_run box17503_12_gram777_left_eq box17503_12_gram777_right_eq box17503_12_gram778_checked box17503_12_gram779_checked

private def box17503_12_gram780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram776_right.bind (run row17503Orientation.signs 8 0xa0929052a04292a1a92021a94298a285928582a042a021a0a9809580a28591849084408184a082a04081a25184a051a890a850a8a081))).map Grid.toRows)
private def box17503_12_gram780_run0 : Option (Grid 11) := box17503_12_gram780_run0Rows.map Grid.ofRows
private theorem box17503_12_gram780_run0_eq : (box17503_12_gram776_right.bind (run row17503Orientation.signs 8 0xa0929052a04292a1a92021a94298a285928582a042a021a0a9809580a28591849084408184a082a04081a25184a051a890a850a8a081)) = box17503_12_gram780_run0 := by decide +kernel

private def box17503_12_gram780_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram780_run0.bind (run row17503Orientation.signs 8 0xa0929052a04292a1a92021a94298a285928582a042a021a0a9809580a28591849084408184a0))).map Grid.toRows)
private def box17503_12_gram780_run8 : Option (Grid 11) := box17503_12_gram780_run8Rows.map Grid.ofRows
private theorem box17503_12_gram780_run8_eq : (box17503_12_gram780_run0.bind (run row17503Orientation.signs 8 0xa0929052a04292a1a92021a94298a285928582a042a021a0a9809580a28591849084408184a0)) = box17503_12_gram780_run8 := by decide +kernel

private def box17503_12_gram780_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram780_run8.bind (run row17503Orientation.signs 8 0xa0929052a04292a1a92021a94298a285928582a042a0))).map Grid.toRows)
private def box17503_12_gram780_run16 : Option (Grid 11) := box17503_12_gram780_run16Rows.map Grid.ofRows
private theorem box17503_12_gram780_run16_eq : (box17503_12_gram780_run8.bind (run row17503Orientation.signs 8 0xa0929052a04292a1a92021a94298a285928582a042a0)) = box17503_12_gram780_run16 := by decide +kernel

private def box17503_12_gram780_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram780_run16.bind (run row17503Orientation.signs 3 0xa0929052a042))).map Grid.toRows)
private def box17503_12_gram780_run24 : Option (Grid 11) := box17503_12_gram780_run24Rows.map Grid.ofRows
private theorem box17503_12_gram780_run24_eq : (box17503_12_gram780_run16.bind (run row17503Orientation.signs 3 0xa0929052a042)) = box17503_12_gram780_run24 := by decide +kernel

private theorem box17503_12_gram780_run : box17503_12_gram776_right.bind (run row17503Orientation.signs 27 0xa0929052a04292a1a92021a94298a285928582a042a021a0a9809580a28591849084408184a082a04081a25184a051a890a850a8a081) = box17503_12_gram780_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa0929052a04292a1a92021a94298a285928582a042a021a0a9809580a28591849084408184a082a04081a25184a051a890a850a8a081 box17503_12_gram780_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa0929052a04292a1a92021a94298a285928582a042a021a0a9809580a28591849084408184a0 box17503_12_gram780_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa0929052a04292a1a92021a94298a285928582a042a0 box17503_12_gram780_run16_eq (box17503_12_gram780_run24_eq)))

def box17503_12_gram780 : Tree 11 := .close 27 0xa0929052a04292a1a92021a94298a285928582a042a021a0a9809580a28591849084408184a082a04081a25184a051a890a850a8a081
private theorem box17503_12_gram780_checked : box17503_12_gram780.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram776_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram780_run (by decide +kernel)

def box17503_12_gram776 : Tree 11 := .split 1 0x51a4 8 10 (-112815980040714) box17503_12_gram777 box17503_12_gram780
private theorem box17503_12_gram776_checked : box17503_12_gram776.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram775_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram776_run box17503_12_gram776_left_eq box17503_12_gram776_right_eq box17503_12_gram777_checked box17503_12_gram780_checked

private def box17503_12_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram775_right.bind (run row17503Orientation.signs 6 0x91a4a9809081a081a041a031))).map Grid.toRows)
private def box17503_12_gram781_run0 : Option (Grid 11) := box17503_12_gram781_run0Rows.map Grid.ofRows
private theorem box17503_12_gram781_run0_eq : (box17503_12_gram775_right.bind (run row17503Orientation.signs 6 0x91a4a9809081a081a041a031)) = box17503_12_gram781_run0 := by decide +kernel

private theorem box17503_12_gram781_run : box17503_12_gram775_right.bind (run row17503Orientation.signs 6 0x91a4a9809081a081a041a031) = box17503_12_gram781_run0 :=
  box17503_12_gram781_run0_eq

private def box17503_12_gram781_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram781_run0 0 0 8 10 (-112815980040714) false).map Grid.toRows)
private def box17503_12_gram781_left : Option (Grid 11) := box17503_12_gram781_leftRows.map Grid.ofRows
private theorem box17503_12_gram781_left_eq : splitChild? row17503Orientation.signs box17503_12_gram781_run0 0 0 8 10 (-112815980040714) false = box17503_12_gram781_left := by decide +kernel

private def box17503_12_gram781_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram781_run0 0 0 8 10 (-112815980040714) true).map Grid.toRows)
private def box17503_12_gram781_right : Option (Grid 11) := box17503_12_gram781_rightRows.map Grid.ofRows
private theorem box17503_12_gram781_right_eq : splitChild? row17503Orientation.signs box17503_12_gram781_run0 0 0 8 10 (-112815980040714) true = box17503_12_gram781_right := by decide +kernel

private def box17503_12_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram781_left.bind (run row17503Orientation.signs 8 0xa84184a08490819091a490a2a0929081a9419180905292a19580218091a221a0a28591a482a0a980a28582a050a882a5a285))).map Grid.toRows)
private def box17503_12_gram782_run0 : Option (Grid 11) := box17503_12_gram782_run0Rows.map Grid.ofRows
private theorem box17503_12_gram782_run0_eq : (box17503_12_gram781_left.bind (run row17503Orientation.signs 8 0xa84184a08490819091a490a2a0929081a9419180905292a19580218091a221a0a28591a482a0a980a28582a050a882a5a285)) = box17503_12_gram782_run0 := by decide +kernel

private def box17503_12_gram782_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram782_run0.bind (run row17503Orientation.signs 8 0xa84184a08490819091a490a2a0929081a9419180905292a19580218091a221a0a285))).map Grid.toRows)
private def box17503_12_gram782_run8 : Option (Grid 11) := box17503_12_gram782_run8Rows.map Grid.ofRows
private theorem box17503_12_gram782_run8_eq : (box17503_12_gram782_run0.bind (run row17503Orientation.signs 8 0xa84184a08490819091a490a2a0929081a9419180905292a19580218091a221a0a285)) = box17503_12_gram782_run8 := by decide +kernel

private def box17503_12_gram782_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram782_run8.bind (run row17503Orientation.signs 8 0xa84184a08490819091a490a2a0929081a941))).map Grid.toRows)
private def box17503_12_gram782_run16 : Option (Grid 11) := box17503_12_gram782_run16Rows.map Grid.ofRows
private theorem box17503_12_gram782_run16_eq : (box17503_12_gram782_run8.bind (run row17503Orientation.signs 8 0xa84184a08490819091a490a2a0929081a941)) = box17503_12_gram782_run16 := by decide +kernel

private def box17503_12_gram782_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram782_run16.bind (run row17503Orientation.signs 1 0xa841))).map Grid.toRows)
private def box17503_12_gram782_run24 : Option (Grid 11) := box17503_12_gram782_run24Rows.map Grid.ofRows
private theorem box17503_12_gram782_run24_eq : (box17503_12_gram782_run16.bind (run row17503Orientation.signs 1 0xa841)) = box17503_12_gram782_run24 := by decide +kernel

private theorem box17503_12_gram782_run : box17503_12_gram781_left.bind (run row17503Orientation.signs 25 0xa84184a08490819091a490a2a0929081a9419180905292a19580218091a221a0a28591a482a0a980a28582a050a882a5a285) = box17503_12_gram782_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa84184a08490819091a490a2a0929081a9419180905292a19580218091a221a0a28591a482a0a980a28582a050a882a5a285 box17503_12_gram782_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa84184a08490819091a490a2a0929081a9419180905292a19580218091a221a0a285 box17503_12_gram782_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa84184a08490819091a490a2a0929081a941 box17503_12_gram782_run16_eq (box17503_12_gram782_run24_eq)))

def box17503_12_gram782 : Tree 11 := .close 25 0xa84184a08490819091a490a2a0929081a9419180905292a19580218091a221a0a28591a482a0a980a28582a050a882a5a285
private theorem box17503_12_gram782_checked : box17503_12_gram782.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram781_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram782_run (by decide +kernel)

private def box17503_12_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram781_right.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a94191a221a0a28582a0a28584a082a0958050a8a081))).map Grid.toRows)
private def box17503_12_gram783_run0 : Option (Grid 11) := box17503_12_gram783_run0Rows.map Grid.ofRows
private theorem box17503_12_gram783_run0_eq : (box17503_12_gram781_right.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a94191a221a0a28582a0a28584a082a0958050a8a081)) = box17503_12_gram783_run0 := by decide +kernel

private def box17503_12_gram783_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram783_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a94191a221a0))).map Grid.toRows)
private def box17503_12_gram783_run8 : Option (Grid 11) := box17503_12_gram783_run8Rows.map Grid.ofRows
private theorem box17503_12_gram783_run8_eq : (box17503_12_gram783_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a94191a221a0)) = box17503_12_gram783_run8 := by decide +kernel

private theorem box17503_12_gram783_run : box17503_12_gram781_right.bind (run row17503Orientation.signs 16 0x809490a2905292a14081a94191a221a0a28582a0a28584a082a0958050a8a081) = box17503_12_gram783_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x809490a2905292a14081a94191a221a0a28582a0a28584a082a0958050a8a081 box17503_12_gram783_run0_eq (box17503_12_gram783_run8_eq)

def box17503_12_gram783 : Tree 11 := .close 16 0x809490a2905292a14081a94191a221a0a28582a0a28584a082a0958050a8a081
private theorem box17503_12_gram783_checked : box17503_12_gram783.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram781_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram783_run (by decide +kernel)

def box17503_12_gram781 : Tree 11 := .split 6 0x91a4a9809081a081a041a031 8 10 (-112815980040714) box17503_12_gram782 box17503_12_gram783
private theorem box17503_12_gram781_checked : box17503_12_gram781.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram775_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram781_run box17503_12_gram781_left_eq box17503_12_gram781_right_eq box17503_12_gram782_checked box17503_12_gram783_checked

def box17503_12_gram775 : Tree 11 := .split 7 0x904191a4a981408191a484a18031 1 10 (162524551325042) box17503_12_gram776 box17503_12_gram781
private theorem box17503_12_gram775_checked : box17503_12_gram775.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram769_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram775_run box17503_12_gram775_left_eq box17503_12_gram775_right_eq box17503_12_gram776_checked box17503_12_gram781_checked

def box17503_12_gram769 : Tree 11 := .split 0 0x0 1 8 (79149352817838) box17503_12_gram770 box17503_12_gram775
private theorem box17503_12_gram769_checked : box17503_12_gram769.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram753_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram769_run box17503_12_gram769_left_eq box17503_12_gram769_right_eq box17503_12_gram770_checked box17503_12_gram775_checked

def box17503_12_gram753 : Tree 11 := .split 0 0x0 8 10 (-125243122861796) box17503_12_gram754 box17503_12_gram769
theorem box17503_12_gram753_checked : box17503_12_gram753.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram752_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram753_run box17503_12_gram753_left_eq box17503_12_gram753_right_eq box17503_12_gram754_checked box17503_12_gram769_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
