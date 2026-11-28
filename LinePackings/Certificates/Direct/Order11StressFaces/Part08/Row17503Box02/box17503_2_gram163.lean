module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

/-! # Gram checks for row 17503 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_2_gram163_run : box17503_2_gram162_left.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram162_left :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram162_left

private def box17503_2_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram162_left 0 0 8 10 (-118038431887948) false).map Grid.toRows)
private def box17503_2_gram163_left : Option (Grid 11) := box17503_2_gram163_leftRows.map Grid.ofRows
private theorem box17503_2_gram163_left_eq : splitChild? row17503Orientation.signs box17503_2_gram162_left 0 0 8 10 (-118038431887948) false = box17503_2_gram163_left := by decide +kernel

private def box17503_2_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram162_left 0 0 8 10 (-118038431887948) true).map Grid.toRows)
private def box17503_2_gram163_right : Option (Grid 11) := box17503_2_gram163_rightRows.map Grid.ofRows
private theorem box17503_2_gram163_right_eq : splitChild? row17503Orientation.signs box17503_2_gram162_left 0 0 8 10 (-118038431887948) true = box17503_2_gram163_right := by decide +kernel

private def box17503_2_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram163_left.bind (run row17503Orientation.signs 2 0x53a8a285))).map Grid.toRows)
private def box17503_2_gram164_run0 : Option (Grid 11) := box17503_2_gram164_run0Rows.map Grid.ofRows
private theorem box17503_2_gram164_run0_eq : (box17503_2_gram163_left.bind (run row17503Orientation.signs 2 0x53a8a285)) = box17503_2_gram164_run0 := by decide +kernel

private theorem box17503_2_gram164_run : box17503_2_gram163_left.bind (run row17503Orientation.signs 2 0x53a8a285) = box17503_2_gram164_run0 :=
  box17503_2_gram164_run0_eq

private def box17503_2_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram164_run0 0 0 1 8 (170531361739392) false).map Grid.toRows)
private def box17503_2_gram164_left : Option (Grid 11) := box17503_2_gram164_leftRows.map Grid.ofRows
private theorem box17503_2_gram164_left_eq : splitChild? row17503Orientation.signs box17503_2_gram164_run0 0 0 1 8 (170531361739392) false = box17503_2_gram164_left := by decide +kernel

private def box17503_2_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram164_run0 0 0 1 8 (170531361739392) true).map Grid.toRows)
private def box17503_2_gram164_right : Option (Grid 11) := box17503_2_gram164_rightRows.map Grid.ofRows
private theorem box17503_2_gram164_right_eq : splitChild? row17503Orientation.signs box17503_2_gram164_run0 0 0 1 8 (170531361739392) true = box17503_2_gram164_right := by decide +kernel

private def box17503_2_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram164_left.bind (run row17503Orientation.signs 7 0xa0414031438175a8518384a18031))).map Grid.toRows)
private def box17503_2_gram165_run0 : Option (Grid 11) := box17503_2_gram165_run0Rows.map Grid.ofRows
private theorem box17503_2_gram165_run0_eq : (box17503_2_gram164_left.bind (run row17503Orientation.signs 7 0xa0414031438175a8518384a18031)) = box17503_2_gram165_run0 := by decide +kernel

private theorem box17503_2_gram165_run : box17503_2_gram164_left.bind (run row17503Orientation.signs 7 0xa0414031438175a8518384a18031) = box17503_2_gram165_run0 :=
  box17503_2_gram165_run0_eq

private def box17503_2_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram165_run0 0 0 1 10 (53481017520955) false).map Grid.toRows)
private def box17503_2_gram165_left : Option (Grid 11) := box17503_2_gram165_leftRows.map Grid.ofRows
private theorem box17503_2_gram165_left_eq : splitChild? row17503Orientation.signs box17503_2_gram165_run0 0 0 1 10 (53481017520955) false = box17503_2_gram165_left := by decide +kernel

private def box17503_2_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram165_run0 0 0 1 10 (53481017520955) true).map Grid.toRows)
private def box17503_2_gram165_right : Option (Grid 11) := box17503_2_gram165_rightRows.map Grid.ofRows
private theorem box17503_2_gram165_right_eq : splitChild? row17503Orientation.signs box17503_2_gram165_run0 0 0 1 10 (53481017520955) true = box17503_2_gram165_right := by decide +kernel

private def box17503_2_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram165_left.bind (run row17503Orientation.signs 8 0xa21021a99276a285a974725182a05187a08797a487a175a174a17481a25151a870a8518787a375a184a1a381a081a041))).map Grid.toRows)
private def box17503_2_gram166_run0 : Option (Grid 11) := box17503_2_gram166_run0Rows.map Grid.ofRows
private theorem box17503_2_gram166_run0_eq : (box17503_2_gram165_left.bind (run row17503Orientation.signs 8 0xa21021a99276a285a974725182a05187a08797a487a175a174a17481a25151a870a8518787a375a184a1a381a081a041)) = box17503_2_gram166_run0 := by decide +kernel

private def box17503_2_gram166_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram166_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285a974725182a05187a08797a487a175a174a17481a25151a8))).map Grid.toRows)
private def box17503_2_gram166_run8 : Option (Grid 11) := box17503_2_gram166_run8Rows.map Grid.ofRows
private theorem box17503_2_gram166_run8_eq : (box17503_2_gram166_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285a974725182a05187a08797a487a175a174a17481a25151a8)) = box17503_2_gram166_run8 := by decide +kernel

private def box17503_2_gram166_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram166_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a285a974725182a05187))).map Grid.toRows)
private def box17503_2_gram166_run16 : Option (Grid 11) := box17503_2_gram166_run16Rows.map Grid.ofRows
private theorem box17503_2_gram166_run16_eq : (box17503_2_gram166_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a285a974725182a05187)) = box17503_2_gram166_run16 := by decide +kernel

private theorem box17503_2_gram166_run : box17503_2_gram165_left.bind (run row17503Orientation.signs 24 0xa21021a99276a285a974725182a05187a08797a487a175a174a17481a25151a870a8518787a375a184a1a381a081a041) = box17503_2_gram166_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa21021a99276a285a974725182a05187a08797a487a175a174a17481a25151a870a8518787a375a184a1a381a081a041 box17503_2_gram166_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa21021a99276a285a974725182a05187a08797a487a175a174a17481a25151a8 box17503_2_gram166_run8_eq (box17503_2_gram166_run16_eq))

def box17503_2_gram166 : Tree 11 := .close 24 0xa21021a99276a285a974725182a05187a08797a487a175a174a17481a25151a870a8518787a375a184a1a381a081a041
private theorem box17503_2_gram166_checked : box17503_2_gram166.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram165_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram166_run (by decide +kernel)

private def box17503_2_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram165_right.bind (run row17503Orientation.signs 7 0x75a1512050a887a3a381a081a371))).map Grid.toRows)
private def box17503_2_gram167_run0 : Option (Grid 11) := box17503_2_gram167_run0Rows.map Grid.ofRows
private theorem box17503_2_gram167_run0_eq : (box17503_2_gram165_right.bind (run row17503Orientation.signs 7 0x75a1512050a887a3a381a081a371)) = box17503_2_gram167_run0 := by decide +kernel

private theorem box17503_2_gram167_run : box17503_2_gram165_right.bind (run row17503Orientation.signs 7 0x75a1512050a887a3a381a081a371) = box17503_2_gram167_run0 :=
  box17503_2_gram167_run0_eq

private def box17503_2_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram167_run0 0 0 8 10 (-130949914761346) false).map Grid.toRows)
private def box17503_2_gram167_left : Option (Grid 11) := box17503_2_gram167_leftRows.map Grid.ofRows
private theorem box17503_2_gram167_left_eq : splitChild? row17503Orientation.signs box17503_2_gram167_run0 0 0 8 10 (-130949914761346) false = box17503_2_gram167_left := by decide +kernel

private def box17503_2_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram167_run0 0 0 8 10 (-130949914761346) true).map Grid.toRows)
private def box17503_2_gram167_right : Option (Grid 11) := box17503_2_gram167_rightRows.map Grid.ofRows
private theorem box17503_2_gram167_right_eq : splitChild? row17503Orientation.signs box17503_2_gram167_run0 0 0 8 10 (-130949914761346) true = box17503_2_gram167_right := by decide +kernel

private def box17503_2_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram167_left.bind (run row17503Orientation.signs 8 0x943292a142a13271a2517251425121305120a210321021a950a851879276a97475a174a172a19781a25151a8518771a4938487a174a174814381918487a384a1a381a081))).map Grid.toRows)
private def box17503_2_gram168_run0 : Option (Grid 11) := box17503_2_gram168_run0Rows.map Grid.ofRows
private theorem box17503_2_gram168_run0_eq : (box17503_2_gram167_left.bind (run row17503Orientation.signs 8 0x943292a142a13271a2517251425121305120a210321021a950a851879276a97475a174a172a19781a25151a8518771a4938487a174a174814381918487a384a1a381a081)) = box17503_2_gram168_run0 := by decide +kernel

private def box17503_2_gram168_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram168_run0.bind (run row17503Orientation.signs 8 0x943292a142a13271a2517251425121305120a210321021a950a851879276a97475a174a172a19781a25151a8518771a4938487a1))).map Grid.toRows)
private def box17503_2_gram168_run8 : Option (Grid 11) := box17503_2_gram168_run8Rows.map Grid.ofRows
private theorem box17503_2_gram168_run8_eq : (box17503_2_gram168_run0.bind (run row17503Orientation.signs 8 0x943292a142a13271a2517251425121305120a210321021a950a851879276a97475a174a172a19781a25151a8518771a4938487a1)) = box17503_2_gram168_run8 := by decide +kernel

private def box17503_2_gram168_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram168_run8.bind (run row17503Orientation.signs 8 0x943292a142a13271a2517251425121305120a210321021a950a851879276a97475a174a1))).map Grid.toRows)
private def box17503_2_gram168_run16 : Option (Grid 11) := box17503_2_gram168_run16Rows.map Grid.ofRows
private theorem box17503_2_gram168_run16_eq : (box17503_2_gram168_run8.bind (run row17503Orientation.signs 8 0x943292a142a13271a2517251425121305120a210321021a950a851879276a97475a174a1)) = box17503_2_gram168_run16 := by decide +kernel

private def box17503_2_gram168_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram168_run16.bind (run row17503Orientation.signs 8 0x943292a142a13271a2517251425121305120a210))).map Grid.toRows)
private def box17503_2_gram168_run24 : Option (Grid 11) := box17503_2_gram168_run24Rows.map Grid.ofRows
private theorem box17503_2_gram168_run24_eq : (box17503_2_gram168_run16.bind (run row17503Orientation.signs 8 0x943292a142a13271a2517251425121305120a210)) = box17503_2_gram168_run24 := by decide +kernel

private def box17503_2_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram168_run24.bind (run row17503Orientation.signs 2 0x943292a1))).map Grid.toRows)
private def box17503_2_gram168_run32 : Option (Grid 11) := box17503_2_gram168_run32Rows.map Grid.ofRows
private theorem box17503_2_gram168_run32_eq : (box17503_2_gram168_run24.bind (run row17503Orientation.signs 2 0x943292a1)) = box17503_2_gram168_run32 := by decide +kernel

private theorem box17503_2_gram168_run : box17503_2_gram167_left.bind (run row17503Orientation.signs 34 0x943292a142a13271a2517251425121305120a210321021a950a851879276a97475a174a172a19781a25151a8518771a4938487a174a174814381918487a384a1a381a081) = box17503_2_gram168_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x943292a142a13271a2517251425121305120a210321021a950a851879276a97475a174a172a19781a25151a8518771a4938487a174a174814381918487a384a1a381a081 box17503_2_gram168_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x943292a142a13271a2517251425121305120a210321021a950a851879276a97475a174a172a19781a25151a8518771a4938487a1 box17503_2_gram168_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x943292a142a13271a2517251425121305120a210321021a950a851879276a97475a174a1 box17503_2_gram168_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x943292a142a13271a2517251425121305120a210 box17503_2_gram168_run24_eq (box17503_2_gram168_run32_eq))))

def box17503_2_gram168 : Tree 11 := .close 34 0x943292a142a13271a2517251425121305120a210321021a950a851879276a97475a174a172a19781a25151a8518771a4938487a174a174814381918487a384a1a381a081
private theorem box17503_2_gram168_checked : box17503_2_gram168.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram167_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram168_run (by decide +kernel)

private def box17503_2_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram167_right.bind (run row17503Orientation.signs 8 0xa21021a99276a97474a197817481a251725175a851a85187a087918487a184a1))).map Grid.toRows)
private def box17503_2_gram169_run0 : Option (Grid 11) := box17503_2_gram169_run0Rows.map Grid.ofRows
private theorem box17503_2_gram169_run0_eq : (box17503_2_gram167_right.bind (run row17503Orientation.signs 8 0xa21021a99276a97474a197817481a251725175a851a85187a087918487a184a1)) = box17503_2_gram169_run0 := by decide +kernel

private def box17503_2_gram169_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram169_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a97474a197817481a251))).map Grid.toRows)
private def box17503_2_gram169_run8 : Option (Grid 11) := box17503_2_gram169_run8Rows.map Grid.ofRows
private theorem box17503_2_gram169_run8_eq : (box17503_2_gram169_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a97474a197817481a251)) = box17503_2_gram169_run8 := by decide +kernel

private theorem box17503_2_gram169_run : box17503_2_gram167_right.bind (run row17503Orientation.signs 16 0xa21021a99276a97474a197817481a251725175a851a85187a087918487a184a1) = box17503_2_gram169_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa21021a99276a97474a197817481a251725175a851a85187a087918487a184a1 box17503_2_gram169_run0_eq (box17503_2_gram169_run8_eq)

def box17503_2_gram169 : Tree 11 := .close 16 0xa21021a99276a97474a197817481a251725175a851a85187a087918487a184a1
private theorem box17503_2_gram169_checked : box17503_2_gram169.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram167_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram169_run (by decide +kernel)

def box17503_2_gram167 : Tree 11 := .split 7 0x75a1512050a887a3a381a081a371 8 10 (-130949914761346) box17503_2_gram168 box17503_2_gram169
private theorem box17503_2_gram167_checked : box17503_2_gram167.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram165_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram167_run box17503_2_gram167_left_eq box17503_2_gram167_right_eq box17503_2_gram168_checked box17503_2_gram169_checked

def box17503_2_gram165 : Tree 11 := .split 7 0xa0414031438175a8518384a18031 1 10 (53481017520955) box17503_2_gram166 box17503_2_gram167
private theorem box17503_2_gram165_checked : box17503_2_gram165.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram164_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram165_run box17503_2_gram165_left_eq box17503_2_gram165_right_eq box17503_2_gram166_checked box17503_2_gram167_checked

private def box17503_2_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram164_right.bind (run row17503Orientation.signs 4 0xa341438184318031))).map Grid.toRows)
private def box17503_2_gram170_run0 : Option (Grid 11) := box17503_2_gram170_run0Rows.map Grid.ofRows
private theorem box17503_2_gram170_run0_eq : (box17503_2_gram164_right.bind (run row17503Orientation.signs 4 0xa341438184318031)) = box17503_2_gram170_run0 := by decide +kernel

private theorem box17503_2_gram170_run : box17503_2_gram164_right.bind (run row17503Orientation.signs 4 0xa341438184318031) = box17503_2_gram170_run0 :=
  box17503_2_gram170_run0_eq

private def box17503_2_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram170_run0 0 0 1 10 (53481017520955) false).map Grid.toRows)
private def box17503_2_gram170_left : Option (Grid 11) := box17503_2_gram170_leftRows.map Grid.ofRows
private theorem box17503_2_gram170_left_eq : splitChild? row17503Orientation.signs box17503_2_gram170_run0 0 0 1 10 (53481017520955) false = box17503_2_gram170_left := by decide +kernel

private def box17503_2_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram170_run0 0 0 1 10 (53481017520955) true).map Grid.toRows)
private def box17503_2_gram170_right : Option (Grid 11) := box17503_2_gram170_rightRows.map Grid.ofRows
private theorem box17503_2_gram170_right_eq : splitChild? row17503Orientation.signs box17503_2_gram170_run0 0 0 1 10 (53481017520955) true = box17503_2_gram170_right := by decide +kernel

private def box17503_2_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram170_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_2_gram171_run0 : Option (Grid 11) := box17503_2_gram171_run0Rows.map Grid.ofRows
private theorem box17503_2_gram171_run0_eq : (box17503_2_gram170_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_2_gram171_run0 := by decide +kernel

private theorem box17503_2_gram171_run : box17503_2_gram170_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_2_gram171_run0 :=
  box17503_2_gram171_run0_eq

private def box17503_2_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram171_run0 0 0 8 10 (-130949914761346) false).map Grid.toRows)
private def box17503_2_gram171_left : Option (Grid 11) := box17503_2_gram171_leftRows.map Grid.ofRows
private theorem box17503_2_gram171_left_eq : splitChild? row17503Orientation.signs box17503_2_gram171_run0 0 0 8 10 (-130949914761346) false = box17503_2_gram171_left := by decide +kernel

private def box17503_2_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram171_run0 0 0 8 10 (-130949914761346) true).map Grid.toRows)
private def box17503_2_gram171_right : Option (Grid 11) := box17503_2_gram171_rightRows.map Grid.ofRows
private theorem box17503_2_gram171_right_eq : splitChild? row17503Orientation.signs box17503_2_gram171_run0 0 0 8 10 (-130949914761346) true = box17503_2_gram171_right := by decide +kernel

private def box17503_2_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram171_left.bind (run row17503Orientation.signs 8 0x21a99276a974976297a192a1a251725121a0927697a471a475a174a172a17451a251a041403151a875a154a14381a941512051a850a8918484a1a081))).map Grid.toRows)
private def box17503_2_gram172_run0 : Option (Grid 11) := box17503_2_gram172_run0Rows.map Grid.ofRows
private theorem box17503_2_gram172_run0_eq : (box17503_2_gram171_left.bind (run row17503Orientation.signs 8 0x21a99276a974976297a192a1a251725121a0927697a471a475a174a172a17451a251a041403151a875a154a14381a941512051a850a8918484a1a081)) = box17503_2_gram172_run0 := by decide +kernel

private def box17503_2_gram172_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram172_run0.bind (run row17503Orientation.signs 8 0x21a99276a974976297a192a1a251725121a0927697a471a475a174a172a17451a251a041403151a875a154a1))).map Grid.toRows)
private def box17503_2_gram172_run8 : Option (Grid 11) := box17503_2_gram172_run8Rows.map Grid.ofRows
private theorem box17503_2_gram172_run8_eq : (box17503_2_gram172_run0.bind (run row17503Orientation.signs 8 0x21a99276a974976297a192a1a251725121a0927697a471a475a174a172a17451a251a041403151a875a154a1)) = box17503_2_gram172_run8 := by decide +kernel

private def box17503_2_gram172_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram172_run8.bind (run row17503Orientation.signs 8 0x21a99276a974976297a192a1a251725121a0927697a471a475a174a1))).map Grid.toRows)
private def box17503_2_gram172_run16 : Option (Grid 11) := box17503_2_gram172_run16Rows.map Grid.ofRows
private theorem box17503_2_gram172_run16_eq : (box17503_2_gram172_run8.bind (run row17503Orientation.signs 8 0x21a99276a974976297a192a1a251725121a0927697a471a475a174a1)) = box17503_2_gram172_run16 := by decide +kernel

private def box17503_2_gram172_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram172_run16.bind (run row17503Orientation.signs 6 0x21a99276a974976297a192a1))).map Grid.toRows)
private def box17503_2_gram172_run24 : Option (Grid 11) := box17503_2_gram172_run24Rows.map Grid.ofRows
private theorem box17503_2_gram172_run24_eq : (box17503_2_gram172_run16.bind (run row17503Orientation.signs 6 0x21a99276a974976297a192a1)) = box17503_2_gram172_run24 := by decide +kernel

private theorem box17503_2_gram172_run : box17503_2_gram171_left.bind (run row17503Orientation.signs 30 0x21a99276a974976297a192a1a251725121a0927697a471a475a174a172a17451a251a041403151a875a154a14381a941512051a850a8918484a1a081) = box17503_2_gram172_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x21a99276a974976297a192a1a251725121a0927697a471a475a174a172a17451a251a041403151a875a154a14381a941512051a850a8918484a1a081 box17503_2_gram172_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x21a99276a974976297a192a1a251725121a0927697a471a475a174a172a17451a251a041403151a875a154a1 box17503_2_gram172_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x21a99276a974976297a192a1a251725121a0927697a471a475a174a1 box17503_2_gram172_run16_eq (box17503_2_gram172_run24_eq)))

def box17503_2_gram172 : Tree 11 := .close 30 0x21a99276a974976297a192a1a251725121a0927697a471a475a174a172a17451a251a041403151a875a154a14381a941512051a850a8918484a1a081
private theorem box17503_2_gram172_checked : box17503_2_gram172.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram171_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram172_run (by decide +kernel)

private def box17503_2_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram171_right.bind (run row17503Orientation.signs 8 0xa21021a99276a97497a1a251725121a0a98597a471a4954375a174a154a17481a25151a89384518387a1438153a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_2_gram173_run0 : Option (Grid 11) := box17503_2_gram173_run0Rows.map Grid.ofRows
private theorem box17503_2_gram173_run0_eq : (box17503_2_gram171_right.bind (run row17503Orientation.signs 8 0xa21021a99276a97497a1a251725121a0a98597a471a4954375a174a154a17481a25151a89384518387a1438153a8918487a384a1a381a081)) = box17503_2_gram173_run0 := by decide +kernel

private def box17503_2_gram173_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram173_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a97497a1a251725121a0a98597a471a4954375a174a154a17481a25151a893845183))).map Grid.toRows)
private def box17503_2_gram173_run8 : Option (Grid 11) := box17503_2_gram173_run8Rows.map Grid.ofRows
private theorem box17503_2_gram173_run8_eq : (box17503_2_gram173_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a97497a1a251725121a0a98597a471a4954375a174a154a17481a25151a893845183)) = box17503_2_gram173_run8 := by decide +kernel

private def box17503_2_gram173_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram173_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a97497a1a251725121a0a98597a471a49543))).map Grid.toRows)
private def box17503_2_gram173_run16 : Option (Grid 11) := box17503_2_gram173_run16Rows.map Grid.ofRows
private theorem box17503_2_gram173_run16_eq : (box17503_2_gram173_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a97497a1a251725121a0a98597a471a49543)) = box17503_2_gram173_run16 := by decide +kernel

private def box17503_2_gram173_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram173_run16.bind (run row17503Orientation.signs 4 0xa21021a99276a974))).map Grid.toRows)
private def box17503_2_gram173_run24 : Option (Grid 11) := box17503_2_gram173_run24Rows.map Grid.ofRows
private theorem box17503_2_gram173_run24_eq : (box17503_2_gram173_run16.bind (run row17503Orientation.signs 4 0xa21021a99276a974)) = box17503_2_gram173_run24 := by decide +kernel

private theorem box17503_2_gram173_run : box17503_2_gram171_right.bind (run row17503Orientation.signs 28 0xa21021a99276a97497a1a251725121a0a98597a471a4954375a174a154a17481a25151a89384518387a1438153a8918487a384a1a381a081) = box17503_2_gram173_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa21021a99276a97497a1a251725121a0a98597a471a4954375a174a154a17481a25151a89384518387a1438153a8918487a384a1a381a081 box17503_2_gram173_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa21021a99276a97497a1a251725121a0a98597a471a4954375a174a154a17481a25151a893845183 box17503_2_gram173_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa21021a99276a97497a1a251725121a0a98597a471a49543 box17503_2_gram173_run16_eq (box17503_2_gram173_run24_eq)))

def box17503_2_gram173 : Tree 11 := .close 28 0xa21021a99276a97497a1a251725121a0a98597a471a4954375a174a154a17481a25151a89384518387a1438153a8918487a384a1a381a081
private theorem box17503_2_gram173_checked : box17503_2_gram173.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram171_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram173_run (by decide +kernel)

def box17503_2_gram171 : Tree 11 := .split 4 0xa0414031438184a1 8 10 (-130949914761346) box17503_2_gram172 box17503_2_gram173
private theorem box17503_2_gram171_checked : box17503_2_gram171.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram170_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram171_run box17503_2_gram171_left_eq box17503_2_gram171_right_eq box17503_2_gram172_checked box17503_2_gram173_checked

private def box17503_2_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram170_right.bind (run row17503Orientation.signs 2 0x4031a081))).map Grid.toRows)
private def box17503_2_gram174_run0 : Option (Grid 11) := box17503_2_gram174_run0Rows.map Grid.ofRows
private theorem box17503_2_gram174_run0_eq : (box17503_2_gram170_right.bind (run row17503Orientation.signs 2 0x4031a081)) = box17503_2_gram174_run0 := by decide +kernel

private theorem box17503_2_gram174_run : box17503_2_gram170_right.bind (run row17503Orientation.signs 2 0x4031a081) = box17503_2_gram174_run0 :=
  box17503_2_gram174_run0_eq

private def box17503_2_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram174_run0 0 0 8 10 (-130949914761346) false).map Grid.toRows)
private def box17503_2_gram174_left : Option (Grid 11) := box17503_2_gram174_leftRows.map Grid.ofRows
private theorem box17503_2_gram174_left_eq : splitChild? row17503Orientation.signs box17503_2_gram174_run0 0 0 8 10 (-130949914761346) false = box17503_2_gram174_left := by decide +kernel

private def box17503_2_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram174_run0 0 0 8 10 (-130949914761346) true).map Grid.toRows)
private def box17503_2_gram174_right : Option (Grid 11) := box17503_2_gram174_rightRows.map Grid.ofRows
private theorem box17503_2_gram174_right_eq : splitChild? row17503Orientation.signs box17503_2_gram174_run0 0 0 8 10 (-130949914761346) true = box17503_2_gram174_right := by decide +kernel

private def box17503_2_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram174_left.bind (run row17503Orientation.signs 8 0x54a1512050a8a04140314381a941904153a891a851a8a28584a140a1a081))).map Grid.toRows)
private def box17503_2_gram175_run0 : Option (Grid 11) := box17503_2_gram175_run0Rows.map Grid.ofRows
private theorem box17503_2_gram175_run0_eq : (box17503_2_gram174_left.bind (run row17503Orientation.signs 8 0x54a1512050a8a04140314381a941904153a891a851a8a28584a140a1a081)) = box17503_2_gram175_run0 := by decide +kernel

private def box17503_2_gram175_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram175_run0.bind (run row17503Orientation.signs 7 0x54a1512050a8a04140314381a941))).map Grid.toRows)
private def box17503_2_gram175_run8 : Option (Grid 11) := box17503_2_gram175_run8Rows.map Grid.ofRows
private theorem box17503_2_gram175_run8_eq : (box17503_2_gram175_run0.bind (run row17503Orientation.signs 7 0x54a1512050a8a04140314381a941)) = box17503_2_gram175_run8 := by decide +kernel

private theorem box17503_2_gram175_run : box17503_2_gram174_left.bind (run row17503Orientation.signs 15 0x54a1512050a8a04140314381a941904153a891a851a8a28584a140a1a081) = box17503_2_gram175_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x54a1512050a8a04140314381a941904153a891a851a8a28584a140a1a081 box17503_2_gram175_run0_eq (box17503_2_gram175_run8_eq)

private def box17503_2_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram175_run8 0 0 1 8 (183019345433864) false).map Grid.toRows)
private def box17503_2_gram175_left : Option (Grid 11) := box17503_2_gram175_leftRows.map Grid.ofRows
private theorem box17503_2_gram175_left_eq : splitChild? row17503Orientation.signs box17503_2_gram175_run8 0 0 1 8 (183019345433864) false = box17503_2_gram175_left := by decide +kernel

private def box17503_2_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram175_run8 0 0 1 8 (183019345433864) true).map Grid.toRows)
private def box17503_2_gram175_right : Option (Grid 11) := box17503_2_gram175_rightRows.map Grid.ofRows
private theorem box17503_2_gram175_right_eq : splitChild? row17503Orientation.signs box17503_2_gram175_run8 0 0 1 8 (183019345433864) true = box17503_2_gram175_right := by decide +kernel

private def box17503_2_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram175_left.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a25121a051a8a0818031))).map Grid.toRows)
private def box17503_2_gram176_run0 : Option (Grid 11) := box17503_2_gram176_run0Rows.map Grid.ofRows
private theorem box17503_2_gram176_run0_eq : (box17503_2_gram175_left.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a25121a051a8a0818031)) = box17503_2_gram176_run0 := by decide +kernel

private def box17503_2_gram176_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram176_run0.bind (run row17503Orientation.signs 2 0x92769762))).map Grid.toRows)
private def box17503_2_gram176_run8 : Option (Grid 11) := box17503_2_gram176_run8Rows.map Grid.ofRows
private theorem box17503_2_gram176_run8_eq : (box17503_2_gram176_run0.bind (run row17503Orientation.signs 2 0x92769762)) = box17503_2_gram176_run8 := by decide +kernel

private theorem box17503_2_gram176_run : box17503_2_gram175_left.bind (run row17503Orientation.signs 10 0x9276976297a192a172a1a25121a051a8a0818031) = box17503_2_gram176_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x9276976297a192a172a1a25121a051a8a0818031 box17503_2_gram176_run0_eq (box17503_2_gram176_run8_eq)

def box17503_2_gram176 : Tree 11 := .close 10 0x9276976297a192a172a1a25121a051a8a0818031
private theorem box17503_2_gram176_checked : box17503_2_gram176.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram175_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram176_run (by decide +kernel)

private def box17503_2_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram175_right.bind (run row17503Orientation.signs 8 0x8094409390a2a092905292a1a251a041403121a0a98051a851989276938491849084954397a184a172a190a193814381a081408184318031))).map Grid.toRows)
private def box17503_2_gram177_run0 : Option (Grid 11) := box17503_2_gram177_run0Rows.map Grid.ofRows
private theorem box17503_2_gram177_run0_eq : (box17503_2_gram175_right.bind (run row17503Orientation.signs 8 0x8094409390a2a092905292a1a251a041403121a0a98051a851989276938491849084954397a184a172a190a193814381a081408184318031)) = box17503_2_gram177_run0 := by decide +kernel

private def box17503_2_gram177_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram177_run0.bind (run row17503Orientation.signs 8 0x8094409390a2a092905292a1a251a041403121a0a98051a851989276938491849084954397a184a1))).map Grid.toRows)
private def box17503_2_gram177_run8 : Option (Grid 11) := box17503_2_gram177_run8Rows.map Grid.ofRows
private theorem box17503_2_gram177_run8_eq : (box17503_2_gram177_run0.bind (run row17503Orientation.signs 8 0x8094409390a2a092905292a1a251a041403121a0a98051a851989276938491849084954397a184a1)) = box17503_2_gram177_run8 := by decide +kernel

private def box17503_2_gram177_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram177_run8.bind (run row17503Orientation.signs 8 0x8094409390a2a092905292a1a251a041403121a0a98051a8))).map Grid.toRows)
private def box17503_2_gram177_run16 : Option (Grid 11) := box17503_2_gram177_run16Rows.map Grid.ofRows
private theorem box17503_2_gram177_run16_eq : (box17503_2_gram177_run8.bind (run row17503Orientation.signs 8 0x8094409390a2a092905292a1a251a041403121a0a98051a8)) = box17503_2_gram177_run16 := by decide +kernel

private def box17503_2_gram177_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram177_run16.bind (run row17503Orientation.signs 4 0x8094409390a2a092))).map Grid.toRows)
private def box17503_2_gram177_run24 : Option (Grid 11) := box17503_2_gram177_run24Rows.map Grid.ofRows
private theorem box17503_2_gram177_run24_eq : (box17503_2_gram177_run16.bind (run row17503Orientation.signs 4 0x8094409390a2a092)) = box17503_2_gram177_run24 := by decide +kernel

private theorem box17503_2_gram177_run : box17503_2_gram175_right.bind (run row17503Orientation.signs 28 0x8094409390a2a092905292a1a251a041403121a0a98051a851989276938491849084954397a184a172a190a193814381a081408184318031) = box17503_2_gram177_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x8094409390a2a092905292a1a251a041403121a0a98051a851989276938491849084954397a184a172a190a193814381a081408184318031 box17503_2_gram177_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x8094409390a2a092905292a1a251a041403121a0a98051a851989276938491849084954397a184a1 box17503_2_gram177_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x8094409390a2a092905292a1a251a041403121a0a98051a8 box17503_2_gram177_run16_eq (box17503_2_gram177_run24_eq)))

def box17503_2_gram177 : Tree 11 := .close 28 0x8094409390a2a092905292a1a251a041403121a0a98051a851989276938491849084954397a184a172a190a193814381a081408184318031
private theorem box17503_2_gram177_checked : box17503_2_gram177.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram175_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram177_run (by decide +kernel)

def box17503_2_gram175 : Tree 11 := .split 15 0x54a1512050a8a04140314381a941904153a891a851a8a28584a140a1a081 1 8 (183019345433864) box17503_2_gram176 box17503_2_gram177
private theorem box17503_2_gram175_checked : box17503_2_gram175.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram174_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram175_run box17503_2_gram175_left_eq box17503_2_gram175_right_eq box17503_2_gram176_checked box17503_2_gram177_checked

private def box17503_2_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram174_right.bind (run row17503Orientation.signs 6 0x512050a8a0414031438184a1))).map Grid.toRows)
private def box17503_2_gram178_run0 : Option (Grid 11) := box17503_2_gram178_run0Rows.map Grid.ofRows
private theorem box17503_2_gram178_run0_eq : (box17503_2_gram174_right.bind (run row17503Orientation.signs 6 0x512050a8a0414031438184a1)) = box17503_2_gram178_run0 := by decide +kernel

private theorem box17503_2_gram178_run : box17503_2_gram174_right.bind (run row17503Orientation.signs 6 0x512050a8a0414031438184a1) = box17503_2_gram178_run0 :=
  box17503_2_gram178_run0_eq

private def box17503_2_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram178_run0 0 0 1 8 (183019345433864) false).map Grid.toRows)
private def box17503_2_gram178_left : Option (Grid 11) := box17503_2_gram178_leftRows.map Grid.ofRows
private theorem box17503_2_gram178_left_eq : splitChild? row17503Orientation.signs box17503_2_gram178_run0 0 0 1 8 (183019345433864) false = box17503_2_gram178_left := by decide +kernel

private def box17503_2_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram178_run0 0 0 1 8 (183019345433864) true).map Grid.toRows)
private def box17503_2_gram178_right : Option (Grid 11) := box17503_2_gram178_rightRows.map Grid.ofRows
private theorem box17503_2_gram178_right_eq : splitChild? row17503Orientation.signs box17503_2_gram178_run0 0 0 1 8 (183019345433864) true = box17503_2_gram178_right := by decide +kernel

private def box17503_2_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram178_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a941215051a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_2_gram179_run0 : Option (Grid 11) := box17503_2_gram179_run0Rows.map Grid.ofRows
private theorem box17503_2_gram179_run0_eq : (box17503_2_gram178_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a941215051a850a8918484a1a0818031)) = box17503_2_gram179_run0 := by decide +kernel

private def box17503_2_gram179_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram179_run0.bind (run row17503Orientation.signs 5 0x927697a192a172a1a251))).map Grid.toRows)
private def box17503_2_gram179_run8 : Option (Grid 11) := box17503_2_gram179_run8Rows.map Grid.ofRows
private theorem box17503_2_gram179_run8_eq : (box17503_2_gram179_run0.bind (run row17503Orientation.signs 5 0x927697a192a172a1a251)) = box17503_2_gram179_run8 := by decide +kernel

private theorem box17503_2_gram179_run : box17503_2_gram178_left.bind (run row17503Orientation.signs 13 0x927697a192a172a1a251a941215051a850a8918484a1a0818031) = box17503_2_gram179_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x927697a192a172a1a251a941215051a850a8918484a1a0818031 box17503_2_gram179_run0_eq (box17503_2_gram179_run8_eq)

def box17503_2_gram179 : Tree 11 := .close 13 0x927697a192a172a1a251a941215051a850a8918484a1a0818031
private theorem box17503_2_gram179_checked : box17503_2_gram179.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram178_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram179_run (by decide +kernel)

private def box17503_2_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram178_right.bind (run row17503Orientation.signs 8 0x8051512021a9927697a172a1a251a94121a0512051a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_2_gram180_run0 : Option (Grid 11) := box17503_2_gram180_run0Rows.map Grid.ofRows
private theorem box17503_2_gram180_run0_eq : (box17503_2_gram178_right.bind (run row17503Orientation.signs 8 0x8051512021a9927697a172a1a251a94121a0512051a850a8918484a1a0818031)) = box17503_2_gram180_run0 := by decide +kernel

private def box17503_2_gram180_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram180_run0.bind (run row17503Orientation.signs 8 0x8051512021a9927697a172a1a251a941))).map Grid.toRows)
private def box17503_2_gram180_run8 : Option (Grid 11) := box17503_2_gram180_run8Rows.map Grid.ofRows
private theorem box17503_2_gram180_run8_eq : (box17503_2_gram180_run0.bind (run row17503Orientation.signs 8 0x8051512021a9927697a172a1a251a941)) = box17503_2_gram180_run8 := by decide +kernel

private theorem box17503_2_gram180_run : box17503_2_gram178_right.bind (run row17503Orientation.signs 16 0x8051512021a9927697a172a1a251a94121a0512051a850a8918484a1a0818031) = box17503_2_gram180_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x8051512021a9927697a172a1a251a94121a0512051a850a8918484a1a0818031 box17503_2_gram180_run0_eq (box17503_2_gram180_run8_eq)

def box17503_2_gram180 : Tree 11 := .close 16 0x8051512021a9927697a172a1a251a94121a0512051a850a8918484a1a0818031
private theorem box17503_2_gram180_checked : box17503_2_gram180.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram178_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram180_run (by decide +kernel)

def box17503_2_gram178 : Tree 11 := .split 6 0x512050a8a0414031438184a1 1 8 (183019345433864) box17503_2_gram179 box17503_2_gram180
private theorem box17503_2_gram178_checked : box17503_2_gram178.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram174_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram178_run box17503_2_gram178_left_eq box17503_2_gram178_right_eq box17503_2_gram179_checked box17503_2_gram180_checked

def box17503_2_gram174 : Tree 11 := .split 2 0x4031a081 8 10 (-130949914761346) box17503_2_gram175 box17503_2_gram178
private theorem box17503_2_gram174_checked : box17503_2_gram174.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram170_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram174_run box17503_2_gram174_left_eq box17503_2_gram174_right_eq box17503_2_gram175_checked box17503_2_gram178_checked

def box17503_2_gram170 : Tree 11 := .split 4 0xa341438184318031 1 10 (53481017520955) box17503_2_gram171 box17503_2_gram174
private theorem box17503_2_gram170_checked : box17503_2_gram170.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram164_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram170_run box17503_2_gram170_left_eq box17503_2_gram170_right_eq box17503_2_gram171_checked box17503_2_gram174_checked

def box17503_2_gram164 : Tree 11 := .split 2 0x53a8a285 1 8 (170531361739392) box17503_2_gram165 box17503_2_gram170
private theorem box17503_2_gram164_checked : box17503_2_gram164.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram163_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram164_run box17503_2_gram164_left_eq box17503_2_gram164_right_eq box17503_2_gram165_checked box17503_2_gram170_checked

private theorem box17503_2_gram181_run : box17503_2_gram163_right.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram163_right :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram163_right

private def box17503_2_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram163_right 0 0 1 8 (170531361739392) false).map Grid.toRows)
private def box17503_2_gram181_left : Option (Grid 11) := box17503_2_gram181_leftRows.map Grid.ofRows
private theorem box17503_2_gram181_left_eq : splitChild? row17503Orientation.signs box17503_2_gram163_right 0 0 1 8 (170531361739392) false = box17503_2_gram181_left := by decide +kernel

private def box17503_2_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram163_right 0 0 1 8 (170531361739392) true).map Grid.toRows)
private def box17503_2_gram181_right : Option (Grid 11) := box17503_2_gram181_rightRows.map Grid.ofRows
private theorem box17503_2_gram181_right_eq : splitChild? row17503Orientation.signs box17503_2_gram163_right 0 0 1 8 (170531361739392) true = box17503_2_gram181_right := by decide +kernel

private def box17503_2_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram181_left.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a950879276a97475a174a197817481a251725175a851a85187a08791837083a07387a1938175a887a3a3818031))).map Grid.toRows)
private def box17503_2_gram182_run0 : Option (Grid 11) := box17503_2_gram182_run0Rows.map Grid.ofRows
private theorem box17503_2_gram182_run0_eq : (box17503_2_gram181_left.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a950879276a97475a174a197817481a251725175a851a85187a08791837083a07387a1938175a887a3a3818031)) = box17503_2_gram182_run0 := by decide +kernel

private def box17503_2_gram182_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram182_run0.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a950879276a97475a174a197817481a251725175a851a85187a0879183))).map Grid.toRows)
private def box17503_2_gram182_run8 : Option (Grid 11) := box17503_2_gram182_run8Rows.map Grid.ofRows
private theorem box17503_2_gram182_run8_eq : (box17503_2_gram182_run0.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a950879276a97475a174a197817481a251725175a851a85187a0879183)) = box17503_2_gram182_run8 := by decide +kernel

private def box17503_2_gram182_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram182_run8.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a950879276a97475a174a19781))).map Grid.toRows)
private def box17503_2_gram182_run16 : Option (Grid 11) := box17503_2_gram182_run16Rows.map Grid.ofRows
private theorem box17503_2_gram182_run16_eq : (box17503_2_gram182_run8.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a950879276a97475a174a19781)) = box17503_2_gram182_run16 := by decide +kernel

private def box17503_2_gram182_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram182_run16.bind (run row17503Orientation.signs 3 0xa25121a05120))).map Grid.toRows)
private def box17503_2_gram182_run24 : Option (Grid 11) := box17503_2_gram182_run24Rows.map Grid.ofRows
private theorem box17503_2_gram182_run24_eq : (box17503_2_gram182_run16.bind (run row17503Orientation.signs 3 0xa25121a05120)) = box17503_2_gram182_run24 := by decide +kernel

private theorem box17503_2_gram182_run : box17503_2_gram181_left.bind (run row17503Orientation.signs 27 0xa25121a05120a21021a950879276a97475a174a197817481a251725175a851a85187a08791837083a07387a1938175a887a3a3818031) = box17503_2_gram182_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa25121a05120a21021a950879276a97475a174a197817481a251725175a851a85187a08791837083a07387a1938175a887a3a3818031 box17503_2_gram182_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa25121a05120a21021a950879276a97475a174a197817481a251725175a851a85187a0879183 box17503_2_gram182_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa25121a05120a21021a950879276a97475a174a19781 box17503_2_gram182_run16_eq (box17503_2_gram182_run24_eq)))

def box17503_2_gram182 : Tree 11 := .close 27 0xa25121a05120a21021a950879276a97475a174a197817481a251725175a851a85187a08791837083a07387a1938175a887a3a3818031
private theorem box17503_2_gram182_checked : box17503_2_gram182.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram181_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram182_run (by decide +kernel)

private def box17503_2_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram181_right.bind (run row17503Orientation.signs 2 0x84318031))).map Grid.toRows)
private def box17503_2_gram183_run0 : Option (Grid 11) := box17503_2_gram183_run0Rows.map Grid.ofRows
private theorem box17503_2_gram183_run0_eq : (box17503_2_gram181_right.bind (run row17503Orientation.signs 2 0x84318031)) = box17503_2_gram183_run0 := by decide +kernel

private theorem box17503_2_gram183_run : box17503_2_gram181_right.bind (run row17503Orientation.signs 2 0x84318031) = box17503_2_gram183_run0 :=
  box17503_2_gram183_run0_eq

private def box17503_2_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram183_run0 0 0 8 10 (-105126949014550) false).map Grid.toRows)
private def box17503_2_gram183_left : Option (Grid 11) := box17503_2_gram183_leftRows.map Grid.ofRows
private theorem box17503_2_gram183_left_eq : splitChild? row17503Orientation.signs box17503_2_gram183_run0 0 0 8 10 (-105126949014550) false = box17503_2_gram183_left := by decide +kernel

private def box17503_2_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram183_run0 0 0 8 10 (-105126949014550) true).map Grid.toRows)
private def box17503_2_gram183_right : Option (Grid 11) := box17503_2_gram183_rightRows.map Grid.ofRows
private theorem box17503_2_gram183_right_eq : splitChild? row17503Orientation.signs box17503_2_gram183_run0 0 0 8 10 (-105126949014550) true = box17503_2_gram183_right := by decide +kernel

private def box17503_2_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram183_left.bind (run row17503Orientation.signs 8 0x82a597a4a25172515187a08771a487a174a1745187a575a154a1a041403151a85183438153a884a1a381a081))).map Grid.toRows)
private def box17503_2_gram184_run0 : Option (Grid 11) := box17503_2_gram184_run0Rows.map Grid.ofRows
private theorem box17503_2_gram184_run0_eq : (box17503_2_gram183_left.bind (run row17503Orientation.signs 8 0x82a597a4a25172515187a08771a487a174a1745187a575a154a1a041403151a85183438153a884a1a381a081)) = box17503_2_gram184_run0 := by decide +kernel

private def box17503_2_gram184_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram184_run0.bind (run row17503Orientation.signs 8 0x82a597a4a25172515187a08771a487a174a1745187a575a154a1a041))).map Grid.toRows)
private def box17503_2_gram184_run8 : Option (Grid 11) := box17503_2_gram184_run8Rows.map Grid.ofRows
private theorem box17503_2_gram184_run8_eq : (box17503_2_gram184_run0.bind (run row17503Orientation.signs 8 0x82a597a4a25172515187a08771a487a174a1745187a575a154a1a041)) = box17503_2_gram184_run8 := by decide +kernel

private def box17503_2_gram184_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram184_run8.bind (run row17503Orientation.signs 6 0x82a597a4a25172515187a087))).map Grid.toRows)
private def box17503_2_gram184_run16 : Option (Grid 11) := box17503_2_gram184_run16Rows.map Grid.ofRows
private theorem box17503_2_gram184_run16_eq : (box17503_2_gram184_run8.bind (run row17503Orientation.signs 6 0x82a597a4a25172515187a087)) = box17503_2_gram184_run16 := by decide +kernel

private theorem box17503_2_gram184_run : box17503_2_gram183_left.bind (run row17503Orientation.signs 22 0x82a597a4a25172515187a08771a487a174a1745187a575a154a1a041403151a85183438153a884a1a381a081) = box17503_2_gram184_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x82a597a4a25172515187a08771a487a174a1745187a575a154a1a041403151a85183438153a884a1a381a081 box17503_2_gram184_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x82a597a4a25172515187a08771a487a174a1745187a575a154a1a041 box17503_2_gram184_run8_eq (box17503_2_gram184_run16_eq))

private def box17503_2_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram184_run16 0 0 1 10 (53481017520955) false).map Grid.toRows)
private def box17503_2_gram184_left : Option (Grid 11) := box17503_2_gram184_leftRows.map Grid.ofRows
private theorem box17503_2_gram184_left_eq : splitChild? row17503Orientation.signs box17503_2_gram184_run16 0 0 1 10 (53481017520955) false = box17503_2_gram184_left := by decide +kernel

private def box17503_2_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram184_run16 0 0 1 10 (53481017520955) true).map Grid.toRows)
private def box17503_2_gram184_right : Option (Grid 11) := box17503_2_gram184_rightRows.map Grid.ofRows
private theorem box17503_2_gram184_right_eq : splitChild? row17503Orientation.signs box17503_2_gram184_run16 0 0 1 10 (53481017520955) true = box17503_2_gram184_right := by decide +kernel

private def box17503_2_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram184_left.bind (run row17503Orientation.signs 8 0x934292a142a14381a251425121a05120321021a94298a0875087927682a597a493849184a97487a184a174a1a081a2517251a04121a0))).map Grid.toRows)
private def box17503_2_gram185_run0 : Option (Grid 11) := box17503_2_gram185_run0Rows.map Grid.ofRows
private theorem box17503_2_gram185_run0_eq : (box17503_2_gram184_left.bind (run row17503Orientation.signs 8 0x934292a142a14381a251425121a05120321021a94298a0875087927682a597a493849184a97487a184a174a1a081a2517251a04121a0)) = box17503_2_gram185_run0 := by decide +kernel

private def box17503_2_gram185_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram185_run0.bind (run row17503Orientation.signs 8 0x934292a142a14381a251425121a05120321021a94298a0875087927682a597a493849184a974))).map Grid.toRows)
private def box17503_2_gram185_run8 : Option (Grid 11) := box17503_2_gram185_run8Rows.map Grid.ofRows
private theorem box17503_2_gram185_run8_eq : (box17503_2_gram185_run0.bind (run row17503Orientation.signs 8 0x934292a142a14381a251425121a05120321021a94298a0875087927682a597a493849184a974)) = box17503_2_gram185_run8 := by decide +kernel

private def box17503_2_gram185_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram185_run8.bind (run row17503Orientation.signs 8 0x934292a142a14381a251425121a05120321021a94298))).map Grid.toRows)
private def box17503_2_gram185_run16 : Option (Grid 11) := box17503_2_gram185_run16Rows.map Grid.ofRows
private theorem box17503_2_gram185_run16_eq : (box17503_2_gram185_run8.bind (run row17503Orientation.signs 8 0x934292a142a14381a251425121a05120321021a94298)) = box17503_2_gram185_run16 := by decide +kernel

private def box17503_2_gram185_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram185_run16.bind (run row17503Orientation.signs 3 0x934292a142a1))).map Grid.toRows)
private def box17503_2_gram185_run24 : Option (Grid 11) := box17503_2_gram185_run24Rows.map Grid.ofRows
private theorem box17503_2_gram185_run24_eq : (box17503_2_gram185_run16.bind (run row17503Orientation.signs 3 0x934292a142a1)) = box17503_2_gram185_run24 := by decide +kernel

private theorem box17503_2_gram185_run : box17503_2_gram184_left.bind (run row17503Orientation.signs 27 0x934292a142a14381a251425121a05120321021a94298a0875087927682a597a493849184a97487a184a174a1a081a2517251a04121a0) = box17503_2_gram185_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x934292a142a14381a251425121a05120321021a94298a0875087927682a597a493849184a97487a184a174a1a081a2517251a04121a0 box17503_2_gram185_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x934292a142a14381a251425121a05120321021a94298a0875087927682a597a493849184a974 box17503_2_gram185_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x934292a142a14381a251425121a05120321021a94298 box17503_2_gram185_run16_eq (box17503_2_gram185_run24_eq)))

def box17503_2_gram185 : Tree 11 := .close 27 0x934292a142a14381a251425121a05120321021a94298a0875087927682a597a493849184a97487a184a174a1a081a2517251a04121a0
private theorem box17503_2_gram185_checked : box17503_2_gram185.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram184_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram185_run (by decide +kernel)

private def box17503_2_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram184_right.bind (run row17503Orientation.signs 8 0x9184849391834392934242a14381a25142512130321021a951a84298927697a49384a97484a174a154a1))).map Grid.toRows)
private def box17503_2_gram186_run0 : Option (Grid 11) := box17503_2_gram186_run0Rows.map Grid.ofRows
private theorem box17503_2_gram186_run0_eq : (box17503_2_gram184_right.bind (run row17503Orientation.signs 8 0x9184849391834392934242a14381a25142512130321021a951a84298927697a49384a97484a174a154a1)) = box17503_2_gram186_run0 := by decide +kernel

private def box17503_2_gram186_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram186_run0.bind (run row17503Orientation.signs 8 0x9184849391834392934242a14381a25142512130321021a951a8))).map Grid.toRows)
private def box17503_2_gram186_run8 : Option (Grid 11) := box17503_2_gram186_run8Rows.map Grid.ofRows
private theorem box17503_2_gram186_run8_eq : (box17503_2_gram186_run0.bind (run row17503Orientation.signs 8 0x9184849391834392934242a14381a25142512130321021a951a8)) = box17503_2_gram186_run8 := by decide +kernel

private def box17503_2_gram186_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram186_run8.bind (run row17503Orientation.signs 5 0x91848493918343929342))).map Grid.toRows)
private def box17503_2_gram186_run16 : Option (Grid 11) := box17503_2_gram186_run16Rows.map Grid.ofRows
private theorem box17503_2_gram186_run16_eq : (box17503_2_gram186_run8.bind (run row17503Orientation.signs 5 0x91848493918343929342)) = box17503_2_gram186_run16 := by decide +kernel

private theorem box17503_2_gram186_run : box17503_2_gram184_right.bind (run row17503Orientation.signs 21 0x9184849391834392934242a14381a25142512130321021a951a84298927697a49384a97484a174a154a1) = box17503_2_gram186_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x9184849391834392934242a14381a25142512130321021a951a84298927697a49384a97484a174a154a1 box17503_2_gram186_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x9184849391834392934242a14381a25142512130321021a951a8 box17503_2_gram186_run8_eq (box17503_2_gram186_run16_eq))

def box17503_2_gram186 : Tree 11 := .close 21 0x9184849391834392934242a14381a25142512130321021a951a84298927697a49384a97484a174a154a1
private theorem box17503_2_gram186_checked : box17503_2_gram186.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram184_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram186_run (by decide +kernel)

def box17503_2_gram184 : Tree 11 := .split 22 0x82a597a4a25172515187a08771a487a174a1745187a575a154a1a041403151a85183438153a884a1a381a081 1 10 (53481017520955) box17503_2_gram185 box17503_2_gram186
private theorem box17503_2_gram184_checked : box17503_2_gram184.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram183_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram184_run box17503_2_gram184_left_eq box17503_2_gram184_right_eq box17503_2_gram185_checked box17503_2_gram186_checked

private def box17503_2_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram183_right.bind (run row17503Orientation.signs 8 0xa94292a142a1a251a92121a021a9429851879276a285a9747251425182a021a082a597a475a174a154a17481a25151a85187a08787a1a08175a887a3a08384a1a381))).map Grid.toRows)
private def box17503_2_gram187_run0 : Option (Grid 11) := box17503_2_gram187_run0Rows.map Grid.ofRows
private theorem box17503_2_gram187_run0_eq : (box17503_2_gram183_right.bind (run row17503Orientation.signs 8 0xa94292a142a1a251a92121a021a9429851879276a285a9747251425182a021a082a597a475a174a154a17481a25151a85187a08787a1a08175a887a3a08384a1a381)) = box17503_2_gram187_run0 := by decide +kernel

private def box17503_2_gram187_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram187_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a251a92121a021a9429851879276a285a9747251425182a021a082a597a475a174a154a17481a25151a85187))).map Grid.toRows)
private def box17503_2_gram187_run8 : Option (Grid 11) := box17503_2_gram187_run8Rows.map Grid.ofRows
private theorem box17503_2_gram187_run8_eq : (box17503_2_gram187_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a251a92121a021a9429851879276a285a9747251425182a021a082a597a475a174a154a17481a25151a85187)) = box17503_2_gram187_run8 := by decide +kernel

private def box17503_2_gram187_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram187_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a251a92121a021a9429851879276a285a9747251425182a021a082a5))).map Grid.toRows)
private def box17503_2_gram187_run16 : Option (Grid 11) := box17503_2_gram187_run16Rows.map Grid.ofRows
private theorem box17503_2_gram187_run16_eq : (box17503_2_gram187_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a251a92121a021a9429851879276a285a9747251425182a021a082a5)) = box17503_2_gram187_run16 := by decide +kernel

private def box17503_2_gram187_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram187_run16.bind (run row17503Orientation.signs 8 0xa94292a142a1a251a92121a021a942985187))).map Grid.toRows)
private def box17503_2_gram187_run24 : Option (Grid 11) := box17503_2_gram187_run24Rows.map Grid.ofRows
private theorem box17503_2_gram187_run24_eq : (box17503_2_gram187_run16.bind (run row17503Orientation.signs 8 0xa94292a142a1a251a92121a021a942985187)) = box17503_2_gram187_run24 := by decide +kernel

private def box17503_2_gram187_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram187_run24.bind (run row17503Orientation.signs 1 0xa942))).map Grid.toRows)
private def box17503_2_gram187_run32 : Option (Grid 11) := box17503_2_gram187_run32Rows.map Grid.ofRows
private theorem box17503_2_gram187_run32_eq : (box17503_2_gram187_run24.bind (run row17503Orientation.signs 1 0xa942)) = box17503_2_gram187_run32 := by decide +kernel

private theorem box17503_2_gram187_run : box17503_2_gram183_right.bind (run row17503Orientation.signs 33 0xa94292a142a1a251a92121a021a9429851879276a285a9747251425182a021a082a597a475a174a154a17481a25151a85187a08787a1a08175a887a3a08384a1a381) = box17503_2_gram187_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa94292a142a1a251a92121a021a9429851879276a285a9747251425182a021a082a597a475a174a154a17481a25151a85187a08787a1a08175a887a3a08384a1a381 box17503_2_gram187_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa94292a142a1a251a92121a021a9429851879276a285a9747251425182a021a082a597a475a174a154a17481a25151a85187 box17503_2_gram187_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa94292a142a1a251a92121a021a9429851879276a285a9747251425182a021a082a5 box17503_2_gram187_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa94292a142a1a251a92121a021a942985187 box17503_2_gram187_run24_eq (box17503_2_gram187_run32_eq))))

def box17503_2_gram187 : Tree 11 := .close 33 0xa94292a142a1a251a92121a021a9429851879276a285a9747251425182a021a082a597a475a174a154a17481a25151a85187a08787a1a08175a887a3a08384a1a381
private theorem box17503_2_gram187_checked : box17503_2_gram187.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram183_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram187_run (by decide +kernel)

def box17503_2_gram183 : Tree 11 := .split 2 0x84318031 8 10 (-105126949014550) box17503_2_gram184 box17503_2_gram187
private theorem box17503_2_gram183_checked : box17503_2_gram183.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram181_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram183_run box17503_2_gram183_left_eq box17503_2_gram183_right_eq box17503_2_gram184_checked box17503_2_gram187_checked

def box17503_2_gram181 : Tree 11 := .split 0 0x0 1 8 (170531361739392) box17503_2_gram182 box17503_2_gram183
private theorem box17503_2_gram181_checked : box17503_2_gram181.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram163_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram181_run box17503_2_gram181_left_eq box17503_2_gram181_right_eq box17503_2_gram182_checked box17503_2_gram183_checked

def box17503_2_gram163 : Tree 11 := .split 0 0x0 8 10 (-118038431887948) box17503_2_gram164 box17503_2_gram181
theorem box17503_2_gram163_checked : box17503_2_gram163.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram162_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram163_run box17503_2_gram163_left_eq box17503_2_gram163_right_eq box17503_2_gram164_checked box17503_2_gram181_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
