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
private theorem box17503_12_gram163_run : box17503_12_gram162_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram162_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram162_left

private def box17503_12_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram162_left 0 0 8 10 (-174951694146126) false).map Grid.toRows)
private def box17503_12_gram163_left : Option (Grid 11) := box17503_12_gram163_leftRows.map Grid.ofRows
private theorem box17503_12_gram163_left_eq : splitChild? row17503Orientation.signs box17503_12_gram162_left 0 0 8 10 (-174951694146126) false = box17503_12_gram163_left := by decide +kernel

private def box17503_12_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram162_left 0 0 8 10 (-174951694146126) true).map Grid.toRows)
private def box17503_12_gram163_right : Option (Grid 11) := box17503_12_gram163_rightRows.map Grid.ofRows
private theorem box17503_12_gram163_right_eq : splitChild? row17503Orientation.signs box17503_12_gram162_left 0 0 8 10 (-174951694146126) true = box17503_12_gram163_right := by decide +kernel

private def box17503_12_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram163_left.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_12_gram164_run0 : Option (Grid 11) := box17503_12_gram164_run0Rows.map Grid.ofRows
private theorem box17503_12_gram164_run0_eq : (box17503_12_gram163_left.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_12_gram164_run0 := by decide +kernel

private theorem box17503_12_gram164_run : box17503_12_gram163_left.bind (run row17503Orientation.signs 1 0x84a1) = box17503_12_gram164_run0 :=
  box17503_12_gram164_run0_eq

private def box17503_12_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram164_run0 0 0 1 8 (127412003606019) false).map Grid.toRows)
private def box17503_12_gram164_left : Option (Grid 11) := box17503_12_gram164_leftRows.map Grid.ofRows
private theorem box17503_12_gram164_left_eq : splitChild? row17503Orientation.signs box17503_12_gram164_run0 0 0 1 8 (127412003606019) false = box17503_12_gram164_left := by decide +kernel

private def box17503_12_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram164_run0 0 0 1 8 (127412003606019) true).map Grid.toRows)
private def box17503_12_gram164_right : Option (Grid 11) := box17503_12_gram164_rightRows.map Grid.ofRows
private theorem box17503_12_gram164_right_eq : splitChild? row17503Orientation.signs box17503_12_gram164_run0 0 0 1 8 (127412003606019) true = box17503_12_gram164_right := by decide +kernel

private def box17503_12_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram164_left.bind (run row17503Orientation.signs 8 0x9081a98090a1a0419041a984918484a1a08140818031))).map Grid.toRows)
private def box17503_12_gram165_run0 : Option (Grid 11) := box17503_12_gram165_run0Rows.map Grid.ofRows
private theorem box17503_12_gram165_run0_eq : (box17503_12_gram164_left.bind (run row17503Orientation.signs 8 0x9081a98090a1a0419041a984918484a1a08140818031)) = box17503_12_gram165_run0 := by decide +kernel

private def box17503_12_gram165_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram165_run0.bind (run row17503Orientation.signs 3 0x9081a98090a1))).map Grid.toRows)
private def box17503_12_gram165_run8 : Option (Grid 11) := box17503_12_gram165_run8Rows.map Grid.ofRows
private theorem box17503_12_gram165_run8_eq : (box17503_12_gram165_run0.bind (run row17503Orientation.signs 3 0x9081a98090a1)) = box17503_12_gram165_run8 := by decide +kernel

private theorem box17503_12_gram165_run : box17503_12_gram164_left.bind (run row17503Orientation.signs 11 0x9081a98090a1a0419041a984918484a1a08140818031) = box17503_12_gram165_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x9081a98090a1a0419041a984918484a1a08140818031 box17503_12_gram165_run0_eq (box17503_12_gram165_run8_eq)

private def box17503_12_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram165_run8 0 0 1 10 (63107408756382) false).map Grid.toRows)
private def box17503_12_gram165_left : Option (Grid 11) := box17503_12_gram165_leftRows.map Grid.ofRows
private theorem box17503_12_gram165_left_eq : splitChild? row17503Orientation.signs box17503_12_gram165_run8 0 0 1 10 (63107408756382) false = box17503_12_gram165_left := by decide +kernel

private def box17503_12_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram165_run8 0 0 1 10 (63107408756382) true).map Grid.toRows)
private def box17503_12_gram165_right : Option (Grid 11) := box17503_12_gram165_rightRows.map Grid.ofRows
private theorem box17503_12_gram165_right_eq : splitChild? row17503Orientation.signs box17503_12_gram165_run8 0 0 1 10 (63107408756382) true = box17503_12_gram165_right := by decide +kernel

private def box17503_12_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram165_left.bind (run row17503Orientation.signs 8 0x518364a953a8a980a310908484a1a081))).map Grid.toRows)
private def box17503_12_gram166_run0 : Option (Grid 11) := box17503_12_gram166_run0Rows.map Grid.ofRows
private theorem box17503_12_gram166_run0_eq : (box17503_12_gram165_left.bind (run row17503Orientation.signs 8 0x518364a953a8a980a310908484a1a081)) = box17503_12_gram166_run0 := by decide +kernel

private theorem box17503_12_gram166_run : box17503_12_gram165_left.bind (run row17503Orientation.signs 8 0x518364a953a8a980a310908484a1a081) = box17503_12_gram166_run0 :=
  box17503_12_gram166_run0_eq

private def box17503_12_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram166_run0 0 0 8 10 (-187378836967209) false).map Grid.toRows)
private def box17503_12_gram166_left : Option (Grid 11) := box17503_12_gram166_leftRows.map Grid.ofRows
private theorem box17503_12_gram166_left_eq : splitChild? row17503Orientation.signs box17503_12_gram166_run0 0 0 8 10 (-187378836967209) false = box17503_12_gram166_left := by decide +kernel

private def box17503_12_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram166_run0 0 0 8 10 (-187378836967209) true).map Grid.toRows)
private def box17503_12_gram166_right : Option (Grid 11) := box17503_12_gram166_rightRows.map Grid.ofRows
private theorem box17503_12_gram166_right_eq : splitChild? row17503Orientation.signs box17503_12_gram166_run0 0 0 8 10 (-187378836967209) true = box17503_12_gram166_right := by decide +kernel

private def box17503_12_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram166_left.bind (run row17503Orientation.signs 8 0x869086508620652086a960a950a890a6a0965062605260a1a671657161a9a69797a691a4619475a1a98075a851a850a8908497a187a190a1a081408184a0a980))).map Grid.toRows)
private def box17503_12_gram167_run0 : Option (Grid 11) := box17503_12_gram167_run0Rows.map Grid.ofRows
private theorem box17503_12_gram167_run0_eq : (box17503_12_gram166_left.bind (run row17503Orientation.signs 8 0x869086508620652086a960a950a890a6a0965062605260a1a671657161a9a69797a691a4619475a1a98075a851a850a8908497a187a190a1a081408184a0a980)) = box17503_12_gram167_run0 := by decide +kernel

private def box17503_12_gram167_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram167_run0.bind (run row17503Orientation.signs 8 0x869086508620652086a960a950a890a6a0965062605260a1a671657161a9a69797a691a4619475a1a98075a851a850a8))).map Grid.toRows)
private def box17503_12_gram167_run8 : Option (Grid 11) := box17503_12_gram167_run8Rows.map Grid.ofRows
private theorem box17503_12_gram167_run8_eq : (box17503_12_gram167_run0.bind (run row17503Orientation.signs 8 0x869086508620652086a960a950a890a6a0965062605260a1a671657161a9a69797a691a4619475a1a98075a851a850a8)) = box17503_12_gram167_run8 := by decide +kernel

private def box17503_12_gram167_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram167_run8.bind (run row17503Orientation.signs 8 0x869086508620652086a960a950a890a6a0965062605260a1a671657161a9a697))).map Grid.toRows)
private def box17503_12_gram167_run16 : Option (Grid 11) := box17503_12_gram167_run16Rows.map Grid.ofRows
private theorem box17503_12_gram167_run16_eq : (box17503_12_gram167_run8.bind (run row17503Orientation.signs 8 0x869086508620652086a960a950a890a6a0965062605260a1a671657161a9a697)) = box17503_12_gram167_run16 := by decide +kernel

private def box17503_12_gram167_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram167_run16.bind (run row17503Orientation.signs 8 0x869086508620652086a960a950a890a6))).map Grid.toRows)
private def box17503_12_gram167_run24 : Option (Grid 11) := box17503_12_gram167_run24Rows.map Grid.ofRows
private theorem box17503_12_gram167_run24_eq : (box17503_12_gram167_run16.bind (run row17503Orientation.signs 8 0x869086508620652086a960a950a890a6)) = box17503_12_gram167_run24 := by decide +kernel

private theorem box17503_12_gram167_run : box17503_12_gram166_left.bind (run row17503Orientation.signs 32 0x869086508620652086a960a950a890a6a0965062605260a1a671657161a9a69797a691a4619475a1a98075a851a850a8908497a187a190a1a081408184a0a980) = box17503_12_gram167_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x869086508620652086a960a950a890a6a0965062605260a1a671657161a9a69797a691a4619475a1a98075a851a850a8908497a187a190a1a081408184a0a980 box17503_12_gram167_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x869086508620652086a960a950a890a6a0965062605260a1a671657161a9a69797a691a4619475a1a98075a851a850a8 box17503_12_gram167_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x869086508620652086a960a950a890a6a0965062605260a1a671657161a9a697 box17503_12_gram167_run16_eq (box17503_12_gram167_run24_eq)))

def box17503_12_gram167 : Tree 11 := .close 32 0x869086508620652086a960a950a890a6a0965062605260a1a671657161a9a69797a691a4619475a1a98075a851a850a8908497a187a190a1a081408184a0a980
private theorem box17503_12_gram167_checked : box17503_12_gram167.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram166_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram167_run (by decide +kernel)

private def box17503_12_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram166_right.bind (run row17503Orientation.signs 8 0xa052a291a9802180824021a950a84296927682a59184908450a2a05297a192a1a251725184a042a021a0a98050a89184a05275a1a25175a851a850a8718387a1a081))).map Grid.toRows)
private def box17503_12_gram168_run0 : Option (Grid 11) := box17503_12_gram168_run0Rows.map Grid.ofRows
private theorem box17503_12_gram168_run0_eq : (box17503_12_gram166_right.bind (run row17503Orientation.signs 8 0xa052a291a9802180824021a950a84296927682a59184908450a2a05297a192a1a251725184a042a021a0a98050a89184a05275a1a25175a851a850a8718387a1a081)) = box17503_12_gram168_run0 := by decide +kernel

private def box17503_12_gram168_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram168_run0.bind (run row17503Orientation.signs 8 0xa052a291a9802180824021a950a84296927682a59184908450a2a05297a192a1a251725184a042a021a0a98050a89184a052))).map Grid.toRows)
private def box17503_12_gram168_run8 : Option (Grid 11) := box17503_12_gram168_run8Rows.map Grid.ofRows
private theorem box17503_12_gram168_run8_eq : (box17503_12_gram168_run0.bind (run row17503Orientation.signs 8 0xa052a291a9802180824021a950a84296927682a59184908450a2a05297a192a1a251725184a042a021a0a98050a89184a052)) = box17503_12_gram168_run8 := by decide +kernel

private def box17503_12_gram168_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram168_run8.bind (run row17503Orientation.signs 8 0xa052a291a9802180824021a950a84296927682a59184908450a2a05297a192a1a251))).map Grid.toRows)
private def box17503_12_gram168_run16 : Option (Grid 11) := box17503_12_gram168_run16Rows.map Grid.ofRows
private theorem box17503_12_gram168_run16_eq : (box17503_12_gram168_run8.bind (run row17503Orientation.signs 8 0xa052a291a9802180824021a950a84296927682a59184908450a2a05297a192a1a251)) = box17503_12_gram168_run16 := by decide +kernel

private def box17503_12_gram168_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram168_run16.bind (run row17503Orientation.signs 8 0xa052a291a9802180824021a950a842969276))).map Grid.toRows)
private def box17503_12_gram168_run24 : Option (Grid 11) := box17503_12_gram168_run24Rows.map Grid.ofRows
private theorem box17503_12_gram168_run24_eq : (box17503_12_gram168_run16.bind (run row17503Orientation.signs 8 0xa052a291a9802180824021a950a842969276)) = box17503_12_gram168_run24 := by decide +kernel

private def box17503_12_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram168_run24.bind (run row17503Orientation.signs 1 0xa052))).map Grid.toRows)
private def box17503_12_gram168_run32 : Option (Grid 11) := box17503_12_gram168_run32Rows.map Grid.ofRows
private theorem box17503_12_gram168_run32_eq : (box17503_12_gram168_run24.bind (run row17503Orientation.signs 1 0xa052)) = box17503_12_gram168_run32 := by decide +kernel

private theorem box17503_12_gram168_run : box17503_12_gram166_right.bind (run row17503Orientation.signs 33 0xa052a291a9802180824021a950a84296927682a59184908450a2a05297a192a1a251725184a042a021a0a98050a89184a05275a1a25175a851a850a8718387a1a081) = box17503_12_gram168_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa052a291a9802180824021a950a84296927682a59184908450a2a05297a192a1a251725184a042a021a0a98050a89184a05275a1a25175a851a850a8718387a1a081 box17503_12_gram168_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa052a291a9802180824021a950a84296927682a59184908450a2a05297a192a1a251725184a042a021a0a98050a89184a052 box17503_12_gram168_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa052a291a9802180824021a950a84296927682a59184908450a2a05297a192a1a251 box17503_12_gram168_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa052a291a9802180824021a950a842969276 box17503_12_gram168_run24_eq (box17503_12_gram168_run32_eq))))

def box17503_12_gram168 : Tree 11 := .close 33 0xa052a291a9802180824021a950a84296927682a59184908450a2a05297a192a1a251725184a042a021a0a98050a89184a05275a1a25175a851a850a8718387a1a081
private theorem box17503_12_gram168_checked : box17503_12_gram168.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram166_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram168_run (by decide +kernel)

def box17503_12_gram166 : Tree 11 := .split 8 0x518364a953a8a980a310908484a1a081 8 10 (-187378836967209) box17503_12_gram167 box17503_12_gram168
private theorem box17503_12_gram166_checked : box17503_12_gram166.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram165_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram166_run box17503_12_gram166_left_eq box17503_12_gram166_right_eq box17503_12_gram167_checked box17503_12_gram168_checked

private def box17503_12_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram165_right.bind (run row17503Orientation.signs 8 0x6194518364a953a8a697a980a310908497a1a081))).map Grid.toRows)
private def box17503_12_gram169_run0 : Option (Grid 11) := box17503_12_gram169_run0Rows.map Grid.ofRows
private theorem box17503_12_gram169_run0_eq : (box17503_12_gram165_right.bind (run row17503Orientation.signs 8 0x6194518364a953a8a697a980a310908497a1a081)) = box17503_12_gram169_run0 := by decide +kernel

private def box17503_12_gram169_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram169_run0.bind (run row17503Orientation.signs 2 0x61945183))).map Grid.toRows)
private def box17503_12_gram169_run8 : Option (Grid 11) := box17503_12_gram169_run8Rows.map Grid.ofRows
private theorem box17503_12_gram169_run8_eq : (box17503_12_gram169_run0.bind (run row17503Orientation.signs 2 0x61945183)) = box17503_12_gram169_run8 := by decide +kernel

private theorem box17503_12_gram169_run : box17503_12_gram165_right.bind (run row17503Orientation.signs 10 0x6194518364a953a8a697a980a310908497a1a081) = box17503_12_gram169_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x6194518364a953a8a697a980a310908497a1a081 box17503_12_gram169_run0_eq (box17503_12_gram169_run8_eq)

private def box17503_12_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram169_run8 0 0 8 10 (-187378836967209) false).map Grid.toRows)
private def box17503_12_gram169_left : Option (Grid 11) := box17503_12_gram169_leftRows.map Grid.ofRows
private theorem box17503_12_gram169_left_eq : splitChild? row17503Orientation.signs box17503_12_gram169_run8 0 0 8 10 (-187378836967209) false = box17503_12_gram169_left := by decide +kernel

private def box17503_12_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram169_run8 0 0 8 10 (-187378836967209) true).map Grid.toRows)
private def box17503_12_gram169_right : Option (Grid 11) := box17503_12_gram169_rightRows.map Grid.ofRows
private theorem box17503_12_gram169_right_eq : splitChild? row17503Orientation.signs box17503_12_gram169_run8 0 0 8 10 (-187378836967209) true = box17503_12_gram169_right := by decide +kernel

private def box17503_12_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram169_left.bind (run row17503Orientation.signs 8 0x605265a160a1a67161a951a85183a67161a953a8a671a980a31061a991a850a8a69797a690a1a381a081a980))).map Grid.toRows)
private def box17503_12_gram170_run0 : Option (Grid 11) := box17503_12_gram170_run0Rows.map Grid.ofRows
private theorem box17503_12_gram170_run0_eq : (box17503_12_gram169_left.bind (run row17503Orientation.signs 8 0x605265a160a1a67161a951a85183a67161a953a8a671a980a31061a991a850a8a69797a690a1a381a081a980)) = box17503_12_gram170_run0 := by decide +kernel

private def box17503_12_gram170_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram170_run0.bind (run row17503Orientation.signs 8 0x605265a160a1a67161a951a85183a67161a953a8a671a980a31061a9))).map Grid.toRows)
private def box17503_12_gram170_run8 : Option (Grid 11) := box17503_12_gram170_run8Rows.map Grid.ofRows
private theorem box17503_12_gram170_run8_eq : (box17503_12_gram170_run0.bind (run row17503Orientation.signs 8 0x605265a160a1a67161a951a85183a67161a953a8a671a980a31061a9)) = box17503_12_gram170_run8 := by decide +kernel

private def box17503_12_gram170_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram170_run8.bind (run row17503Orientation.signs 6 0x605265a160a1a67161a951a8))).map Grid.toRows)
private def box17503_12_gram170_run16 : Option (Grid 11) := box17503_12_gram170_run16Rows.map Grid.ofRows
private theorem box17503_12_gram170_run16_eq : (box17503_12_gram170_run8.bind (run row17503Orientation.signs 6 0x605265a160a1a67161a951a8)) = box17503_12_gram170_run16 := by decide +kernel

private theorem box17503_12_gram170_run : box17503_12_gram169_left.bind (run row17503Orientation.signs 22 0x605265a160a1a67161a951a85183a67161a953a8a671a980a31061a991a850a8a69797a690a1a381a081a980) = box17503_12_gram170_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x605265a160a1a67161a951a85183a67161a953a8a671a980a31061a991a850a8a69797a690a1a381a081a980 box17503_12_gram170_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x605265a160a1a67161a951a85183a67161a953a8a671a980a31061a9 box17503_12_gram170_run8_eq (box17503_12_gram170_run16_eq))

def box17503_12_gram170 : Tree 11 := .close 22 0x605265a160a1a67161a951a85183a67161a953a8a671a980a31061a991a850a8a69797a690a1a381a081a980
private theorem box17503_12_gram170_checked : box17503_12_gram170.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram169_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram170_run (by decide +kernel)

private def box17503_12_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram169_right.bind (run row17503Orientation.signs 1 0x51a8))).map Grid.toRows)
private def box17503_12_gram171_run0 : Option (Grid 11) := box17503_12_gram171_run0Rows.map Grid.ofRows
private theorem box17503_12_gram171_run0_eq : (box17503_12_gram169_right.bind (run row17503Orientation.signs 1 0x51a8)) = box17503_12_gram171_run0 := by decide +kernel

private theorem box17503_12_gram171_run : box17503_12_gram169_right.bind (run row17503Orientation.signs 1 0x51a8) = box17503_12_gram171_run0 :=
  box17503_12_gram171_run0_eq

private def box17503_12_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram171_run0 0 0 1 8 (115346340908974) false).map Grid.toRows)
private def box17503_12_gram171_left : Option (Grid 11) := box17503_12_gram171_leftRows.map Grid.ofRows
private theorem box17503_12_gram171_left_eq : splitChild? row17503Orientation.signs box17503_12_gram171_run0 0 0 1 8 (115346340908974) false = box17503_12_gram171_left := by decide +kernel

private def box17503_12_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram171_run0 0 0 1 8 (115346340908974) true).map Grid.toRows)
private def box17503_12_gram171_right : Option (Grid 11) := box17503_12_gram171_rightRows.map Grid.ofRows
private theorem box17503_12_gram171_right_eq : splitChild? row17503Orientation.signs box17503_12_gram171_run0 0 0 1 8 (115346340908974) true = box17503_12_gram171_right := by decide +kernel

private def box17503_12_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram171_left.bind (run row17503Orientation.signs 8 0x21877296927682a5a285718387a192a182a172a1a2512180))).map Grid.toRows)
private def box17503_12_gram172_run0 : Option (Grid 11) := box17503_12_gram172_run0Rows.map Grid.ofRows
private theorem box17503_12_gram172_run0_eq : (box17503_12_gram171_left.bind (run row17503Orientation.signs 8 0x21877296927682a5a285718387a192a182a172a1a2512180)) = box17503_12_gram172_run0 := by decide +kernel

private def box17503_12_gram172_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram172_run0.bind (run row17503Orientation.signs 4 0x21877296927682a5))).map Grid.toRows)
private def box17503_12_gram172_run8 : Option (Grid 11) := box17503_12_gram172_run8Rows.map Grid.ofRows
private theorem box17503_12_gram172_run8_eq : (box17503_12_gram172_run0.bind (run row17503Orientation.signs 4 0x21877296927682a5)) = box17503_12_gram172_run8 := by decide +kernel

private theorem box17503_12_gram172_run : box17503_12_gram171_left.bind (run row17503Orientation.signs 12 0x21877296927682a5a285718387a192a182a172a1a2512180) = box17503_12_gram172_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x21877296927682a5a285718387a192a182a172a1a2512180 box17503_12_gram172_run0_eq (box17503_12_gram172_run8_eq)

def box17503_12_gram172 : Tree 11 := .close 12 0x21877296927682a5a285718387a192a182a172a1a2512180
private theorem box17503_12_gram172_checked : box17503_12_gram172.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram171_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram172_run (by decide +kernel)

private def box17503_12_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram171_right.bind (run row17503Orientation.signs 8 0x927692a172a1a2512180215051a850a8a0818031))).map Grid.toRows)
private def box17503_12_gram173_run0 : Option (Grid 11) := box17503_12_gram173_run0Rows.map Grid.ofRows
private theorem box17503_12_gram173_run0_eq : (box17503_12_gram171_right.bind (run row17503Orientation.signs 8 0x927692a172a1a2512180215051a850a8a0818031)) = box17503_12_gram173_run0 := by decide +kernel

private def box17503_12_gram173_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram173_run0.bind (run row17503Orientation.signs 2 0x927692a1))).map Grid.toRows)
private def box17503_12_gram173_run8 : Option (Grid 11) := box17503_12_gram173_run8Rows.map Grid.ofRows
private theorem box17503_12_gram173_run8_eq : (box17503_12_gram173_run0.bind (run row17503Orientation.signs 2 0x927692a1)) = box17503_12_gram173_run8 := by decide +kernel

private theorem box17503_12_gram173_run : box17503_12_gram171_right.bind (run row17503Orientation.signs 10 0x927692a172a1a2512180215051a850a8a0818031) = box17503_12_gram173_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x927692a172a1a2512180215051a850a8a0818031 box17503_12_gram173_run0_eq (box17503_12_gram173_run8_eq)

def box17503_12_gram173 : Tree 11 := .close 10 0x927692a172a1a2512180215051a850a8a0818031
private theorem box17503_12_gram173_checked : box17503_12_gram173.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram171_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram173_run (by decide +kernel)

def box17503_12_gram171 : Tree 11 := .split 1 0x51a8 1 8 (115346340908974) box17503_12_gram172 box17503_12_gram173
private theorem box17503_12_gram171_checked : box17503_12_gram171.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram169_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram171_run box17503_12_gram171_left_eq box17503_12_gram171_right_eq box17503_12_gram172_checked box17503_12_gram173_checked

def box17503_12_gram169 : Tree 11 := .split 10 0x6194518364a953a8a697a980a310908497a1a081 8 10 (-187378836967209) box17503_12_gram170 box17503_12_gram171
private theorem box17503_12_gram169_checked : box17503_12_gram169.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram165_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram169_run box17503_12_gram169_left_eq box17503_12_gram169_right_eq box17503_12_gram170_checked box17503_12_gram171_checked

def box17503_12_gram165 : Tree 11 := .split 11 0x9081a98090a1a0419041a984918484a1a08140818031 1 10 (63107408756382) box17503_12_gram166 box17503_12_gram169
private theorem box17503_12_gram165_checked : box17503_12_gram165.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram164_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram165_run box17503_12_gram165_left_eq box17503_12_gram165_right_eq box17503_12_gram166_checked box17503_12_gram169_checked

private def box17503_12_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram164_right.bind (run row17503Orientation.signs 8 0xa98090a1a0414031a98090a14381a041403191a8a984908384a193814381a0818031))).map Grid.toRows)
private def box17503_12_gram174_run0 : Option (Grid 11) := box17503_12_gram174_run0Rows.map Grid.ofRows
private theorem box17503_12_gram174_run0_eq : (box17503_12_gram164_right.bind (run row17503Orientation.signs 8 0xa98090a1a0414031a98090a14381a041403191a8a984908384a193814381a0818031)) = box17503_12_gram174_run0 := by decide +kernel

private def box17503_12_gram174_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram174_run0.bind (run row17503Orientation.signs 8 0xa98090a1a0414031a98090a14381a0414031))).map Grid.toRows)
private def box17503_12_gram174_run8 : Option (Grid 11) := box17503_12_gram174_run8Rows.map Grid.ofRows
private theorem box17503_12_gram174_run8_eq : (box17503_12_gram174_run0.bind (run row17503Orientation.signs 8 0xa98090a1a0414031a98090a14381a0414031)) = box17503_12_gram174_run8 := by decide +kernel

private def box17503_12_gram174_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram174_run8.bind (run row17503Orientation.signs 1 0xa980))).map Grid.toRows)
private def box17503_12_gram174_run16 : Option (Grid 11) := box17503_12_gram174_run16Rows.map Grid.ofRows
private theorem box17503_12_gram174_run16_eq : (box17503_12_gram174_run8.bind (run row17503Orientation.signs 1 0xa980)) = box17503_12_gram174_run16 := by decide +kernel

private theorem box17503_12_gram174_run : box17503_12_gram164_right.bind (run row17503Orientation.signs 17 0xa98090a1a0414031a98090a14381a041403191a8a984908384a193814381a0818031) = box17503_12_gram174_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa98090a1a0414031a98090a14381a041403191a8a984908384a193814381a0818031 box17503_12_gram174_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa98090a1a0414031a98090a14381a0414031 box17503_12_gram174_run8_eq (box17503_12_gram174_run16_eq))

private def box17503_12_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram174_run16 0 0 1 10 (63107408756382) false).map Grid.toRows)
private def box17503_12_gram174_left : Option (Grid 11) := box17503_12_gram174_leftRows.map Grid.ofRows
private theorem box17503_12_gram174_left_eq : splitChild? row17503Orientation.signs box17503_12_gram174_run16 0 0 1 10 (63107408756382) false = box17503_12_gram174_left := by decide +kernel

private def box17503_12_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram174_run16 0 0 1 10 (63107408756382) true).map Grid.toRows)
private def box17503_12_gram174_right : Option (Grid 11) := box17503_12_gram174_rightRows.map Grid.ofRows
private theorem box17503_12_gram174_right_eq : splitChild? row17503Orientation.signs box17503_12_gram174_run16 0 0 1 10 (63107408756382) true = box17503_12_gram174_right := by decide +kernel

private def box17503_12_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram174_left.bind (run row17503Orientation.signs 8 0x61a9a67161a9a980a69797a6619490a1a0414031a98064a9a69790a14381a980918497a184a190a1a041))).map Grid.toRows)
private def box17503_12_gram175_run0 : Option (Grid 11) := box17503_12_gram175_run0Rows.map Grid.ofRows
private theorem box17503_12_gram175_run0_eq : (box17503_12_gram174_left.bind (run row17503Orientation.signs 8 0x61a9a67161a9a980a69797a6619490a1a0414031a98064a9a69790a14381a980918497a184a190a1a041)) = box17503_12_gram175_run0 := by decide +kernel

private def box17503_12_gram175_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram175_run0.bind (run row17503Orientation.signs 8 0x61a9a67161a9a980a69797a6619490a1a0414031a98064a9a697))).map Grid.toRows)
private def box17503_12_gram175_run8 : Option (Grid 11) := box17503_12_gram175_run8Rows.map Grid.ofRows
private theorem box17503_12_gram175_run8_eq : (box17503_12_gram175_run0.bind (run row17503Orientation.signs 8 0x61a9a67161a9a980a69797a6619490a1a0414031a98064a9a697)) = box17503_12_gram175_run8 := by decide +kernel

private def box17503_12_gram175_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram175_run8.bind (run row17503Orientation.signs 5 0x61a9a67161a9a980a697))).map Grid.toRows)
private def box17503_12_gram175_run16 : Option (Grid 11) := box17503_12_gram175_run16Rows.map Grid.ofRows
private theorem box17503_12_gram175_run16_eq : (box17503_12_gram175_run8.bind (run row17503Orientation.signs 5 0x61a9a67161a9a980a697)) = box17503_12_gram175_run16 := by decide +kernel

private theorem box17503_12_gram175_run : box17503_12_gram174_left.bind (run row17503Orientation.signs 21 0x61a9a67161a9a980a69797a6619490a1a0414031a98064a9a69790a14381a980918497a184a190a1a041) = box17503_12_gram175_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x61a9a67161a9a980a69797a6619490a1a0414031a98064a9a69790a14381a980918497a184a190a1a041 box17503_12_gram175_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x61a9a67161a9a980a69797a6619490a1a0414031a98064a9a697 box17503_12_gram175_run8_eq (box17503_12_gram175_run16_eq))

private def box17503_12_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram175_run16 0 0 8 10 (-187378836967209) false).map Grid.toRows)
private def box17503_12_gram175_left : Option (Grid 11) := box17503_12_gram175_leftRows.map Grid.ofRows
private theorem box17503_12_gram175_left_eq : splitChild? row17503Orientation.signs box17503_12_gram175_run16 0 0 8 10 (-187378836967209) false = box17503_12_gram175_left := by decide +kernel

private def box17503_12_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram175_run16 0 0 8 10 (-187378836967209) true).map Grid.toRows)
private def box17503_12_gram175_right : Option (Grid 11) := box17503_12_gram175_rightRows.map Grid.ofRows
private theorem box17503_12_gram175_right_eq : splitChild? row17503Orientation.signs box17503_12_gram175_run16 0 0 8 10 (-187378836967209) true = box17503_12_gram175_right := by decide +kernel

private def box17503_12_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram175_left.bind (run row17503Orientation.signs 8 0x605265a160a1a671512061a991a851a850a8a671))).map Grid.toRows)
private def box17503_12_gram176_run0 : Option (Grid 11) := box17503_12_gram176_run0Rows.map Grid.ofRows
private theorem box17503_12_gram176_run0_eq : (box17503_12_gram175_left.bind (run row17503Orientation.signs 8 0x605265a160a1a671512061a991a851a850a8a671)) = box17503_12_gram176_run0 := by decide +kernel

private def box17503_12_gram176_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram176_run0.bind (run row17503Orientation.signs 2 0x605265a1))).map Grid.toRows)
private def box17503_12_gram176_run8 : Option (Grid 11) := box17503_12_gram176_run8Rows.map Grid.ofRows
private theorem box17503_12_gram176_run8_eq : (box17503_12_gram176_run0.bind (run row17503Orientation.signs 2 0x605265a1)) = box17503_12_gram176_run8 := by decide +kernel

private theorem box17503_12_gram176_run : box17503_12_gram175_left.bind (run row17503Orientation.signs 10 0x605265a160a1a671512061a991a851a850a8a671) = box17503_12_gram176_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x605265a160a1a671512061a991a851a850a8a671 box17503_12_gram176_run0_eq (box17503_12_gram176_run8_eq)

def box17503_12_gram176 : Tree 11 := .close 10 0x605265a160a1a671512061a991a851a850a8a671
private theorem box17503_12_gram176_checked : box17503_12_gram176.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram175_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram176_run (by decide +kernel)

private def box17503_12_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram175_right.bind (run row17503Orientation.signs 8 0x605265a161a0613060a990a6605265a160a1a671512061a951a850a890a1a081a671))).map Grid.toRows)
private def box17503_12_gram177_run0 : Option (Grid 11) := box17503_12_gram177_run0Rows.map Grid.ofRows
private theorem box17503_12_gram177_run0_eq : (box17503_12_gram175_right.bind (run row17503Orientation.signs 8 0x605265a161a0613060a990a6605265a160a1a671512061a951a850a890a1a081a671)) = box17503_12_gram177_run0 := by decide +kernel

private def box17503_12_gram177_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram177_run0.bind (run row17503Orientation.signs 8 0x605265a161a0613060a990a6605265a160a1))).map Grid.toRows)
private def box17503_12_gram177_run8 : Option (Grid 11) := box17503_12_gram177_run8Rows.map Grid.ofRows
private theorem box17503_12_gram177_run8_eq : (box17503_12_gram177_run0.bind (run row17503Orientation.signs 8 0x605265a161a0613060a990a6605265a160a1)) = box17503_12_gram177_run8 := by decide +kernel

private def box17503_12_gram177_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram177_run8.bind (run row17503Orientation.signs 1 0x6052))).map Grid.toRows)
private def box17503_12_gram177_run16 : Option (Grid 11) := box17503_12_gram177_run16Rows.map Grid.ofRows
private theorem box17503_12_gram177_run16_eq : (box17503_12_gram177_run8.bind (run row17503Orientation.signs 1 0x6052)) = box17503_12_gram177_run16 := by decide +kernel

private theorem box17503_12_gram177_run : box17503_12_gram175_right.bind (run row17503Orientation.signs 17 0x605265a161a0613060a990a6605265a160a1a671512061a951a850a890a1a081a671) = box17503_12_gram177_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x605265a161a0613060a990a6605265a160a1a671512061a951a850a890a1a081a671 box17503_12_gram177_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x605265a161a0613060a990a6605265a160a1 box17503_12_gram177_run8_eq (box17503_12_gram177_run16_eq))

def box17503_12_gram177 : Tree 11 := .close 17 0x605265a161a0613060a990a6605265a160a1a671512061a951a850a890a1a081a671
private theorem box17503_12_gram177_checked : box17503_12_gram177.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram175_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram177_run (by decide +kernel)

def box17503_12_gram175 : Tree 11 := .split 21 0x61a9a67161a9a980a69797a6619490a1a0414031a98064a9a69790a14381a980918497a184a190a1a041 8 10 (-187378836967209) box17503_12_gram176 box17503_12_gram177
private theorem box17503_12_gram175_checked : box17503_12_gram175.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram174_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram175_run box17503_12_gram175_left_eq box17503_12_gram175_right_eq box17503_12_gram176_checked box17503_12_gram177_checked

private def box17503_12_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram174_right.bind (run row17503Orientation.signs 8 0x619490a1a341a041403164a997a1438121a091a8718387a184a1a081))).map Grid.toRows)
private def box17503_12_gram178_run0 : Option (Grid 11) := box17503_12_gram178_run0Rows.map Grid.ofRows
private theorem box17503_12_gram178_run0_eq : (box17503_12_gram174_right.bind (run row17503Orientation.signs 8 0x619490a1a341a041403164a997a1438121a091a8718387a184a1a081)) = box17503_12_gram178_run0 := by decide +kernel

private def box17503_12_gram178_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram178_run0.bind (run row17503Orientation.signs 6 0x619490a1a341a041403164a9))).map Grid.toRows)
private def box17503_12_gram178_run8 : Option (Grid 11) := box17503_12_gram178_run8Rows.map Grid.ofRows
private theorem box17503_12_gram178_run8_eq : (box17503_12_gram178_run0.bind (run row17503Orientation.signs 6 0x619490a1a341a041403164a9)) = box17503_12_gram178_run8 := by decide +kernel

private theorem box17503_12_gram178_run : box17503_12_gram174_right.bind (run row17503Orientation.signs 14 0x619490a1a341a041403164a997a1438121a091a8718387a184a1a081) = box17503_12_gram178_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x619490a1a341a041403164a997a1438121a091a8718387a184a1a081 box17503_12_gram178_run0_eq (box17503_12_gram178_run8_eq)

private def box17503_12_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram178_run8 0 0 8 10 (-187378836967209) false).map Grid.toRows)
private def box17503_12_gram178_left : Option (Grid 11) := box17503_12_gram178_leftRows.map Grid.ofRows
private theorem box17503_12_gram178_left_eq : splitChild? row17503Orientation.signs box17503_12_gram178_run8 0 0 8 10 (-187378836967209) false = box17503_12_gram178_left := by decide +kernel

private def box17503_12_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram178_run8 0 0 8 10 (-187378836967209) true).map Grid.toRows)
private def box17503_12_gram178_right : Option (Grid 11) := box17503_12_gram178_rightRows.map Grid.ofRows
private theorem box17503_12_gram178_right_eq : splitChild? row17503Orientation.signs box17503_12_gram178_run8 0 0 8 10 (-187378836967209) true = box17503_12_gram178_right := by decide +kernel

private def box17503_12_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram178_left.bind (run row17503Orientation.signs 8 0x312021a93298a296927682a597a192a172a19381a671a271934121a0a98061a991a8a098a6977296718387a192a190a1a081a980))).map Grid.toRows)
private def box17503_12_gram179_run0 : Option (Grid 11) := box17503_12_gram179_run0Rows.map Grid.ofRows
private theorem box17503_12_gram179_run0_eq : (box17503_12_gram178_left.bind (run row17503Orientation.signs 8 0x312021a93298a296927682a597a192a172a19381a671a271934121a0a98061a991a8a098a6977296718387a192a190a1a081a980)) = box17503_12_gram179_run0 := by decide +kernel

private def box17503_12_gram179_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram179_run0.bind (run row17503Orientation.signs 8 0x312021a93298a296927682a597a192a172a19381a671a271934121a0a98061a991a8a098))).map Grid.toRows)
private def box17503_12_gram179_run8 : Option (Grid 11) := box17503_12_gram179_run8Rows.map Grid.ofRows
private theorem box17503_12_gram179_run8_eq : (box17503_12_gram179_run0.bind (run row17503Orientation.signs 8 0x312021a93298a296927682a597a192a172a19381a671a271934121a0a98061a991a8a098)) = box17503_12_gram179_run8 := by decide +kernel

private def box17503_12_gram179_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram179_run8.bind (run row17503Orientation.signs 8 0x312021a93298a296927682a597a192a172a19381))).map Grid.toRows)
private def box17503_12_gram179_run16 : Option (Grid 11) := box17503_12_gram179_run16Rows.map Grid.ofRows
private theorem box17503_12_gram179_run16_eq : (box17503_12_gram179_run8.bind (run row17503Orientation.signs 8 0x312021a93298a296927682a597a192a172a19381)) = box17503_12_gram179_run16 := by decide +kernel

private def box17503_12_gram179_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram179_run16.bind (run row17503Orientation.signs 2 0x312021a9))).map Grid.toRows)
private def box17503_12_gram179_run24 : Option (Grid 11) := box17503_12_gram179_run24Rows.map Grid.ofRows
private theorem box17503_12_gram179_run24_eq : (box17503_12_gram179_run16.bind (run row17503Orientation.signs 2 0x312021a9)) = box17503_12_gram179_run24 := by decide +kernel

private theorem box17503_12_gram179_run : box17503_12_gram178_left.bind (run row17503Orientation.signs 26 0x312021a93298a296927682a597a192a172a19381a671a271934121a0a98061a991a8a098a6977296718387a192a190a1a081a980) = box17503_12_gram179_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x312021a93298a296927682a597a192a172a19381a671a271934121a0a98061a991a8a098a6977296718387a192a190a1a081a980 box17503_12_gram179_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x312021a93298a296927682a597a192a172a19381a671a271934121a0a98061a991a8a098 box17503_12_gram179_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x312021a93298a296927682a597a192a172a19381 box17503_12_gram179_run16_eq (box17503_12_gram179_run24_eq)))

def box17503_12_gram179 : Tree 11 := .close 26 0x312021a93298a296927682a597a192a172a19381a671a271934121a0a98061a991a8a098a6977296718387a192a190a1a081a980
private theorem box17503_12_gram179_checked : box17503_12_gram179.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram178_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram179_run (by decide +kernel)

private def box17503_12_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram178_right.bind (run row17503Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box17503_12_gram180_run0 : Option (Grid 11) := box17503_12_gram180_run0Rows.map Grid.ofRows
private theorem box17503_12_gram180_run0_eq : (box17503_12_gram178_right.bind (run row17503Orientation.signs 1 0x53a8)) = box17503_12_gram180_run0 := by decide +kernel

private theorem box17503_12_gram180_run : box17503_12_gram178_right.bind (run row17503Orientation.signs 1 0x53a8) = box17503_12_gram180_run0 :=
  box17503_12_gram180_run0_eq

private def box17503_12_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram180_run0 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram180_left : Option (Grid 11) := box17503_12_gram180_leftRows.map Grid.ofRows
private theorem box17503_12_gram180_left_eq : splitChild? row17503Orientation.signs box17503_12_gram180_run0 0 0 1 8 (139477666303064) false = box17503_12_gram180_left := by decide +kernel

private def box17503_12_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram180_run0 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram180_right : Option (Grid 11) := box17503_12_gram180_rightRows.map Grid.ofRows
private theorem box17503_12_gram180_right_eq : splitChild? row17503Orientation.signs box17503_12_gram180_run0 0 0 1 8 (139477666303064) true = box17503_12_gram180_right := by decide +kernel

private def box17503_12_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram180_left.bind (run row17503Orientation.signs 8 0x21a7729692a1a25121a0a98051a85183a0818031))).map Grid.toRows)
private def box17503_12_gram181_run0 : Option (Grid 11) := box17503_12_gram181_run0Rows.map Grid.ofRows
private theorem box17503_12_gram181_run0_eq : (box17503_12_gram180_left.bind (run row17503Orientation.signs 8 0x21a7729692a1a25121a0a98051a85183a0818031)) = box17503_12_gram181_run0 := by decide +kernel

private def box17503_12_gram181_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram181_run0.bind (run row17503Orientation.signs 2 0x21a77296))).map Grid.toRows)
private def box17503_12_gram181_run8 : Option (Grid 11) := box17503_12_gram181_run8Rows.map Grid.ofRows
private theorem box17503_12_gram181_run8_eq : (box17503_12_gram181_run0.bind (run row17503Orientation.signs 2 0x21a77296)) = box17503_12_gram181_run8 := by decide +kernel

private theorem box17503_12_gram181_run : box17503_12_gram180_left.bind (run row17503Orientation.signs 10 0x21a7729692a1a25121a0a98051a85183a0818031) = box17503_12_gram181_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x21a7729692a1a25121a0a98051a85183a0818031 box17503_12_gram181_run0_eq (box17503_12_gram181_run8_eq)

def box17503_12_gram181 : Tree 11 := .close 10 0x21a7729692a1a25121a0a98051a85183a0818031
private theorem box17503_12_gram181_checked : box17503_12_gram181.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram180_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram181_run (by decide +kernel)

private def box17503_12_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram180_right.bind (run row17503Orientation.signs 8 0x75212180512021a97296927697a175a192a172a121a0a980512091a851a850a8718387a1a0818031))).map Grid.toRows)
private def box17503_12_gram182_run0 : Option (Grid 11) := box17503_12_gram182_run0Rows.map Grid.ofRows
private theorem box17503_12_gram182_run0_eq : (box17503_12_gram180_right.bind (run row17503Orientation.signs 8 0x75212180512021a97296927697a175a192a172a121a0a980512091a851a850a8718387a1a0818031)) = box17503_12_gram182_run0 := by decide +kernel

private def box17503_12_gram182_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram182_run0.bind (run row17503Orientation.signs 8 0x75212180512021a97296927697a175a192a172a121a0a980))).map Grid.toRows)
private def box17503_12_gram182_run8 : Option (Grid 11) := box17503_12_gram182_run8Rows.map Grid.ofRows
private theorem box17503_12_gram182_run8_eq : (box17503_12_gram182_run0.bind (run row17503Orientation.signs 8 0x75212180512021a97296927697a175a192a172a121a0a980)) = box17503_12_gram182_run8 := by decide +kernel

private def box17503_12_gram182_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram182_run8.bind (run row17503Orientation.signs 4 0x75212180512021a9))).map Grid.toRows)
private def box17503_12_gram182_run16 : Option (Grid 11) := box17503_12_gram182_run16Rows.map Grid.ofRows
private theorem box17503_12_gram182_run16_eq : (box17503_12_gram182_run8.bind (run row17503Orientation.signs 4 0x75212180512021a9)) = box17503_12_gram182_run16 := by decide +kernel

private theorem box17503_12_gram182_run : box17503_12_gram180_right.bind (run row17503Orientation.signs 20 0x75212180512021a97296927697a175a192a172a121a0a980512091a851a850a8718387a1a0818031) = box17503_12_gram182_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x75212180512021a97296927697a175a192a172a121a0a980512091a851a850a8718387a1a0818031 box17503_12_gram182_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x75212180512021a97296927697a175a192a172a121a0a980 box17503_12_gram182_run8_eq (box17503_12_gram182_run16_eq))

def box17503_12_gram182 : Tree 11 := .close 20 0x75212180512021a97296927697a175a192a172a121a0a980512091a851a850a8718387a1a0818031
private theorem box17503_12_gram182_checked : box17503_12_gram182.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram180_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram182_run (by decide +kernel)

def box17503_12_gram180 : Tree 11 := .split 1 0x53a8 1 8 (139477666303064) box17503_12_gram181 box17503_12_gram182
private theorem box17503_12_gram180_checked : box17503_12_gram180.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram178_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram180_run box17503_12_gram180_left_eq box17503_12_gram180_right_eq box17503_12_gram181_checked box17503_12_gram182_checked

def box17503_12_gram178 : Tree 11 := .split 14 0x619490a1a341a041403164a997a1438121a091a8718387a184a1a081 8 10 (-187378836967209) box17503_12_gram179 box17503_12_gram180
private theorem box17503_12_gram178_checked : box17503_12_gram178.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram174_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram178_run box17503_12_gram178_left_eq box17503_12_gram178_right_eq box17503_12_gram179_checked box17503_12_gram180_checked

def box17503_12_gram174 : Tree 11 := .split 17 0xa98090a1a0414031a98090a14381a041403191a8a984908384a193814381a0818031 1 10 (63107408756382) box17503_12_gram175 box17503_12_gram178
private theorem box17503_12_gram174_checked : box17503_12_gram174.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram164_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram174_run box17503_12_gram174_left_eq box17503_12_gram174_right_eq box17503_12_gram175_checked box17503_12_gram178_checked

def box17503_12_gram164 : Tree 11 := .split 1 0x84a1 1 8 (127412003606019) box17503_12_gram165 box17503_12_gram174
private theorem box17503_12_gram164_checked : box17503_12_gram164.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram163_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram164_run box17503_12_gram164_left_eq box17503_12_gram164_right_eq box17503_12_gram165_checked box17503_12_gram174_checked

private def box17503_12_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram163_right.bind (run row17503Orientation.signs 6 0x53a8a385a28553a882a5a285))).map Grid.toRows)
private def box17503_12_gram183_run0 : Option (Grid 11) := box17503_12_gram183_run0Rows.map Grid.ofRows
private theorem box17503_12_gram183_run0_eq : (box17503_12_gram163_right.bind (run row17503Orientation.signs 6 0x53a8a385a28553a882a5a285)) = box17503_12_gram183_run0 := by decide +kernel

private theorem box17503_12_gram183_run : box17503_12_gram163_right.bind (run row17503Orientation.signs 6 0x53a8a385a28553a882a5a285) = box17503_12_gram183_run0 :=
  box17503_12_gram183_run0_eq

private def box17503_12_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram183_run0 0 0 1 8 (127412003606019) false).map Grid.toRows)
private def box17503_12_gram183_left : Option (Grid 11) := box17503_12_gram183_leftRows.map Grid.ofRows
private theorem box17503_12_gram183_left_eq : splitChild? row17503Orientation.signs box17503_12_gram183_run0 0 0 1 8 (127412003606019) false = box17503_12_gram183_left := by decide +kernel

private def box17503_12_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram183_run0 0 0 1 8 (127412003606019) true).map Grid.toRows)
private def box17503_12_gram183_right : Option (Grid 11) := box17503_12_gram183_rightRows.map Grid.ofRows
private theorem box17503_12_gram183_right_eq : splitChild? row17503Orientation.signs box17503_12_gram183_run0 0 0 1 8 (127412003606019) true = box17503_12_gram183_right := by decide +kernel

private def box17503_12_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram183_left.bind (run row17503Orientation.signs 7 0xa04175a851a85183408187318031))).map Grid.toRows)
private def box17503_12_gram184_run0 : Option (Grid 11) := box17503_12_gram184_run0Rows.map Grid.ofRows
private theorem box17503_12_gram184_run0_eq : (box17503_12_gram183_left.bind (run row17503Orientation.signs 7 0xa04175a851a85183408187318031)) = box17503_12_gram184_run0 := by decide +kernel

private theorem box17503_12_gram184_run : box17503_12_gram183_left.bind (run row17503Orientation.signs 7 0xa04175a851a85183408187318031) = box17503_12_gram184_run0 :=
  box17503_12_gram184_run0_eq

private def box17503_12_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram184_run0 0 0 1 10 (63107408756382) false).map Grid.toRows)
private def box17503_12_gram184_left : Option (Grid 11) := box17503_12_gram184_leftRows.map Grid.ofRows
private theorem box17503_12_gram184_left_eq : splitChild? row17503Orientation.signs box17503_12_gram184_run0 0 0 1 10 (63107408756382) false = box17503_12_gram184_left := by decide +kernel

private def box17503_12_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram184_run0 0 0 1 10 (63107408756382) true).map Grid.toRows)
private def box17503_12_gram184_right : Option (Grid 11) := box17503_12_gram184_rightRows.map Grid.ofRows
private theorem box17503_12_gram184_right_eq : splitChild? row17503Orientation.signs box17503_12_gram184_run0 0 0 1 10 (63107408756382) true = box17503_12_gram184_right := by decide +kernel

private def box17503_12_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram184_left.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a285728582a0a980a285a07397a175a182a1a371a251a9805187918490847183708387a175a184a1a381a081))).map Grid.toRows)
private def box17503_12_gram185_run0 : Option (Grid 11) := box17503_12_gram185_run0Rows.map Grid.ofRows
private theorem box17503_12_gram185_run0_eq : (box17503_12_gram184_left.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a285728582a0a980a285a07397a175a182a1a371a251a9805187918490847183708387a175a184a1a381a081)) = box17503_12_gram185_run0 := by decide +kernel

private def box17503_12_gram185_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram185_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a285728582a0a980a285a07397a175a182a1a371a251a98051879184))).map Grid.toRows)
private def box17503_12_gram185_run8 : Option (Grid 11) := box17503_12_gram185_run8Rows.map Grid.ofRows
private theorem box17503_12_gram185_run8_eq : (box17503_12_gram185_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a285728582a0a980a285a07397a175a182a1a371a251a98051879184)) = box17503_12_gram185_run8 := by decide +kernel

private def box17503_12_gram185_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram185_run8.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a285728582a0a980a285a073))).map Grid.toRows)
private def box17503_12_gram185_run16 : Option (Grid 11) := box17503_12_gram185_run16Rows.map Grid.ofRows
private theorem box17503_12_gram185_run16_eq : (box17503_12_gram185_run8.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a285728582a0a980a285a073)) = box17503_12_gram185_run16 := by decide +kernel

private def box17503_12_gram185_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram185_run16.bind (run row17503Orientation.signs 3 0x312021a932a8))).map Grid.toRows)
private def box17503_12_gram185_run24 : Option (Grid 11) := box17503_12_gram185_run24Rows.map Grid.ofRows
private theorem box17503_12_gram185_run24_eq : (box17503_12_gram185_run16.bind (run row17503Orientation.signs 3 0x312021a932a8)) = box17503_12_gram185_run24 := by decide +kernel

private theorem box17503_12_gram185_run : box17503_12_gram184_left.bind (run row17503Orientation.signs 27 0x312021a932a8927682a5a285728582a0a980a285a07397a175a182a1a371a251a9805187918490847183708387a175a184a1a381a081) = box17503_12_gram185_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x312021a932a8927682a5a285728582a0a980a285a07397a175a182a1a371a251a9805187918490847183708387a175a184a1a381a081 box17503_12_gram185_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x312021a932a8927682a5a285728582a0a980a285a07397a175a182a1a371a251a98051879184 box17503_12_gram185_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x312021a932a8927682a5a285728582a0a980a285a073 box17503_12_gram185_run16_eq (box17503_12_gram185_run24_eq)))

def box17503_12_gram185 : Tree 11 := .close 27 0x312021a932a8927682a5a285728582a0a980a285a07397a175a182a1a371a251a9805187918490847183708387a175a184a1a381a081
private theorem box17503_12_gram185_checked : box17503_12_gram185.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram184_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram185_run (by decide +kernel)

private theorem box17503_12_gram186_run : box17503_12_gram184_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram184_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram184_right

private def box17503_12_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram184_right 0 0 8 10 (-162524551325044) false).map Grid.toRows)
private def box17503_12_gram186_left : Option (Grid 11) := box17503_12_gram186_leftRows.map Grid.ofRows
private theorem box17503_12_gram186_left_eq : splitChild? row17503Orientation.signs box17503_12_gram184_right 0 0 8 10 (-162524551325044) false = box17503_12_gram186_left := by decide +kernel

private def box17503_12_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram184_right 0 0 8 10 (-162524551325044) true).map Grid.toRows)
private def box17503_12_gram186_right : Option (Grid 11) := box17503_12_gram186_rightRows.map Grid.ofRows
private theorem box17503_12_gram186_right_eq : splitChild? row17503Orientation.signs box17503_12_gram184_right 0 0 8 10 (-162524551325044) true = box17503_12_gram186_right := by decide +kernel

private def box17503_12_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram186_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a1a251218082a59184a25121a0a980a052a25184a021a050a8a052a25150a8a05251a850a8a081))).map Grid.toRows)
private def box17503_12_gram187_run0 : Option (Grid 11) := box17503_12_gram187_run0Rows.map Grid.ofRows
private theorem box17503_12_gram187_run0_eq : (box17503_12_gram186_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a1a251218082a59184a25121a0a980a052a25184a021a050a8a052a25150a8a05251a850a8a081)) = box17503_12_gram187_run0 := by decide +kernel

private def box17503_12_gram187_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram187_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a1a251218082a59184a25121a0a980a052a25184a021a0))).map Grid.toRows)
private def box17503_12_gram187_run8 : Option (Grid 11) := box17503_12_gram187_run8Rows.map Grid.ofRows
private theorem box17503_12_gram187_run8_eq : (box17503_12_gram187_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a1a251218082a59184a25121a0a980a052a25184a021a0)) = box17503_12_gram187_run8 := by decide +kernel

private def box17503_12_gram187_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram187_run8.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a1a251218082a5))).map Grid.toRows)
private def box17503_12_gram187_run16 : Option (Grid 11) := box17503_12_gram187_run16Rows.map Grid.ofRows
private theorem box17503_12_gram187_run16_eq : (box17503_12_gram187_run8.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a1a251218082a5)) = box17503_12_gram187_run16 := by decide +kernel

private def box17503_12_gram187_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram187_run16.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_12_gram187_run24 : Option (Grid 11) := box17503_12_gram187_run24Rows.map Grid.ofRows
private theorem box17503_12_gram187_run24_eq : (box17503_12_gram187_run16.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_12_gram187_run24 := by decide +kernel

private theorem box17503_12_gram187_run : box17503_12_gram186_left.bind (run row17503Orientation.signs 25 0x21a77296a28597a192a182a1a251218082a59184a25121a0a980a052a25184a021a050a8a052a25150a8a05251a850a8a081) = box17503_12_gram187_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x21a77296a28597a192a182a1a251218082a59184a25121a0a980a052a25184a021a050a8a052a25150a8a05251a850a8a081 box17503_12_gram187_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x21a77296a28597a192a182a1a251218082a59184a25121a0a980a052a25184a021a0 box17503_12_gram187_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x21a77296a28597a192a182a1a251218082a5 box17503_12_gram187_run16_eq (box17503_12_gram187_run24_eq)))

def box17503_12_gram187 : Tree 11 := .close 25 0x21a77296a28597a192a182a1a251218082a59184a25121a0a980a052a25184a021a050a8a052a25150a8a05251a850a8a081
private theorem box17503_12_gram187_checked : box17503_12_gram187.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram186_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram187_run (by decide +kernel)

private def box17503_12_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram186_right.bind (run row17503Orientation.signs 8 0x92767285976297a175a192a182a172a1a281a980218082a5a28591849084a05282a14081a2519041873184a0215051a850a8718350a287a184a140a1a081))).map Grid.toRows)
private def box17503_12_gram188_run0 : Option (Grid 11) := box17503_12_gram188_run0Rows.map Grid.ofRows
private theorem box17503_12_gram188_run0_eq : (box17503_12_gram186_right.bind (run row17503Orientation.signs 8 0x92767285976297a175a192a182a172a1a281a980218082a5a28591849084a05282a14081a2519041873184a0215051a850a8718350a287a184a140a1a081)) = box17503_12_gram188_run0 := by decide +kernel

private def box17503_12_gram188_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram188_run0.bind (run row17503Orientation.signs 8 0x92767285976297a175a192a182a172a1a281a980218082a5a28591849084a05282a14081a2519041873184a02150))).map Grid.toRows)
private def box17503_12_gram188_run8 : Option (Grid 11) := box17503_12_gram188_run8Rows.map Grid.ofRows
private theorem box17503_12_gram188_run8_eq : (box17503_12_gram188_run0.bind (run row17503Orientation.signs 8 0x92767285976297a175a192a182a172a1a281a980218082a5a28591849084a05282a14081a2519041873184a02150)) = box17503_12_gram188_run8 := by decide +kernel

private def box17503_12_gram188_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram188_run8.bind (run row17503Orientation.signs 8 0x92767285976297a175a192a182a172a1a281a980218082a5a28591849084))).map Grid.toRows)
private def box17503_12_gram188_run16 : Option (Grid 11) := box17503_12_gram188_run16Rows.map Grid.ofRows
private theorem box17503_12_gram188_run16_eq : (box17503_12_gram188_run8.bind (run row17503Orientation.signs 8 0x92767285976297a175a192a182a172a1a281a980218082a5a28591849084)) = box17503_12_gram188_run16 := by decide +kernel

private def box17503_12_gram188_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram188_run16.bind (run row17503Orientation.signs 7 0x92767285976297a175a192a182a1))).map Grid.toRows)
private def box17503_12_gram188_run24 : Option (Grid 11) := box17503_12_gram188_run24Rows.map Grid.ofRows
private theorem box17503_12_gram188_run24_eq : (box17503_12_gram188_run16.bind (run row17503Orientation.signs 7 0x92767285976297a175a192a182a1)) = box17503_12_gram188_run24 := by decide +kernel

private theorem box17503_12_gram188_run : box17503_12_gram186_right.bind (run row17503Orientation.signs 31 0x92767285976297a175a192a182a172a1a281a980218082a5a28591849084a05282a14081a2519041873184a0215051a850a8718350a287a184a140a1a081) = box17503_12_gram188_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x92767285976297a175a192a182a172a1a281a980218082a5a28591849084a05282a14081a2519041873184a0215051a850a8718350a287a184a140a1a081 box17503_12_gram188_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x92767285976297a175a192a182a172a1a281a980218082a5a28591849084a05282a14081a2519041873184a02150 box17503_12_gram188_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x92767285976297a175a192a182a172a1a281a980218082a5a28591849084 box17503_12_gram188_run16_eq (box17503_12_gram188_run24_eq)))

def box17503_12_gram188 : Tree 11 := .close 31 0x92767285976297a175a192a182a172a1a281a980218082a5a28591849084a05282a14081a2519041873184a0215051a850a8718350a287a184a140a1a081
private theorem box17503_12_gram188_checked : box17503_12_gram188.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram186_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram188_run (by decide +kernel)

def box17503_12_gram186 : Tree 11 := .split 0 0x0 8 10 (-162524551325044) box17503_12_gram187 box17503_12_gram188
private theorem box17503_12_gram186_checked : box17503_12_gram186.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram184_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram186_run box17503_12_gram186_left_eq box17503_12_gram186_right_eq box17503_12_gram187_checked box17503_12_gram188_checked

def box17503_12_gram184 : Tree 11 := .split 7 0xa04175a851a85183408187318031 1 10 (63107408756382) box17503_12_gram185 box17503_12_gram186
private theorem box17503_12_gram184_checked : box17503_12_gram184.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram183_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram184_run box17503_12_gram184_left_eq box17503_12_gram184_right_eq box17503_12_gram185_checked box17503_12_gram186_checked

private def box17503_12_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram183_right.bind (run row17503Orientation.signs 4 0x4031438184a18031))).map Grid.toRows)
private def box17503_12_gram189_run0 : Option (Grid 11) := box17503_12_gram189_run0Rows.map Grid.ofRows
private theorem box17503_12_gram189_run0_eq : (box17503_12_gram183_right.bind (run row17503Orientation.signs 4 0x4031438184a18031)) = box17503_12_gram189_run0 := by decide +kernel

private theorem box17503_12_gram189_run : box17503_12_gram183_right.bind (run row17503Orientation.signs 4 0x4031438184a18031) = box17503_12_gram189_run0 :=
  box17503_12_gram189_run0_eq

private def box17503_12_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram189_run0 0 0 1 10 (63107408756382) false).map Grid.toRows)
private def box17503_12_gram189_left : Option (Grid 11) := box17503_12_gram189_leftRows.map Grid.ofRows
private theorem box17503_12_gram189_left_eq : splitChild? row17503Orientation.signs box17503_12_gram189_run0 0 0 1 10 (63107408756382) false = box17503_12_gram189_left := by decide +kernel

private def box17503_12_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram189_run0 0 0 1 10 (63107408756382) true).map Grid.toRows)
private def box17503_12_gram189_right : Option (Grid 11) := box17503_12_gram189_rightRows.map Grid.ofRows
private theorem box17503_12_gram189_right_eq : splitChild? row17503Orientation.signs box17503_12_gram189_run0 0 0 1 10 (63107408756382) true = box17503_12_gram189_right := by decide +kernel

private def box17503_12_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram189_left.bind (run row17503Orientation.signs 6 0x51839083938153a8a341a041))).map Grid.toRows)
private def box17503_12_gram190_run0 : Option (Grid 11) := box17503_12_gram190_run0Rows.map Grid.ofRows
private theorem box17503_12_gram190_run0_eq : (box17503_12_gram189_left.bind (run row17503Orientation.signs 6 0x51839083938153a8a341a041)) = box17503_12_gram190_run0 := by decide +kernel

private theorem box17503_12_gram190_run : box17503_12_gram189_left.bind (run row17503Orientation.signs 6 0x51839083938153a8a341a041) = box17503_12_gram190_run0 :=
  box17503_12_gram190_run0_eq

private def box17503_12_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram190_run0 0 0 8 10 (-162524551325044) false).map Grid.toRows)
private def box17503_12_gram190_left : Option (Grid 11) := box17503_12_gram190_leftRows.map Grid.ofRows
private theorem box17503_12_gram190_left_eq : splitChild? row17503Orientation.signs box17503_12_gram190_run0 0 0 8 10 (-162524551325044) false = box17503_12_gram190_left := by decide +kernel

private def box17503_12_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram190_run0 0 0 8 10 (-162524551325044) true).map Grid.toRows)
private def box17503_12_gram190_right : Option (Grid 11) := box17503_12_gram190_rightRows.map Grid.ofRows
private theorem box17503_12_gram190_right_eq : splitChild? row17503Orientation.signs box17503_12_gram190_run0 0 0 8 10 (-162524551325044) true = box17503_12_gram190_right := by decide +kernel

private def box17503_12_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram190_left.bind (run row17503Orientation.signs 8 0x218021308210321021a9927697a1a251725121a0a98075a190a1a251a98051a8512050a8918484a1a081))).map Grid.toRows)
private def box17503_12_gram191_run0 : Option (Grid 11) := box17503_12_gram191_run0Rows.map Grid.ofRows
private theorem box17503_12_gram191_run0_eq : (box17503_12_gram190_left.bind (run row17503Orientation.signs 8 0x218021308210321021a9927697a1a251725121a0a98075a190a1a251a98051a8512050a8918484a1a081)) = box17503_12_gram191_run0 := by decide +kernel

private def box17503_12_gram191_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram191_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a9927697a1a251725121a0a98075a190a1))).map Grid.toRows)
private def box17503_12_gram191_run8 : Option (Grid 11) := box17503_12_gram191_run8Rows.map Grid.ofRows
private theorem box17503_12_gram191_run8_eq : (box17503_12_gram191_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a9927697a1a251725121a0a98075a190a1)) = box17503_12_gram191_run8 := by decide +kernel

private def box17503_12_gram191_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram191_run8.bind (run row17503Orientation.signs 5 0x218021308210321021a9))).map Grid.toRows)
private def box17503_12_gram191_run16 : Option (Grid 11) := box17503_12_gram191_run16Rows.map Grid.ofRows
private theorem box17503_12_gram191_run16_eq : (box17503_12_gram191_run8.bind (run row17503Orientation.signs 5 0x218021308210321021a9)) = box17503_12_gram191_run16 := by decide +kernel

private theorem box17503_12_gram191_run : box17503_12_gram190_left.bind (run row17503Orientation.signs 21 0x218021308210321021a9927697a1a251725121a0a98075a190a1a251a98051a8512050a8918484a1a081) = box17503_12_gram191_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x218021308210321021a9927697a1a251725121a0a98075a190a1a251a98051a8512050a8918484a1a081 box17503_12_gram191_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x218021308210321021a9927697a1a251725121a0a98075a190a1 box17503_12_gram191_run8_eq (box17503_12_gram191_run16_eq))

def box17503_12_gram191 : Tree 11 := .close 21 0x218021308210321021a9927697a1a251725121a0a98075a190a1a251a98051a8512050a8918484a1a081
private theorem box17503_12_gram191_checked : box17503_12_gram191.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram190_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram191_run (by decide +kernel)

private def box17503_12_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram190_right.bind (run row17503Orientation.signs 8 0x312021a932a8927682a572a5a28597a182a0a980904375a1a25151a8a381a081))).map Grid.toRows)
private def box17503_12_gram192_run0 : Option (Grid 11) := box17503_12_gram192_run0Rows.map Grid.ofRows
private theorem box17503_12_gram192_run0_eq : (box17503_12_gram190_right.bind (run row17503Orientation.signs 8 0x312021a932a8927682a572a5a28597a182a0a980904375a1a25151a8a381a081)) = box17503_12_gram192_run0 := by decide +kernel

private def box17503_12_gram192_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram192_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927682a572a5a28597a1))).map Grid.toRows)
private def box17503_12_gram192_run8 : Option (Grid 11) := box17503_12_gram192_run8Rows.map Grid.ofRows
private theorem box17503_12_gram192_run8_eq : (box17503_12_gram192_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927682a572a5a28597a1)) = box17503_12_gram192_run8 := by decide +kernel

private theorem box17503_12_gram192_run : box17503_12_gram190_right.bind (run row17503Orientation.signs 16 0x312021a932a8927682a572a5a28597a182a0a980904375a1a25151a8a381a081) = box17503_12_gram192_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x312021a932a8927682a572a5a28597a182a0a980904375a1a25151a8a381a081 box17503_12_gram192_run0_eq (box17503_12_gram192_run8_eq)

def box17503_12_gram192 : Tree 11 := .close 16 0x312021a932a8927682a572a5a28597a182a0a980904375a1a25151a8a381a081
private theorem box17503_12_gram192_checked : box17503_12_gram192.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram190_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram192_run (by decide +kernel)

def box17503_12_gram190 : Tree 11 := .split 6 0x51839083938153a8a341a041 8 10 (-162524551325044) box17503_12_gram191 box17503_12_gram192
private theorem box17503_12_gram190_checked : box17503_12_gram190.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram189_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram190_run box17503_12_gram190_left_eq box17503_12_gram190_right_eq box17503_12_gram191_checked box17503_12_gram192_checked

private def box17503_12_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram189_right.bind (run row17503Orientation.signs 3 0xa04190839381))).map Grid.toRows)
private def box17503_12_gram193_run0 : Option (Grid 11) := box17503_12_gram193_run0Rows.map Grid.ofRows
private theorem box17503_12_gram193_run0_eq : (box17503_12_gram189_right.bind (run row17503Orientation.signs 3 0xa04190839381)) = box17503_12_gram193_run0 := by decide +kernel

private theorem box17503_12_gram193_run : box17503_12_gram189_right.bind (run row17503Orientation.signs 3 0xa04190839381) = box17503_12_gram193_run0 :=
  box17503_12_gram193_run0_eq

private def box17503_12_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram193_run0 0 0 8 10 (-162524551325044) false).map Grid.toRows)
private def box17503_12_gram193_left : Option (Grid 11) := box17503_12_gram193_leftRows.map Grid.ofRows
private theorem box17503_12_gram193_left_eq : splitChild? row17503Orientation.signs box17503_12_gram193_run0 0 0 8 10 (-162524551325044) false = box17503_12_gram193_left := by decide +kernel

private def box17503_12_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram193_run0 0 0 8 10 (-162524551325044) true).map Grid.toRows)
private def box17503_12_gram193_right : Option (Grid 11) := box17503_12_gram193_rightRows.map Grid.ofRows
private theorem box17503_12_gram193_right_eq : splitChild? row17503Orientation.signs box17503_12_gram193_run0 0 0 8 10 (-162524551325044) true = box17503_12_gram193_right := by decide +kernel

private def box17503_12_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram193_left.bind (run row17503Orientation.signs 8 0x518353a890a1a381a3414381918484a1a981a081))).map Grid.toRows)
private def box17503_12_gram194_run0 : Option (Grid 11) := box17503_12_gram194_run0Rows.map Grid.ofRows
private theorem box17503_12_gram194_run0_eq : (box17503_12_gram193_left.bind (run row17503Orientation.signs 8 0x518353a890a1a381a3414381918484a1a981a081)) = box17503_12_gram194_run0 := by decide +kernel

private def box17503_12_gram194_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram194_run0.bind (run row17503Orientation.signs 2 0x518353a8))).map Grid.toRows)
private def box17503_12_gram194_run8 : Option (Grid 11) := box17503_12_gram194_run8Rows.map Grid.ofRows
private theorem box17503_12_gram194_run8_eq : (box17503_12_gram194_run0.bind (run row17503Orientation.signs 2 0x518353a8)) = box17503_12_gram194_run8 := by decide +kernel

private theorem box17503_12_gram194_run : box17503_12_gram193_left.bind (run row17503Orientation.signs 10 0x518353a890a1a381a3414381918484a1a981a081) = box17503_12_gram194_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x518353a890a1a381a3414381918484a1a981a081 box17503_12_gram194_run0_eq (box17503_12_gram194_run8_eq)

private def box17503_12_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram194_run8 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram194_left : Option (Grid 11) := box17503_12_gram194_leftRows.map Grid.ofRows
private theorem box17503_12_gram194_left_eq : splitChild? row17503Orientation.signs box17503_12_gram194_run8 0 0 1 8 (139477666303064) false = box17503_12_gram194_left := by decide +kernel

private def box17503_12_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram194_run8 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram194_right : Option (Grid 11) := box17503_12_gram194_rightRows.map Grid.ofRows
private theorem box17503_12_gram194_right_eq : splitChild? row17503Orientation.signs box17503_12_gram194_run8 0 0 1 8 (139477666303064) true = box17503_12_gram194_right := by decide +kernel

private def box17503_12_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram194_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a8a0818031))).map Grid.toRows)
private def box17503_12_gram195_run0 : Option (Grid 11) := box17503_12_gram195_run0Rows.map Grid.ofRows
private theorem box17503_12_gram195_run0_eq : (box17503_12_gram194_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a8a0818031)) = box17503_12_gram195_run0 := by decide +kernel

private def box17503_12_gram195_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram195_run0.bind (run row17503Orientation.signs 3 0xa21021a99276))).map Grid.toRows)
private def box17503_12_gram195_run8 : Option (Grid 11) := box17503_12_gram195_run8Rows.map Grid.ofRows
private theorem box17503_12_gram195_run8_eq : (box17503_12_gram195_run0.bind (run row17503Orientation.signs 3 0xa21021a99276)) = box17503_12_gram195_run8 := by decide +kernel

private theorem box17503_12_gram195_run : box17503_12_gram194_left.bind (run row17503Orientation.signs 11 0xa21021a9927697a172a1a25121a0a98051a8a0818031) = box17503_12_gram195_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa21021a9927697a172a1a25121a0a98051a8a0818031 box17503_12_gram195_run0_eq (box17503_12_gram195_run8_eq)

def box17503_12_gram195 : Tree 11 := .close 11 0xa21021a9927697a172a1a25121a0a98051a8a0818031
private theorem box17503_12_gram195_checked : box17503_12_gram195.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram194_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram195_run (by decide +kernel)

private def box17503_12_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram194_right.bind (run row17503Orientation.signs 8 0x21a772967183875397a175a192a1a25121a0a98053a851a89184718387a184a1a381a08190818031))).map Grid.toRows)
private def box17503_12_gram196_run0 : Option (Grid 11) := box17503_12_gram196_run0Rows.map Grid.ofRows
private theorem box17503_12_gram196_run0_eq : (box17503_12_gram194_right.bind (run row17503Orientation.signs 8 0x21a772967183875397a175a192a1a25121a0a98053a851a89184718387a184a1a381a08190818031)) = box17503_12_gram196_run0 := by decide +kernel

private def box17503_12_gram196_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram196_run0.bind (run row17503Orientation.signs 8 0x21a772967183875397a175a192a1a25121a0a98053a851a8))).map Grid.toRows)
private def box17503_12_gram196_run8 : Option (Grid 11) := box17503_12_gram196_run8Rows.map Grid.ofRows
private theorem box17503_12_gram196_run8_eq : (box17503_12_gram196_run0.bind (run row17503Orientation.signs 8 0x21a772967183875397a175a192a1a25121a0a98053a851a8)) = box17503_12_gram196_run8 := by decide +kernel

private def box17503_12_gram196_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram196_run8.bind (run row17503Orientation.signs 4 0x21a7729671838753))).map Grid.toRows)
private def box17503_12_gram196_run16 : Option (Grid 11) := box17503_12_gram196_run16Rows.map Grid.ofRows
private theorem box17503_12_gram196_run16_eq : (box17503_12_gram196_run8.bind (run row17503Orientation.signs 4 0x21a7729671838753)) = box17503_12_gram196_run16 := by decide +kernel

private theorem box17503_12_gram196_run : box17503_12_gram194_right.bind (run row17503Orientation.signs 20 0x21a772967183875397a175a192a1a25121a0a98053a851a89184718387a184a1a381a08190818031) = box17503_12_gram196_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x21a772967183875397a175a192a1a25121a0a98053a851a89184718387a184a1a381a08190818031 box17503_12_gram196_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x21a772967183875397a175a192a1a25121a0a98053a851a8 box17503_12_gram196_run8_eq (box17503_12_gram196_run16_eq))

def box17503_12_gram196 : Tree 11 := .close 20 0x21a772967183875397a175a192a1a25121a0a98053a851a89184718387a184a1a381a08190818031
private theorem box17503_12_gram196_checked : box17503_12_gram196.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram194_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram196_run (by decide +kernel)

def box17503_12_gram194 : Tree 11 := .split 10 0x518353a890a1a381a3414381918484a1a981a081 1 8 (139477666303064) box17503_12_gram195 box17503_12_gram196
private theorem box17503_12_gram194_checked : box17503_12_gram194.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram193_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram194_run box17503_12_gram194_left_eq box17503_12_gram194_right_eq box17503_12_gram195_checked box17503_12_gram196_checked

private def box17503_12_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram193_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a02180213032a882a5a28582a0a25121a097a1a251a98051a890839381512050a89184a381a081))).map Grid.toRows)
private def box17503_12_gram197_run0 : Option (Grid 11) := box17503_12_gram197_run0Rows.map Grid.ofRows
private theorem box17503_12_gram197_run0_eq : (box17503_12_gram193_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a02180213032a882a5a28582a0a25121a097a1a251a98051a890839381512050a89184a381a081)) = box17503_12_gram197_run0 := by decide +kernel

private def box17503_12_gram197_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram197_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a02180213032a882a5a28582a0a25121a097a1a251a980))).map Grid.toRows)
private def box17503_12_gram197_run8 : Option (Grid 11) := box17503_12_gram197_run8Rows.map Grid.ofRows
private theorem box17503_12_gram197_run8_eq : (box17503_12_gram197_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a02180213032a882a5a28582a0a25121a097a1a251a980)) = box17503_12_gram197_run8 := by decide +kernel

private def box17503_12_gram197_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram197_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a02180213032a8))).map Grid.toRows)
private def box17503_12_gram197_run16 : Option (Grid 11) := box17503_12_gram197_run16Rows.map Grid.ofRows
private theorem box17503_12_gram197_run16_eq : (box17503_12_gram197_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a02180213032a8)) = box17503_12_gram197_run16 := by decide +kernel

private theorem box17503_12_gram197_run : box17503_12_gram193_right.bind (run row17503Orientation.signs 24 0x21a77296a28592a182a02180213032a882a5a28582a0a25121a097a1a251a98051a890839381512050a89184a381a081) = box17503_12_gram197_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x21a77296a28592a182a02180213032a882a5a28582a0a25121a097a1a251a98051a890839381512050a89184a381a081 box17503_12_gram197_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x21a77296a28592a182a02180213032a882a5a28582a0a25121a097a1a251a980 box17503_12_gram197_run8_eq (box17503_12_gram197_run16_eq))

def box17503_12_gram197 : Tree 11 := .close 24 0x21a77296a28592a182a02180213032a882a5a28582a0a25121a097a1a251a98051a890839381512050a89184a381a081
private theorem box17503_12_gram197_checked : box17503_12_gram197.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram193_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram197_run (by decide +kernel)

def box17503_12_gram193 : Tree 11 := .split 3 0xa04190839381 8 10 (-162524551325044) box17503_12_gram194 box17503_12_gram197
private theorem box17503_12_gram193_checked : box17503_12_gram193.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram189_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram193_run box17503_12_gram193_left_eq box17503_12_gram193_right_eq box17503_12_gram194_checked box17503_12_gram197_checked

def box17503_12_gram189 : Tree 11 := .split 4 0x4031438184a18031 1 10 (63107408756382) box17503_12_gram190 box17503_12_gram193
private theorem box17503_12_gram189_checked : box17503_12_gram189.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram183_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram189_run box17503_12_gram189_left_eq box17503_12_gram189_right_eq box17503_12_gram190_checked box17503_12_gram193_checked

def box17503_12_gram183 : Tree 11 := .split 6 0x53a8a385a28553a882a5a285 1 8 (127412003606019) box17503_12_gram184 box17503_12_gram189
private theorem box17503_12_gram183_checked : box17503_12_gram183.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram163_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram183_run box17503_12_gram183_left_eq box17503_12_gram183_right_eq box17503_12_gram184_checked box17503_12_gram189_checked

def box17503_12_gram163 : Tree 11 := .split 0 0x0 8 10 (-174951694146126) box17503_12_gram164 box17503_12_gram183
theorem box17503_12_gram163_checked : box17503_12_gram163.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram162_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram163_run box17503_12_gram163_left_eq box17503_12_gram163_right_eq box17503_12_gram164_checked box17503_12_gram183_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
