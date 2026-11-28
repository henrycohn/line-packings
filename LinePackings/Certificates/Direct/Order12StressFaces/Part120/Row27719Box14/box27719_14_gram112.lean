module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box14.Bounds

/-! # Gram checks for row 27719 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27719_14_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram88_right.bind (run row27719Orientation.signs 3 0xba81b041b165))).map Grid.toRows)
private def box27719_14_gram112_run0 : Option (Grid 12) := box27719_14_gram112_run0Rows.map Grid.ofRows
private theorem box27719_14_gram112_run0_eq : (box27719_14_gram88_right.bind (run row27719Orientation.signs 3 0xba81b041b165)) = box27719_14_gram112_run0 := by decide +kernel

private theorem box27719_14_gram112_run : box27719_14_gram88_right.bind (run row27719Orientation.signs 3 0xba81b041b165) = box27719_14_gram112_run0 :=
  box27719_14_gram112_run0_eq

private def box27719_14_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram112_run0 0 0 0 6 (186760539307031) false).map Grid.toRows)
private def box27719_14_gram112_left : Option (Grid 12) := box27719_14_gram112_leftRows.map Grid.ofRows
private theorem box27719_14_gram112_left_eq : splitChild? row27719Orientation.signs box27719_14_gram112_run0 0 0 0 6 (186760539307031) false = box27719_14_gram112_left := by decide +kernel

private def box27719_14_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram112_run0 0 0 0 6 (186760539307031) true).map Grid.toRows)
private def box27719_14_gram112_right : Option (Grid 12) := box27719_14_gram112_rightRows.map Grid.ofRows
private theorem box27719_14_gram112_right_eq : splitChild? row27719Orientation.signs box27719_14_gram112_run0 0 0 0 6 (186760539307031) true = box27719_14_gram112_right := by decide +kernel

private def box27719_14_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram112_left.bind (run row27719Orientation.signs 4 0x3210b06550612160))).map Grid.toRows)
private def box27719_14_gram113_run0 : Option (Grid 12) := box27719_14_gram113_run0Rows.map Grid.ofRows
private theorem box27719_14_gram113_run0_eq : (box27719_14_gram112_left.bind (run row27719Orientation.signs 4 0x3210b06550612160)) = box27719_14_gram113_run0 := by decide +kernel

private theorem box27719_14_gram113_run : box27719_14_gram112_left.bind (run row27719Orientation.signs 4 0x3210b06550612160) = box27719_14_gram113_run0 :=
  box27719_14_gram113_run0_eq

private def box27719_14_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram113_run0 0 0 1 6 (187252933878527) false).map Grid.toRows)
private def box27719_14_gram113_left : Option (Grid 12) := box27719_14_gram113_leftRows.map Grid.ofRows
private theorem box27719_14_gram113_left_eq : splitChild? row27719Orientation.signs box27719_14_gram113_run0 0 0 1 6 (187252933878527) false = box27719_14_gram113_left := by decide +kernel

private def box27719_14_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram113_run0 0 0 1 6 (187252933878527) true).map Grid.toRows)
private def box27719_14_gram113_right : Option (Grid 12) := box27719_14_gram113_rightRows.map Grid.ofRows
private theorem box27719_14_gram113_right_eq : splitChild? row27719Orientation.signs box27719_14_gram113_run0 0 0 1 6 (187252933878527) true = box27719_14_gram113_right := by decide +kernel

private def box27719_14_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram113_left.bind (run row27719Orientation.signs 20 0x4350526340b164515321b4905490325084b9526354b1b0613250b410b1655263b061506121606310))).map Grid.toRows)
private def box27719_14_gram114_run0 : Option (Grid 12) := box27719_14_gram114_run0Rows.map Grid.ofRows
private theorem box27719_14_gram114_run0_eq : (box27719_14_gram113_left.bind (run row27719Orientation.signs 20 0x4350526340b164515321b4905490325084b9526354b1b0613250b410b1655263b061506121606310)) = box27719_14_gram114_run0 := by decide +kernel

private theorem box27719_14_gram114_run : box27719_14_gram113_left.bind (run row27719Orientation.signs 20 0x4350526340b164515321b4905490325084b9526354b1b0613250b410b1655263b061506121606310) = box27719_14_gram114_run0 :=
  box27719_14_gram114_run0_eq

private def box27719_14_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram114_run0 0 0 0 6 (175476098089294) false).map Grid.toRows)
private def box27719_14_gram114_left : Option (Grid 12) := box27719_14_gram114_leftRows.map Grid.ofRows
private theorem box27719_14_gram114_left_eq : splitChild? row27719Orientation.signs box27719_14_gram114_run0 0 0 0 6 (175476098089294) false = box27719_14_gram114_left := by decide +kernel

private def box27719_14_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram114_run0 0 0 0 6 (175476098089294) true).map Grid.toRows)
private def box27719_14_gram114_right : Option (Grid 12) := box27719_14_gram114_rightRows.map Grid.ofRows
private theorem box27719_14_gram114_right_eq : splitChild? row27719Orientation.signs box27719_14_gram114_run0 0 0 0 6 (175476098089294) true = box27719_14_gram114_right := by decide +kernel

private def box27719_14_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram114_left.bind (run row27719Orientation.signs 27 0x42a7a4868463a47284b16451423154606420431042a7a463a2635041403132506410431043b9a386b36540b1b0615061532121606310))).map Grid.toRows)
private def box27719_14_gram115_run0 : Option (Grid 12) := box27719_14_gram115_run0Rows.map Grid.ofRows
private theorem box27719_14_gram115_run0_eq : (box27719_14_gram114_left.bind (run row27719Orientation.signs 27 0x42a7a4868463a47284b16451423154606420431042a7a463a2635041403132506410431043b9a386b36540b1b0615061532121606310)) = box27719_14_gram115_run0 := by decide +kernel

private theorem box27719_14_gram115_run : box27719_14_gram114_left.bind (run row27719Orientation.signs 27 0x42a7a4868463a47284b16451423154606420431042a7a463a2635041403132506410431043b9a386b36540b1b0615061532121606310) = box27719_14_gram115_run0 :=
  box27719_14_gram115_run0_eq

def box27719_14_gram115 : Tree 12 := .close 27 0x42a7a4868463a47284b16451423154606420431042a7a463a2635041403132506410431043b9a386b36540b1b0615061532121606310
private theorem box27719_14_gram115_checked : box27719_14_gram115.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram114_left = true :=
  Tree.checkToFrom_close_eq box27719_14_gram115_run (by decide +kernel)

private def box27719_14_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram114_right.bind (run row27719Orientation.signs 32 0x42a7a463a263a653a4724352543264b14231b49032506420a3b842a7a463a2635263ba53a6539053506243b140b1b04164314031b4904350325043b9a386b365526390535062b061532121606310))).map Grid.toRows)
private def box27719_14_gram116_run0 : Option (Grid 12) := box27719_14_gram116_run0Rows.map Grid.ofRows
private theorem box27719_14_gram116_run0_eq : (box27719_14_gram114_right.bind (run row27719Orientation.signs 32 0x42a7a463a263a653a4724352543264b14231b49032506420a3b842a7a463a2635263ba53a6539053506243b140b1b04164314031b4904350325043b9a386b365526390535062b061532121606310)) = box27719_14_gram116_run0 := by decide +kernel

private def box27719_14_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram116_run0.bind (run row27719Orientation.signs 7 0x42a7a463a263a653a47243525432))).map Grid.toRows)
private def box27719_14_gram116_run32 : Option (Grid 12) := box27719_14_gram116_run32Rows.map Grid.ofRows
private theorem box27719_14_gram116_run32_eq : (box27719_14_gram116_run0.bind (run row27719Orientation.signs 7 0x42a7a463a263a653a47243525432)) = box27719_14_gram116_run32 := by decide +kernel

private theorem box27719_14_gram116_run : box27719_14_gram114_right.bind (run row27719Orientation.signs 39 0x42a7a463a263a653a4724352543264b14231b49032506420a3b842a7a463a2635263ba53a6539053506243b140b1b04164314031b4904350325043b9a386b365526390535062b061532121606310) = box27719_14_gram116_run32 :=
  run_from_eq row27719Orientation.signs 32 7 0x42a7a463a263a653a4724352543264b14231b49032506420a3b842a7a463a2635263ba53a6539053506243b140b1b04164314031b4904350325043b9a386b365526390535062b061532121606310 box27719_14_gram116_run0_eq (box27719_14_gram116_run32_eq)

def box27719_14_gram116 : Tree 12 := .close 39 0x42a7a463a263a653a4724352543264b14231b49032506420a3b842a7a463a2635263ba53a6539053506243b140b1b04164314031b4904350325043b9a386b365526390535062b061532121606310
private theorem box27719_14_gram116_checked : box27719_14_gram116.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram114_right = true :=
  Tree.checkToFrom_close_eq box27719_14_gram116_run (by decide +kernel)

def box27719_14_gram114 : Tree 12 := .split 20 0x4350526340b164515321b4905490325084b9526354b1b0613250b410b1655263b061506121606310 0 6 (175476098089294) box27719_14_gram115 box27719_14_gram116
private theorem box27719_14_gram114_checked : box27719_14_gram114.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram113_left = true :=
  Tree.checkToFrom_split_eq box27719_14_gram114_run box27719_14_gram114_left_eq box27719_14_gram114_right_eq box27719_14_gram115_checked box27719_14_gram116_checked

private def box27719_14_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram113_right.bind (run row27719Orientation.signs 3 0xb041b1655061))).map Grid.toRows)
private def box27719_14_gram117_run0 : Option (Grid 12) := box27719_14_gram117_run0Rows.map Grid.ofRows
private theorem box27719_14_gram117_run0_eq : (box27719_14_gram113_right.bind (run row27719Orientation.signs 3 0xb041b1655061)) = box27719_14_gram117_run0 := by decide +kernel

private theorem box27719_14_gram117_run : box27719_14_gram113_right.bind (run row27719Orientation.signs 3 0xb041b1655061) = box27719_14_gram117_run0 :=
  box27719_14_gram117_run0_eq

private def box27719_14_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram117_run0 0 0 0 6 (175476098089294) false).map Grid.toRows)
private def box27719_14_gram117_left : Option (Grid 12) := box27719_14_gram117_leftRows.map Grid.ofRows
private theorem box27719_14_gram117_left_eq : splitChild? row27719Orientation.signs box27719_14_gram117_run0 0 0 0 6 (175476098089294) false = box27719_14_gram117_left := by decide +kernel

private def box27719_14_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram117_run0 0 0 0 6 (175476098089294) true).map Grid.toRows)
private def box27719_14_gram117_right : Option (Grid 12) := box27719_14_gram117_rightRows.map Grid.ofRows
private theorem box27719_14_gram117_right_eq : splitChild? row27719Orientation.signs box27719_14_gram117_run0 0 0 0 6 (175476098089294) true = box27719_14_gram117_right := by decide +kernel

private def box27719_14_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram117_left.bind (run row27719Orientation.signs 16 0x21303210526354b1b49021303210213054103210a386b0655061216043506310))).map Grid.toRows)
private def box27719_14_gram118_run0 : Option (Grid 12) := box27719_14_gram118_run0Rows.map Grid.ofRows
private theorem box27719_14_gram118_run0_eq : (box27719_14_gram117_left.bind (run row27719Orientation.signs 16 0x21303210526354b1b49021303210213054103210a386b0655061216043506310)) = box27719_14_gram118_run0 := by decide +kernel

private theorem box27719_14_gram118_run : box27719_14_gram117_left.bind (run row27719Orientation.signs 16 0x21303210526354b1b49021303210213054103210a386b0655061216043506310) = box27719_14_gram118_run0 :=
  box27719_14_gram118_run0_eq

private def box27719_14_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram118_run0 0 0 1 6 (198291177810516) false).map Grid.toRows)
private def box27719_14_gram118_left : Option (Grid 12) := box27719_14_gram118_leftRows.map Grid.ofRows
private theorem box27719_14_gram118_left_eq : splitChild? row27719Orientation.signs box27719_14_gram118_run0 0 0 1 6 (198291177810516) false = box27719_14_gram118_left := by decide +kernel

private def box27719_14_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram118_run0 0 0 1 6 (198291177810516) true).map Grid.toRows)
private def box27719_14_gram118_right : Option (Grid 12) := box27719_14_gram118_rightRows.map Grid.ofRows
private theorem box27719_14_gram118_right_eq : splitChild? row27719Orientation.signs box27719_14_gram118_run0 0 0 1 6 (198291177810516) true = box27719_14_gram118_right := by decide +kernel

private def box27719_14_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram118_left.bind (run row27719Orientation.signs 29 0x542152402130542042a7a463a2635263435254b1645132506420541043b942a7a386b365b165a463a263526340b1b06150616451532121606310))).map Grid.toRows)
private def box27719_14_gram119_run0 : Option (Grid 12) := box27719_14_gram119_run0Rows.map Grid.ofRows
private theorem box27719_14_gram119_run0_eq : (box27719_14_gram118_left.bind (run row27719Orientation.signs 29 0x542152402130542042a7a463a2635263435254b1645132506420541043b942a7a386b365b165a463a263526340b1b06150616451532121606310)) = box27719_14_gram119_run0 := by decide +kernel

private theorem box27719_14_gram119_run : box27719_14_gram118_left.bind (run row27719Orientation.signs 29 0x542152402130542042a7a463a2635263435254b1645132506420541043b942a7a386b365b165a463a263526340b1b06150616451532121606310) = box27719_14_gram119_run0 :=
  box27719_14_gram119_run0_eq

def box27719_14_gram119 : Tree 12 := .close 29 0x542152402130542042a7a463a2635263435254b1645132506420541043b942a7a386b365b165a463a263526340b1b06150616451532121606310
private theorem box27719_14_gram119_checked : box27719_14_gram119.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram118_left = true :=
  Tree.checkToFrom_close_eq box27719_14_gram119_run (by decide +kernel)

private def box27719_14_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram118_right.bind (run row27719Orientation.signs 32 0x1032324132502140213043b942a7b365a463a25340624352543264515341504142313250213064205420431042a7a463a26352635062435254b140b1b06164515321325021305410321042a7a386b165a463a263526340b1b06150616451532121606310))).map Grid.toRows)
private def box27719_14_gram120_run0 : Option (Grid 12) := box27719_14_gram120_run0Rows.map Grid.ofRows
private theorem box27719_14_gram120_run0_eq : (box27719_14_gram118_right.bind (run row27719Orientation.signs 32 0x1032324132502140213043b942a7b365a463a25340624352543264515341504142313250213064205420431042a7a463a26352635062435254b140b1b06164515321325021305410321042a7a386b165a463a263526340b1b06150616451532121606310)) = box27719_14_gram120_run0 := by decide +kernel

private def box27719_14_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram120_run0.bind (run row27719Orientation.signs 18 0x1032324132502140213043b942a7b365a463a25340624352543264515341504142313250))).map Grid.toRows)
private def box27719_14_gram120_run32 : Option (Grid 12) := box27719_14_gram120_run32Rows.map Grid.ofRows
private theorem box27719_14_gram120_run32_eq : (box27719_14_gram120_run0.bind (run row27719Orientation.signs 18 0x1032324132502140213043b942a7b365a463a25340624352543264515341504142313250)) = box27719_14_gram120_run32 := by decide +kernel

private theorem box27719_14_gram120_run : box27719_14_gram118_right.bind (run row27719Orientation.signs 50 0x1032324132502140213043b942a7b365a463a25340624352543264515341504142313250213064205420431042a7a463a26352635062435254b140b1b06164515321325021305410321042a7a386b165a463a263526340b1b06150616451532121606310) = box27719_14_gram120_run32 :=
  run_from_eq row27719Orientation.signs 32 18 0x1032324132502140213043b942a7b365a463a25340624352543264515341504142313250213064205420431042a7a463a26352635062435254b140b1b06164515321325021305410321042a7a386b165a463a263526340b1b06150616451532121606310 box27719_14_gram120_run0_eq (box27719_14_gram120_run32_eq)

def box27719_14_gram120 : Tree 12 := .close 50 0x1032324132502140213043b942a7b365a463a25340624352543264515341504142313250213064205420431042a7a463a26352635062435254b140b1b06164515321325021305410321042a7a386b165a463a263526340b1b06150616451532121606310
private theorem box27719_14_gram120_checked : box27719_14_gram120.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram118_right = true :=
  Tree.checkToFrom_close_eq box27719_14_gram120_run (by decide +kernel)

def box27719_14_gram118 : Tree 12 := .split 16 0x21303210526354b1b49021303210213054103210a386b0655061216043506310 1 6 (198291177810516) box27719_14_gram119 box27719_14_gram120
private theorem box27719_14_gram118_checked : box27719_14_gram118.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram117_left = true :=
  Tree.checkToFrom_split_eq box27719_14_gram118_run box27719_14_gram118_left_eq box27719_14_gram118_right_eq box27719_14_gram119_checked box27719_14_gram120_checked

private def box27719_14_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram117_right.bind (run row27719Orientation.signs 6 0x506252633250526343506310))).map Grid.toRows)
private def box27719_14_gram121_run0 : Option (Grid 12) := box27719_14_gram121_run0Rows.map Grid.ofRows
private theorem box27719_14_gram121_run0_eq : (box27719_14_gram117_right.bind (run row27719Orientation.signs 6 0x506252633250526343506310)) = box27719_14_gram121_run0 := by decide +kernel

private theorem box27719_14_gram121_run : box27719_14_gram117_right.bind (run row27719Orientation.signs 6 0x506252633250526343506310) = box27719_14_gram121_run0 :=
  box27719_14_gram121_run0_eq

private def box27719_14_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram121_run0 0 0 1 6 (198291177810516) false).map Grid.toRows)
private def box27719_14_gram121_left : Option (Grid 12) := box27719_14_gram121_leftRows.map Grid.ofRows
private theorem box27719_14_gram121_left_eq : splitChild? row27719Orientation.signs box27719_14_gram121_run0 0 0 1 6 (198291177810516) false = box27719_14_gram121_left := by decide +kernel

private def box27719_14_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram121_run0 0 0 1 6 (198291177810516) true).map Grid.toRows)
private def box27719_14_gram121_right : Option (Grid 12) := box27719_14_gram121_rightRows.map Grid.ofRows
private theorem box27719_14_gram121_right_eq : splitChild? row27719Orientation.signs box27719_14_gram121_run0 0 0 1 6 (198291177810516) true = box27719_14_gram121_right := by decide +kernel

private def box27719_14_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram121_left.bind (run row27719Orientation.signs 32 0x642042a7a463a25340626451534142316420431042a7a463a263526364b154b140b1b0616451b4903250541043b9a386b365b165905340b1b0615061532121606310))).map Grid.toRows)
private def box27719_14_gram122_run0 : Option (Grid 12) := box27719_14_gram122_run0Rows.map Grid.ofRows
private theorem box27719_14_gram122_run0_eq : (box27719_14_gram121_left.bind (run row27719Orientation.signs 32 0x642042a7a463a25340626451534142316420431042a7a463a263526364b154b140b1b0616451b4903250541043b9a386b365b165905340b1b0615061532121606310)) = box27719_14_gram122_run0 := by decide +kernel

private def box27719_14_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram122_run0.bind (run row27719Orientation.signs 1 0x6420))).map Grid.toRows)
private def box27719_14_gram122_run32 : Option (Grid 12) := box27719_14_gram122_run32Rows.map Grid.ofRows
private theorem box27719_14_gram122_run32_eq : (box27719_14_gram122_run0.bind (run row27719Orientation.signs 1 0x6420)) = box27719_14_gram122_run32 := by decide +kernel

private theorem box27719_14_gram122_run : box27719_14_gram121_left.bind (run row27719Orientation.signs 33 0x642042a7a463a25340626451534142316420431042a7a463a263526364b154b140b1b0616451b4903250541043b9a386b365b165905340b1b0615061532121606310) = box27719_14_gram122_run32 :=
  run_from_eq row27719Orientation.signs 32 1 0x642042a7a463a25340626451534142316420431042a7a463a263526364b154b140b1b0616451b4903250541043b9a386b365b165905340b1b0615061532121606310 box27719_14_gram122_run0_eq (box27719_14_gram122_run32_eq)

def box27719_14_gram122 : Tree 12 := .close 33 0x642042a7a463a25340626451534142316420431042a7a463a263526364b154b140b1b0616451b4903250541043b9a386b365b165905340b1b0615061532121606310
private theorem box27719_14_gram122_checked : box27719_14_gram122.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram121_left = true :=
  Tree.checkToFrom_close_eq box27719_14_gram122_run (by decide +kernel)

private def box27719_14_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram121_right.bind (run row27719Orientation.signs 32 0xa386a376a6b5ba6586b4ba647364ba83a67386738463a37276326451b49043b8b38787a684a673a6a476b3657364a25390534352b742b042763254b140b16451b251534195b0b4904250325042a773a6b2652165b7647364a46384635263a253905350624352b052764254b140b16451b251534195b0b49042503250213042a784a6b265b06573949764a46352639653a2539053506254b164515341b490431052639053506254b140b1b061b0415321b4903250213054103210a386b1652165b065526390535061532121606310))).map Grid.toRows)
private def box27719_14_gram123_run0 : Option (Grid 12) := box27719_14_gram123_run0Rows.map Grid.ofRows
private theorem box27719_14_gram123_run0_eq : (box27719_14_gram121_right.bind (run row27719Orientation.signs 32 0xa386a376a6b5ba6586b4ba647364ba83a67386738463a37276326451b49043b8b38787a684a673a6a476b3657364a25390534352b742b042763254b140b16451b251534195b0b4904250325042a773a6b2652165b7647364a46384635263a253905350624352b052764254b140b16451b251534195b0b49042503250213042a784a6b265b06573949764a46352639653a2539053506254b164515341b490431052639053506254b140b1b061b0415321b4903250213054103210a386b1652165b065526390535061532121606310)) = box27719_14_gram123_run0 := by decide +kernel

private def box27719_14_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram123_run0.bind (run row27719Orientation.signs 32 0xa386a376a6b5ba6586b4ba647364ba83a67386738463a37276326451b49043b8b38787a684a673a6a476b3657364a25390534352b742b042763254b140b16451b251534195b0b4904250325042a773a6b2652165b7647364a46384635263a253905350624352b052764254b140b16451b251534195b0b49042503250213042a784a6b265b06573949764a4635263))).map Grid.toRows)
private def box27719_14_gram123_run32 : Option (Grid 12) := box27719_14_gram123_run32Rows.map Grid.ofRows
private theorem box27719_14_gram123_run32_eq : (box27719_14_gram123_run0.bind (run row27719Orientation.signs 32 0xa386a376a6b5ba6586b4ba647364ba83a67386738463a37276326451b49043b8b38787a684a673a6a476b3657364a25390534352b742b042763254b140b16451b251534195b0b4904250325042a773a6b2652165b7647364a46384635263a253905350624352b052764254b140b16451b251534195b0b49042503250213042a784a6b265b06573949764a4635263)) = box27719_14_gram123_run32 := by decide +kernel

private def box27719_14_gram123_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram123_run32.bind (run row27719Orientation.signs 32 0xa386a376a6b5ba6586b4ba647364ba83a67386738463a37276326451b49043b8b38787a684a673a6a476b3657364a25390534352b742b042763254b140b16451b251534195b0b4904250325042a7))).map Grid.toRows)
private def box27719_14_gram123_run64 : Option (Grid 12) := box27719_14_gram123_run64Rows.map Grid.ofRows
private theorem box27719_14_gram123_run64_eq : (box27719_14_gram123_run32.bind (run row27719Orientation.signs 32 0xa386a376a6b5ba6586b4ba647364ba83a67386738463a37276326451b49043b8b38787a684a673a6a476b3657364a25390534352b742b042763254b140b16451b251534195b0b4904250325042a7)) = box27719_14_gram123_run64 := by decide +kernel

private def box27719_14_gram123_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram123_run64.bind (run row27719Orientation.signs 7 0xa386a376a6b5ba6586b4ba647364))).map Grid.toRows)
private def box27719_14_gram123_run96 : Option (Grid 12) := box27719_14_gram123_run96Rows.map Grid.ofRows
private theorem box27719_14_gram123_run96_eq : (box27719_14_gram123_run64.bind (run row27719Orientation.signs 7 0xa386a376a6b5ba6586b4ba647364)) = box27719_14_gram123_run96 := by decide +kernel

private theorem box27719_14_gram123_run : box27719_14_gram121_right.bind (run row27719Orientation.signs 103 0xa386a376a6b5ba6586b4ba647364ba83a67386738463a37276326451b49043b8b38787a684a673a6a476b3657364a25390534352b742b042763254b140b16451b251534195b0b4904250325042a773a6b2652165b7647364a46384635263a253905350624352b052764254b140b16451b251534195b0b49042503250213042a784a6b265b06573949764a46352639653a2539053506254b164515341b490431052639053506254b140b1b061b0415321b4903250213054103210a386b1652165b065526390535061532121606310) = box27719_14_gram123_run96 :=
  run_from_eq row27719Orientation.signs 32 71 0xa386a376a6b5ba6586b4ba647364ba83a67386738463a37276326451b49043b8b38787a684a673a6a476b3657364a25390534352b742b042763254b140b16451b251534195b0b4904250325042a773a6b2652165b7647364a46384635263a253905350624352b052764254b140b16451b251534195b0b49042503250213042a784a6b265b06573949764a46352639653a2539053506254b164515341b490431052639053506254b140b1b061b0415321b4903250213054103210a386b1652165b065526390535061532121606310 box27719_14_gram123_run0_eq (run_from_eq row27719Orientation.signs 32 39 0xa386a376a6b5ba6586b4ba647364ba83a67386738463a37276326451b49043b8b38787a684a673a6a476b3657364a25390534352b742b042763254b140b16451b251534195b0b4904250325042a773a6b2652165b7647364a46384635263a253905350624352b052764254b140b16451b251534195b0b49042503250213042a784a6b265b06573949764a4635263 box27719_14_gram123_run32_eq (run_from_eq row27719Orientation.signs 32 7 0xa386a376a6b5ba6586b4ba647364ba83a67386738463a37276326451b49043b8b38787a684a673a6a476b3657364a25390534352b742b042763254b140b16451b251534195b0b4904250325042a7 box27719_14_gram123_run64_eq (box27719_14_gram123_run96_eq)))

def box27719_14_gram123 : Tree 12 := .close 103 0xa386a376a6b5ba6586b4ba647364ba83a67386738463a37276326451b49043b8b38787a684a673a6a476b3657364a25390534352b742b042763254b140b16451b251534195b0b4904250325042a773a6b2652165b7647364a46384635263a253905350624352b052764254b140b16451b251534195b0b49042503250213042a784a6b265b06573949764a46352639653a2539053506254b164515341b490431052639053506254b140b1b061b0415321b4903250213054103210a386b1652165b065526390535061532121606310
private theorem box27719_14_gram123_checked : box27719_14_gram123.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram121_right = true :=
  Tree.checkToFrom_close_eq box27719_14_gram123_run (by decide +kernel)

def box27719_14_gram121 : Tree 12 := .split 6 0x506252633250526343506310 1 6 (198291177810516) box27719_14_gram122 box27719_14_gram123
private theorem box27719_14_gram121_checked : box27719_14_gram121.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram117_right = true :=
  Tree.checkToFrom_split_eq box27719_14_gram121_run box27719_14_gram121_left_eq box27719_14_gram121_right_eq box27719_14_gram122_checked box27719_14_gram123_checked

def box27719_14_gram117 : Tree 12 := .split 3 0xb041b1655061 0 6 (175476098089294) box27719_14_gram118 box27719_14_gram121
private theorem box27719_14_gram117_checked : box27719_14_gram117.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram113_right = true :=
  Tree.checkToFrom_split_eq box27719_14_gram117_run box27719_14_gram117_left_eq box27719_14_gram117_right_eq box27719_14_gram118_checked box27719_14_gram121_checked

def box27719_14_gram113 : Tree 12 := .split 4 0x3210b06550612160 1 6 (187252933878527) box27719_14_gram114 box27719_14_gram117
private theorem box27719_14_gram113_checked : box27719_14_gram113.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram112_left = true :=
  Tree.checkToFrom_split_eq box27719_14_gram113_run box27719_14_gram113_left_eq box27719_14_gram113_right_eq box27719_14_gram114_checked box27719_14_gram117_checked

private def box27719_14_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram112_right.bind (run row27719Orientation.signs 4 0xa3b8b36521606310))).map Grid.toRows)
private def box27719_14_gram124_run0 : Option (Grid 12) := box27719_14_gram124_run0Rows.map Grid.ofRows
private theorem box27719_14_gram124_run0_eq : (box27719_14_gram112_right.bind (run row27719Orientation.signs 4 0xa3b8b36521606310)) = box27719_14_gram124_run0 := by decide +kernel

private theorem box27719_14_gram124_run : box27719_14_gram112_right.bind (run row27719Orientation.signs 4 0xa3b8b36521606310) = box27719_14_gram124_run0 :=
  box27719_14_gram124_run0_eq

private def box27719_14_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram124_run0 0 0 1 6 (187252933878527) false).map Grid.toRows)
private def box27719_14_gram124_left : Option (Grid 12) := box27719_14_gram124_leftRows.map Grid.ofRows
private theorem box27719_14_gram124_left_eq : splitChild? row27719Orientation.signs box27719_14_gram124_run0 0 0 1 6 (187252933878527) false = box27719_14_gram124_left := by decide +kernel

private def box27719_14_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram124_run0 0 0 1 6 (187252933878527) true).map Grid.toRows)
private def box27719_14_gram124_right : Option (Grid 12) := box27719_14_gram124_rightRows.map Grid.ofRows
private theorem box27719_14_gram124_right_eq : splitChild? row27719Orientation.signs box27719_14_gram124_run0 0 0 1 6 (187252933878527) true = box27719_14_gram124_right := by decide +kernel

private def box27719_14_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram124_left.bind (run row27719Orientation.signs 3 0x54b13210b165))).map Grid.toRows)
private def box27719_14_gram125_run0 : Option (Grid 12) := box27719_14_gram125_run0Rows.map Grid.ofRows
private theorem box27719_14_gram125_run0_eq : (box27719_14_gram124_left.bind (run row27719Orientation.signs 3 0x54b13210b165)) = box27719_14_gram125_run0 := by decide +kernel

private theorem box27719_14_gram125_run : box27719_14_gram124_left.bind (run row27719Orientation.signs 3 0x54b13210b165) = box27719_14_gram125_run0 :=
  box27719_14_gram125_run0_eq

private def box27719_14_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram125_run0 0 0 0 6 (198044980524768) false).map Grid.toRows)
private def box27719_14_gram125_left : Option (Grid 12) := box27719_14_gram125_leftRows.map Grid.ofRows
private theorem box27719_14_gram125_left_eq : splitChild? row27719Orientation.signs box27719_14_gram125_run0 0 0 0 6 (198044980524768) false = box27719_14_gram125_left := by decide +kernel

private def box27719_14_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram125_run0 0 0 0 6 (198044980524768) true).map Grid.toRows)
private def box27719_14_gram125_right : Option (Grid 12) := box27719_14_gram125_rightRows.map Grid.ofRows
private theorem box27719_14_gram125_right_eq : splitChild? row27719Orientation.signs box27719_14_gram125_run0 0 0 0 6 (198044980524768) true = box27719_14_gram125_right := by decide +kernel

private def box27719_14_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram125_left.bind (run row27719Orientation.signs 32 0xa3b8ba5364b14031b490325043b9b365b0659053506243b140315321b365526343b15321325043b9b365526350625321526364515321549032505263506121606310))).map Grid.toRows)
private def box27719_14_gram126_run0 : Option (Grid 12) := box27719_14_gram126_run0Rows.map Grid.ofRows
private theorem box27719_14_gram126_run0_eq : (box27719_14_gram125_left.bind (run row27719Orientation.signs 32 0xa3b8ba5364b14031b490325043b9b365b0659053506243b140315321b365526343b15321325043b9b365526350625321526364515321549032505263506121606310)) = box27719_14_gram126_run0 := by decide +kernel

private def box27719_14_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram126_run0.bind (run row27719Orientation.signs 1 0xa3b8))).map Grid.toRows)
private def box27719_14_gram126_run32 : Option (Grid 12) := box27719_14_gram126_run32Rows.map Grid.ofRows
private theorem box27719_14_gram126_run32_eq : (box27719_14_gram126_run0.bind (run row27719Orientation.signs 1 0xa3b8)) = box27719_14_gram126_run32 := by decide +kernel

private theorem box27719_14_gram126_run : box27719_14_gram125_left.bind (run row27719Orientation.signs 33 0xa3b8ba5364b14031b490325043b9b365b0659053506243b140315321b365526343b15321325043b9b365526350625321526364515321549032505263506121606310) = box27719_14_gram126_run32 :=
  run_from_eq row27719Orientation.signs 32 1 0xa3b8ba5364b14031b490325043b9b365b0659053506243b140315321b365526343b15321325043b9b365526350625321526364515321549032505263506121606310 box27719_14_gram126_run0_eq (box27719_14_gram126_run32_eq)

private def box27719_14_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram126_run32 0 0 1 6 (176214689946537) false).map Grid.toRows)
private def box27719_14_gram126_left : Option (Grid 12) := box27719_14_gram126_leftRows.map Grid.ofRows
private theorem box27719_14_gram126_left_eq : splitChild? row27719Orientation.signs box27719_14_gram126_run32 0 0 1 6 (176214689946537) false = box27719_14_gram126_left := by decide +kernel

private def box27719_14_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram126_run32 0 0 1 6 (176214689946537) true).map Grid.toRows)
private def box27719_14_gram126_right : Option (Grid 12) := box27719_14_gram126_rightRows.map Grid.ofRows
private theorem box27719_14_gram126_right_eq : splitChild? row27719Orientation.signs box27719_14_gram126_run32 0 0 1 6 (176214689946537) true = box27719_14_gram126_right := by decide +kernel

private def box27719_14_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram126_left.bind (run row27719Orientation.signs 12 0x5421542042a7a463a2635263a65350616431532121606310))).map Grid.toRows)
private def box27719_14_gram127_run0 : Option (Grid 12) := box27719_14_gram127_run0Rows.map Grid.ofRows
private theorem box27719_14_gram127_run0_eq : (box27719_14_gram126_left.bind (run row27719Orientation.signs 12 0x5421542042a7a463a2635263a65350616431532121606310)) = box27719_14_gram127_run0 := by decide +kernel

private theorem box27719_14_gram127_run : box27719_14_gram126_left.bind (run row27719Orientation.signs 12 0x5421542042a7a463a2635263a65350616431532121606310) = box27719_14_gram127_run0 :=
  box27719_14_gram127_run0_eq

def box27719_14_gram127 : Tree 12 := .close 12 0x5421542042a7a463a2635263a65350616431532121606310
private theorem box27719_14_gram127_checked : box27719_14_gram127.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram126_left = true :=
  Tree.checkToFrom_close_eq box27719_14_gram127_run (by decide +kernel)

private def box27719_14_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram126_right.bind (run row27719Orientation.signs 16 0x654154216420542042a7a463a2635263a65340b1b06150616431532121606310))).map Grid.toRows)
private def box27719_14_gram128_run0 : Option (Grid 12) := box27719_14_gram128_run0Rows.map Grid.ofRows
private theorem box27719_14_gram128_run0_eq : (box27719_14_gram126_right.bind (run row27719Orientation.signs 16 0x654154216420542042a7a463a2635263a65340b1b06150616431532121606310)) = box27719_14_gram128_run0 := by decide +kernel

private theorem box27719_14_gram128_run : box27719_14_gram126_right.bind (run row27719Orientation.signs 16 0x654154216420542042a7a463a2635263a65340b1b06150616431532121606310) = box27719_14_gram128_run0 :=
  box27719_14_gram128_run0_eq

def box27719_14_gram128 : Tree 12 := .close 16 0x654154216420542042a7a463a2635263a65340b1b06150616431532121606310
private theorem box27719_14_gram128_checked : box27719_14_gram128.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram126_right = true :=
  Tree.checkToFrom_close_eq box27719_14_gram128_run (by decide +kernel)

def box27719_14_gram126 : Tree 12 := .split 33 0xa3b8ba5364b14031b490325043b9b365b0659053506243b140315321b365526343b15321325043b9b365526350625321526364515321549032505263506121606310 1 6 (176214689946537) box27719_14_gram127 box27719_14_gram128
private theorem box27719_14_gram126_checked : box27719_14_gram126.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram125_left = true :=
  Tree.checkToFrom_split_eq box27719_14_gram126_run box27719_14_gram126_left_eq box27719_14_gram126_right_eq box27719_14_gram127_checked box27719_14_gram128_checked

private def box27719_14_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram125_right.bind (run row27719Orientation.signs 20 0xb3655263532132502165b06598b352635062532152635321b3652165526332505263506121606310))).map Grid.toRows)
private def box27719_14_gram129_run0 : Option (Grid 12) := box27719_14_gram129_run0Rows.map Grid.ofRows
private theorem box27719_14_gram129_run0_eq : (box27719_14_gram125_right.bind (run row27719Orientation.signs 20 0xb3655263532132502165b06598b352635062532152635321b3652165526332505263506121606310)) = box27719_14_gram129_run0 := by decide +kernel

private theorem box27719_14_gram129_run : box27719_14_gram125_right.bind (run row27719Orientation.signs 20 0xb3655263532132502165b06598b352635062532152635321b3652165526332505263506121606310) = box27719_14_gram129_run0 :=
  box27719_14_gram129_run0_eq

private def box27719_14_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram129_run0 0 0 1 6 (176214689946537) false).map Grid.toRows)
private def box27719_14_gram129_left : Option (Grid 12) := box27719_14_gram129_leftRows.map Grid.ofRows
private theorem box27719_14_gram129_left_eq : splitChild? row27719Orientation.signs box27719_14_gram129_run0 0 0 1 6 (176214689946537) false = box27719_14_gram129_left := by decide +kernel

private def box27719_14_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram129_run0 0 0 1 6 (176214689946537) true).map Grid.toRows)
private def box27719_14_gram129_right : Option (Grid 12) := box27719_14_gram129_rightRows.map Grid.ofRows
private theorem box27719_14_gram129_right_eq : splitChild? row27719Orientation.signs box27719_14_gram129_run0 0 0 1 6 (176214689946537) true = box27719_14_gram129_right := by decide +kernel

private def box27719_14_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram129_left.bind (run row27719Orientation.signs 28 0x642042a7a486a263a65386b184b164b1643140315321b490325043b9a386b365b165216584935263905343b1b06150616451532121606310))).map Grid.toRows)
private def box27719_14_gram130_run0 : Option (Grid 12) := box27719_14_gram130_run0Rows.map Grid.ofRows
private theorem box27719_14_gram130_run0_eq : (box27719_14_gram129_left.bind (run row27719Orientation.signs 28 0x642042a7a486a263a65386b184b164b1643140315321b490325043b9a386b365b165216584935263905343b1b06150616451532121606310)) = box27719_14_gram130_run0 := by decide +kernel

private theorem box27719_14_gram130_run : box27719_14_gram129_left.bind (run row27719Orientation.signs 28 0x642042a7a486a263a65386b184b164b1643140315321b490325043b9a386b365b165216584935263905343b1b06150616451532121606310) = box27719_14_gram130_run0 :=
  box27719_14_gram130_run0_eq

def box27719_14_gram130 : Tree 12 := .close 28 0x642042a7a486a263a65386b184b164b1643140315321b490325043b9a386b365b165216584935263905343b1b06150616451532121606310
private theorem box27719_14_gram130_checked : box27719_14_gram130.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram129_left = true :=
  Tree.checkToFrom_close_eq box27719_14_gram130_run (by decide +kernel)

private def box27719_14_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram129_right.bind (run row27719Orientation.signs 25 0x42a7a486a653a25384b164b14231b49043b9a3b8b3655263ba53905343b1b0616451532154903250b1652165849343b15061))).map Grid.toRows)
private def box27719_14_gram131_run0 : Option (Grid 12) := box27719_14_gram131_run0Rows.map Grid.ofRows
private theorem box27719_14_gram131_run0_eq : (box27719_14_gram129_right.bind (run row27719Orientation.signs 25 0x42a7a486a653a25384b164b14231b49043b9a3b8b3655263ba53905343b1b0616451532154903250b1652165849343b15061)) = box27719_14_gram131_run0 := by decide +kernel

private theorem box27719_14_gram131_run : box27719_14_gram129_right.bind (run row27719Orientation.signs 25 0x42a7a486a653a25384b164b14231b49043b9a3b8b3655263ba53905343b1b0616451532154903250b1652165849343b15061) = box27719_14_gram131_run0 :=
  box27719_14_gram131_run0_eq

def box27719_14_gram131 : Tree 12 := .close 25 0x42a7a486a653a25384b164b14231b49043b9a3b8b3655263ba53905343b1b0616451532154903250b1652165849343b15061
private theorem box27719_14_gram131_checked : box27719_14_gram131.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram129_right = true :=
  Tree.checkToFrom_close_eq box27719_14_gram131_run (by decide +kernel)

def box27719_14_gram129 : Tree 12 := .split 20 0xb3655263532132502165b06598b352635062532152635321b3652165526332505263506121606310 1 6 (176214689946537) box27719_14_gram130 box27719_14_gram131
private theorem box27719_14_gram129_checked : box27719_14_gram129.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram125_right = true :=
  Tree.checkToFrom_split_eq box27719_14_gram129_run box27719_14_gram129_left_eq box27719_14_gram129_right_eq box27719_14_gram130_checked box27719_14_gram131_checked

def box27719_14_gram125 : Tree 12 := .split 3 0x54b13210b165 0 6 (198044980524768) box27719_14_gram126 box27719_14_gram129
private theorem box27719_14_gram125_checked : box27719_14_gram125.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram124_left = true :=
  Tree.checkToFrom_split_eq box27719_14_gram125_run box27719_14_gram125_left_eq box27719_14_gram125_right_eq box27719_14_gram126_checked box27719_14_gram129_checked

private def box27719_14_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram124_right.bind (run row27719Orientation.signs 8 0x2165526385b13210a386b16521656310))).map Grid.toRows)
private def box27719_14_gram132_run0 : Option (Grid 12) := box27719_14_gram132_run0Rows.map Grid.ofRows
private theorem box27719_14_gram132_run0_eq : (box27719_14_gram124_right.bind (run row27719Orientation.signs 8 0x2165526385b13210a386b16521656310)) = box27719_14_gram132_run0 := by decide +kernel

private theorem box27719_14_gram132_run : box27719_14_gram124_right.bind (run row27719Orientation.signs 8 0x2165526385b13210a386b16521656310) = box27719_14_gram132_run0 :=
  box27719_14_gram132_run0_eq

private def box27719_14_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram132_run0 0 0 0 6 (198044980524768) false).map Grid.toRows)
private def box27719_14_gram132_left : Option (Grid 12) := box27719_14_gram132_leftRows.map Grid.ofRows
private theorem box27719_14_gram132_left_eq : splitChild? row27719Orientation.signs box27719_14_gram132_run0 0 0 0 6 (198044980524768) false = box27719_14_gram132_left := by decide +kernel

private def box27719_14_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram132_run0 0 0 0 6 (198044980524768) true).map Grid.toRows)
private def box27719_14_gram132_right : Option (Grid 12) := box27719_14_gram132_rightRows.map Grid.ofRows
private theorem box27719_14_gram132_right_eq : splitChild? row27719Orientation.signs box27719_14_gram132_run0 0 0 0 6 (198044980524768) true = box27719_14_gram132_right := by decide +kernel

private def box27719_14_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram132_left.bind (run row27719Orientation.signs 21 0x5062321021658493526398b143b15321321082b5b265216582a38563a2635263b2515321216063103210))).map Grid.toRows)
private def box27719_14_gram133_run0 : Option (Grid 12) := box27719_14_gram133_run0Rows.map Grid.ofRows
private theorem box27719_14_gram133_run0_eq : (box27719_14_gram132_left.bind (run row27719Orientation.signs 21 0x5062321021658493526398b143b15321321082b5b265216582a38563a2635263b2515321216063103210)) = box27719_14_gram133_run0 := by decide +kernel

private theorem box27719_14_gram133_run : box27719_14_gram132_left.bind (run row27719Orientation.signs 21 0x5062321021658493526398b143b15321321082b5b265216582a38563a2635263b2515321216063103210) = box27719_14_gram133_run0 :=
  box27719_14_gram133_run0_eq

private def box27719_14_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram133_run0 0 0 1 6 (198291177810516) false).map Grid.toRows)
private def box27719_14_gram133_left : Option (Grid 12) := box27719_14_gram133_leftRows.map Grid.ofRows
private theorem box27719_14_gram133_left_eq : splitChild? row27719Orientation.signs box27719_14_gram133_run0 0 0 1 6 (198291177810516) false = box27719_14_gram133_left := by decide +kernel

private def box27719_14_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram133_run0 0 0 1 6 (198291177810516) true).map Grid.toRows)
private def box27719_14_gram133_right : Option (Grid 12) := box27719_14_gram133_rightRows.map Grid.ofRows
private theorem box27719_14_gram133_right_eq : splitChild? row27719Orientation.signs box27719_14_gram133_run0 0 0 1 6 (198291177810516) true = box27719_14_gram133_right := by decide +kernel

private def box27719_14_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram133_left.bind (run row27719Orientation.signs 32 0x642042a7a486846340626042642042a7a486a25384b1645142514031b4904350526354b140b1b061b4903250541043b9a386b365b165b06590535061532121606310))).map Grid.toRows)
private def box27719_14_gram134_run0 : Option (Grid 12) := box27719_14_gram134_run0Rows.map Grid.ofRows
private theorem box27719_14_gram134_run0_eq : (box27719_14_gram133_left.bind (run row27719Orientation.signs 32 0x642042a7a486846340626042642042a7a486a25384b1645142514031b4904350526354b140b1b061b4903250541043b9a386b365b165b06590535061532121606310)) = box27719_14_gram134_run0 := by decide +kernel

private def box27719_14_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram134_run0.bind (run row27719Orientation.signs 1 0x6420))).map Grid.toRows)
private def box27719_14_gram134_run32 : Option (Grid 12) := box27719_14_gram134_run32Rows.map Grid.ofRows
private theorem box27719_14_gram134_run32_eq : (box27719_14_gram134_run0.bind (run row27719Orientation.signs 1 0x6420)) = box27719_14_gram134_run32 := by decide +kernel

private theorem box27719_14_gram134_run : box27719_14_gram133_left.bind (run row27719Orientation.signs 33 0x642042a7a486846340626042642042a7a486a25384b1645142514031b4904350526354b140b1b061b4903250541043b9a386b365b165b06590535061532121606310) = box27719_14_gram134_run32 :=
  run_from_eq row27719Orientation.signs 32 1 0x642042a7a486846340626042642042a7a486a25384b1645142514031b4904350526354b140b1b061b4903250541043b9a386b365b165b06590535061532121606310 box27719_14_gram134_run0_eq (box27719_14_gram134_run32_eq)

def box27719_14_gram134 : Tree 12 := .close 33 0x642042a7a486846340626042642042a7a486a25384b1645142514031b4904350526354b140b1b061b4903250541043b9a386b365b165b06590535061532121606310
private theorem box27719_14_gram134_checked : box27719_14_gram134.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram133_left = true :=
  Tree.checkToFrom_close_eq box27719_14_gram134_run (by decide +kernel)

private def box27719_14_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram133_right.bind (run row27719Orientation.signs 32 0x32b1b23121503210b38787a6b26586b4736452634352b742763284b16451534142b0b4902150b210321073b842a787a684a6a48687a5b265216573645263a2539053a4725062b352b742764275428532753284b154b182b140b16451b0515341b02195b042b0b4902150752073204310b210321042a7a486b265216570b4b7645263a253905370625062764284b154b164514251b0515341b02195b0b4902150b26552639053506254b140b1b0515341b02195b0b49043103210b265216552639053506285b154b140b1b05185215321b021b49054103210a386b265b1652165b06582635263905350616310))).map Grid.toRows)
private def box27719_14_gram135_run0 : Option (Grid 12) := box27719_14_gram135_run0Rows.map Grid.ofRows
private theorem box27719_14_gram135_run0_eq : (box27719_14_gram133_right.bind (run row27719Orientation.signs 32 0x32b1b23121503210b38787a6b26586b4736452634352b742763284b16451534142b0b4902150b210321073b842a787a684a6a48687a5b265216573645263a2539053a4725062b352b742764275428532753284b154b182b140b16451b0515341b02195b042b0b4902150752073204310b210321042a7a486b265216570b4b7645263a253905370625062764284b154b164514251b0515341b02195b0b4902150b26552639053506254b140b1b0515341b02195b0b49043103210b265216552639053506285b154b140b1b05185215321b021b49054103210a386b265b1652165b06582635263905350616310)) = box27719_14_gram135_run0 := by decide +kernel

private def box27719_14_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram135_run0.bind (run row27719Orientation.signs 32 0x32b1b23121503210b38787a6b26586b4736452634352b742763284b16451534142b0b4902150b210321073b842a787a684a6a48687a5b265216573645263a2539053a4725062b352b742764275428532753284b154b182b140b16451b0515341b02195b042b0b4902150752073204310b210321042a7a486b265216570b4b7645263a253905370625062764284b154b164514251b0515341b02195b0b4902150b26552639053506254b140b1))).map Grid.toRows)
private def box27719_14_gram135_run32 : Option (Grid 12) := box27719_14_gram135_run32Rows.map Grid.ofRows
private theorem box27719_14_gram135_run32_eq : (box27719_14_gram135_run0.bind (run row27719Orientation.signs 32 0x32b1b23121503210b38787a6b26586b4736452634352b742763284b16451534142b0b4902150b210321073b842a787a684a6a48687a5b265216573645263a2539053a4725062b352b742764275428532753284b154b182b140b16451b0515341b02195b042b0b4902150752073204310b210321042a7a486b265216570b4b7645263a253905370625062764284b154b164514251b0515341b02195b0b4902150b26552639053506254b140b1)) = box27719_14_gram135_run32 := by decide +kernel

private def box27719_14_gram135_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram135_run32.bind (run row27719Orientation.signs 32 0x32b1b23121503210b38787a6b26586b4736452634352b742763284b16451534142b0b4902150b210321073b842a787a684a6a48687a5b265216573645263a2539053a4725062b352b742764275428532753284b154b182b140b16451b0515341b02195b042b0b49021507520))).map Grid.toRows)
private def box27719_14_gram135_run64 : Option (Grid 12) := box27719_14_gram135_run64Rows.map Grid.ofRows
private theorem box27719_14_gram135_run64_eq : (box27719_14_gram135_run32.bind (run row27719Orientation.signs 32 0x32b1b23121503210b38787a6b26586b4736452634352b742763284b16451534142b0b4902150b210321073b842a787a684a6a48687a5b265216573645263a2539053a4725062b352b742764275428532753284b154b182b140b16451b0515341b02195b042b0b49021507520)) = box27719_14_gram135_run64 := by decide +kernel

private def box27719_14_gram135_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram135_run64.bind (run row27719Orientation.signs 22 0x32b1b23121503210b38787a6b26586b4736452634352b742763284b16451534142b0b4902150b210321073b8))).map Grid.toRows)
private def box27719_14_gram135_run96 : Option (Grid 12) := box27719_14_gram135_run96Rows.map Grid.ofRows
private theorem box27719_14_gram135_run96_eq : (box27719_14_gram135_run64.bind (run row27719Orientation.signs 22 0x32b1b23121503210b38787a6b26586b4736452634352b742763284b16451534142b0b4902150b210321073b8)) = box27719_14_gram135_run96 := by decide +kernel

private theorem box27719_14_gram135_run : box27719_14_gram133_right.bind (run row27719Orientation.signs 118 0x32b1b23121503210b38787a6b26586b4736452634352b742763284b16451534142b0b4902150b210321073b842a787a684a6a48687a5b265216573645263a2539053a4725062b352b742764275428532753284b154b182b140b16451b0515341b02195b042b0b4902150752073204310b210321042a7a486b265216570b4b7645263a253905370625062764284b154b164514251b0515341b02195b0b4902150b26552639053506254b140b1b0515341b02195b0b49043103210b265216552639053506285b154b140b1b05185215321b021b49054103210a386b265b1652165b06582635263905350616310) = box27719_14_gram135_run96 :=
  run_from_eq row27719Orientation.signs 32 86 0x32b1b23121503210b38787a6b26586b4736452634352b742763284b16451534142b0b4902150b210321073b842a787a684a6a48687a5b265216573645263a2539053a4725062b352b742764275428532753284b154b182b140b16451b0515341b02195b042b0b4902150752073204310b210321042a7a486b265216570b4b7645263a253905370625062764284b154b164514251b0515341b02195b0b4902150b26552639053506254b140b1b0515341b02195b0b49043103210b265216552639053506285b154b140b1b05185215321b021b49054103210a386b265b1652165b06582635263905350616310 box27719_14_gram135_run0_eq (run_from_eq row27719Orientation.signs 32 54 0x32b1b23121503210b38787a6b26586b4736452634352b742763284b16451534142b0b4902150b210321073b842a787a684a6a48687a5b265216573645263a2539053a4725062b352b742764275428532753284b154b182b140b16451b0515341b02195b042b0b4902150752073204310b210321042a7a486b265216570b4b7645263a253905370625062764284b154b164514251b0515341b02195b0b4902150b26552639053506254b140b1 box27719_14_gram135_run32_eq (run_from_eq row27719Orientation.signs 32 22 0x32b1b23121503210b38787a6b26586b4736452634352b742763284b16451534142b0b4902150b210321073b842a787a684a6a48687a5b265216573645263a2539053a4725062b352b742764275428532753284b154b182b140b16451b0515341b02195b042b0b49021507520 box27719_14_gram135_run64_eq (box27719_14_gram135_run96_eq)))

def box27719_14_gram135 : Tree 12 := .close 118 0x32b1b23121503210b38787a6b26586b4736452634352b742763284b16451534142b0b4902150b210321073b842a787a684a6a48687a5b265216573645263a2539053a4725062b352b742764275428532753284b154b182b140b16451b0515341b02195b042b0b4902150752073204310b210321042a7a486b265216570b4b7645263a253905370625062764284b154b164514251b0515341b02195b0b4902150b26552639053506254b140b1b0515341b02195b0b49043103210b265216552639053506285b154b140b1b05185215321b021b49054103210a386b265b1652165b06582635263905350616310
private theorem box27719_14_gram135_checked : box27719_14_gram135.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram133_right = true :=
  Tree.checkToFrom_close_eq box27719_14_gram135_run (by decide +kernel)

def box27719_14_gram133 : Tree 12 := .split 21 0x5062321021658493526398b143b15321321082b5b265216582a38563a2635263b2515321216063103210 1 6 (198291177810516) box27719_14_gram134 box27719_14_gram135
private theorem box27719_14_gram133_checked : box27719_14_gram133.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram132_left = true :=
  Tree.checkToFrom_split_eq box27719_14_gram133_run box27719_14_gram133_left_eq box27719_14_gram133_right_eq box27719_14_gram134_checked box27719_14_gram135_checked

private def box27719_14_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram132_right.bind (run row27719Orientation.signs 12 0xb051502132102165b065506298b152635321216063103210))).map Grid.toRows)
private def box27719_14_gram136_run0 : Option (Grid 12) := box27719_14_gram136_run0Rows.map Grid.ofRows
private theorem box27719_14_gram136_run0_eq : (box27719_14_gram132_right.bind (run row27719Orientation.signs 12 0xb051502132102165b065506298b152635321216063103210)) = box27719_14_gram136_run0 := by decide +kernel

private theorem box27719_14_gram136_run : box27719_14_gram132_right.bind (run row27719Orientation.signs 12 0xb051502132102165b065506298b152635321216063103210) = box27719_14_gram136_run0 :=
  box27719_14_gram136_run0_eq

private def box27719_14_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram136_run0 0 0 1 6 (198291177810516) false).map Grid.toRows)
private def box27719_14_gram136_left : Option (Grid 12) := box27719_14_gram136_leftRows.map Grid.ofRows
private theorem box27719_14_gram136_left_eq : splitChild? row27719Orientation.signs box27719_14_gram136_run0 0 0 1 6 (198291177810516) false = box27719_14_gram136_left := by decide +kernel

private def box27719_14_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram136_run0 0 0 1 6 (198291177810516) true).map Grid.toRows)
private def box27719_14_gram136_right : Option (Grid 12) := box27719_14_gram136_rightRows.map Grid.ofRows
private theorem box27719_14_gram136_right_eq : splitChild? row27719Orientation.signs box27719_14_gram136_run0 0 0 1 6 (198291177810516) true = box27719_14_gram136_right := by decide +kernel

private def box27719_14_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram136_left.bind (run row27719Orientation.signs 32 0x642042a7a486a653a25340b284b164514251b051b490a3b842a7a486ba53a2539053506284b164b154b140b16451b3215321b021b4905490b2103210a386b265b1652165b06584935263905343b15061532121606310))).map Grid.toRows)
private def box27719_14_gram137_run0 : Option (Grid 12) := box27719_14_gram137_run0Rows.map Grid.ofRows
private theorem box27719_14_gram137_run0_eq : (box27719_14_gram136_left.bind (run row27719Orientation.signs 32 0x642042a7a486a653a25340b284b164514251b051b490a3b842a7a486ba53a2539053506284b164b154b140b16451b3215321b021b4905490b2103210a386b265b1652165b06584935263905343b15061532121606310)) = box27719_14_gram137_run0 := by decide +kernel

private def box27719_14_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram137_run0.bind (run row27719Orientation.signs 11 0x642042a7a486a653a25340b284b164514251b051b490))).map Grid.toRows)
private def box27719_14_gram137_run32 : Option (Grid 12) := box27719_14_gram137_run32Rows.map Grid.ofRows
private theorem box27719_14_gram137_run32_eq : (box27719_14_gram137_run0.bind (run row27719Orientation.signs 11 0x642042a7a486a653a25340b284b164514251b051b490)) = box27719_14_gram137_run32 := by decide +kernel

private theorem box27719_14_gram137_run : box27719_14_gram136_left.bind (run row27719Orientation.signs 43 0x642042a7a486a653a25340b284b164514251b051b490a3b842a7a486ba53a2539053506284b164b154b140b16451b3215321b021b4905490b2103210a386b265b1652165b06584935263905343b15061532121606310) = box27719_14_gram137_run32 :=
  run_from_eq row27719Orientation.signs 32 11 0x642042a7a486a653a25340b284b164514251b051b490a3b842a7a486ba53a2539053506284b164b154b140b16451b3215321b021b4905490b2103210a386b265b1652165b06584935263905343b15061532121606310 box27719_14_gram137_run0_eq (box27719_14_gram137_run32_eq)

def box27719_14_gram137 : Tree 12 := .close 43 0x642042a7a486a653a25340b284b164514251b051b490a3b842a7a486ba53a2539053506284b164b154b140b16451b3215321b021b4905490b2103210a386b265b1652165b06584935263905343b15061532121606310
private theorem box27719_14_gram137_checked : box27719_14_gram137.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram136_left = true :=
  Tree.checkToFrom_close_eq box27719_14_gram137_run (by decide +kernel)

private def box27719_14_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram136_right.bind (run row27719Orientation.signs 3 0x605252102165))).map Grid.toRows)
private def box27719_14_gram138_run0 : Option (Grid 12) := box27719_14_gram138_run0Rows.map Grid.ofRows
private theorem box27719_14_gram138_run0_eq : (box27719_14_gram136_right.bind (run row27719Orientation.signs 3 0x605252102165)) = box27719_14_gram138_run0 := by decide +kernel

private theorem box27719_14_gram138_run : box27719_14_gram136_right.bind (run row27719Orientation.signs 3 0x605252102165) = box27719_14_gram138_run0 :=
  box27719_14_gram138_run0_eq

def box27719_14_gram138 : Tree 12 := .close 3 0x605252102165
private theorem box27719_14_gram138_checked : box27719_14_gram138.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram136_right = true :=
  Tree.checkToFrom_close_eq box27719_14_gram138_run (by decide +kernel)

def box27719_14_gram136 : Tree 12 := .split 12 0xb051502132102165b065506298b152635321216063103210 1 6 (198291177810516) box27719_14_gram137 box27719_14_gram138
private theorem box27719_14_gram136_checked : box27719_14_gram136.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram132_right = true :=
  Tree.checkToFrom_split_eq box27719_14_gram136_run box27719_14_gram136_left_eq box27719_14_gram136_right_eq box27719_14_gram137_checked box27719_14_gram138_checked

def box27719_14_gram132 : Tree 12 := .split 8 0x2165526385b13210a386b16521656310 0 6 (198044980524768) box27719_14_gram133 box27719_14_gram136
private theorem box27719_14_gram132_checked : box27719_14_gram132.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram124_right = true :=
  Tree.checkToFrom_split_eq box27719_14_gram132_run box27719_14_gram132_left_eq box27719_14_gram132_right_eq box27719_14_gram133_checked box27719_14_gram136_checked

def box27719_14_gram124 : Tree 12 := .split 4 0xa3b8b36521606310 1 6 (187252933878527) box27719_14_gram125 box27719_14_gram132
private theorem box27719_14_gram124_checked : box27719_14_gram124.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram112_right = true :=
  Tree.checkToFrom_split_eq box27719_14_gram124_run box27719_14_gram124_left_eq box27719_14_gram124_right_eq box27719_14_gram125_checked box27719_14_gram132_checked

def box27719_14_gram112 : Tree 12 := .split 3 0xba81b041b165 0 6 (186760539307031) box27719_14_gram113 box27719_14_gram124
theorem box27719_14_gram112_checked : box27719_14_gram112.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram88_right = true :=
  Tree.checkToFrom_split_eq box27719_14_gram112_run box27719_14_gram112_left_eq box27719_14_gram112_right_eq box27719_14_gram113_checked box27719_14_gram124_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
