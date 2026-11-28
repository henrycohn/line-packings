module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box13.Bounds

/-! # Gram checks for row 27719 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27719_13_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram80_right.bind (run row27719Orientation.signs 1 0x5061))).map Grid.toRows)
private def box27719_13_gram100_run0 : Option (Grid 12) := box27719_13_gram100_run0Rows.map Grid.ofRows
private theorem box27719_13_gram100_run0_eq : (box27719_13_gram80_right.bind (run row27719Orientation.signs 1 0x5061)) = box27719_13_gram100_run0 := by decide +kernel

private theorem box27719_13_gram100_run : box27719_13_gram80_right.bind (run row27719Orientation.signs 1 0x5061) = box27719_13_gram100_run0 :=
  box27719_13_gram100_run0_eq

private def box27719_13_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram100_run0 0 0 0 6 (186300274118917) false).map Grid.toRows)
private def box27719_13_gram100_left : Option (Grid 12) := box27719_13_gram100_leftRows.map Grid.ofRows
private theorem box27719_13_gram100_left_eq : splitChild? row27719Orientation.signs box27719_13_gram100_run0 0 0 0 6 (186300274118917) false = box27719_13_gram100_left := by decide +kernel

private def box27719_13_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram100_run0 0 0 0 6 (186300274118917) true).map Grid.toRows)
private def box27719_13_gram100_right : Option (Grid 12) := box27719_13_gram100_rightRows.map Grid.ofRows
private theorem box27719_13_gram100_right_eq : splitChild? row27719Orientation.signs box27719_13_gram100_run0 0 0 0 6 (186300274118917) true = box27719_13_gram100_right := by decide +kernel

private def box27719_13_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram100_left.bind (run row27719Orientation.signs 2 0x52603210))).map Grid.toRows)
private def box27719_13_gram101_run0 : Option (Grid 12) := box27719_13_gram101_run0Rows.map Grid.ofRows
private theorem box27719_13_gram101_run0_eq : (box27719_13_gram100_left.bind (run row27719Orientation.signs 2 0x52603210)) = box27719_13_gram101_run0 := by decide +kernel

private theorem box27719_13_gram101_run : box27719_13_gram100_left.bind (run row27719Orientation.signs 2 0x52603210) = box27719_13_gram101_run0 :=
  box27719_13_gram101_run0_eq

private def box27719_13_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram101_run0 0 0 1 6 (186800457873884) false).map Grid.toRows)
private def box27719_13_gram101_left : Option (Grid 12) := box27719_13_gram101_leftRows.map Grid.ofRows
private theorem box27719_13_gram101_left_eq : splitChild? row27719Orientation.signs box27719_13_gram101_run0 0 0 1 6 (186800457873884) false = box27719_13_gram101_left := by decide +kernel

private def box27719_13_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram101_run0 0 0 1 6 (186800457873884) true).map Grid.toRows)
private def box27719_13_gram101_right : Option (Grid 12) := box27719_13_gram101_rightRows.map Grid.ofRows
private theorem box27719_13_gram101_right_eq : splitChild? row27719Orientation.signs box27719_13_gram101_run0 0 0 1 6 (186800457873884) true = box27719_13_gram101_right := by decide +kernel

private def box27719_13_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram101_left.bind (run row27719Orientation.signs 10 0x5263645154903250526354b13250b16550616310))).map Grid.toRows)
private def box27719_13_gram102_run0 : Option (Grid 12) := box27719_13_gram102_run0Rows.map Grid.ofRows
private theorem box27719_13_gram102_run0_eq : (box27719_13_gram101_left.bind (run row27719Orientation.signs 10 0x5263645154903250526354b13250b16550616310)) = box27719_13_gram102_run0 := by decide +kernel

private theorem box27719_13_gram102_run : box27719_13_gram101_left.bind (run row27719Orientation.signs 10 0x5263645154903250526354b13250b16550616310) = box27719_13_gram102_run0 :=
  box27719_13_gram102_run0_eq

private def box27719_13_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram102_run0 0 0 0 6 (174970418260589) false).map Grid.toRows)
private def box27719_13_gram102_left : Option (Grid 12) := box27719_13_gram102_leftRows.map Grid.ofRows
private theorem box27719_13_gram102_left_eq : splitChild? row27719Orientation.signs box27719_13_gram102_run0 0 0 0 6 (174970418260589) false = box27719_13_gram102_left := by decide +kernel

private def box27719_13_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram102_run0 0 0 0 6 (174970418260589) true).map Grid.toRows)
private def box27719_13_gram102_right : Option (Grid 12) := box27719_13_gram102_rightRows.map Grid.ofRows
private theorem box27719_13_gram102_right_eq : splitChild? row27719Orientation.signs box27719_13_gram102_run0 0 0 0 6 (174970418260589) true = box27719_13_gram102_right := by decide +kernel

private def box27719_13_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram102_left.bind (run row27719Orientation.signs 19 0x654154215460642042a7a463a263526340314350325043b9a386b36550615321216064106310))).map Grid.toRows)
private def box27719_13_gram103_run0 : Option (Grid 12) := box27719_13_gram103_run0Rows.map Grid.ofRows
private theorem box27719_13_gram103_run0_eq : (box27719_13_gram102_left.bind (run row27719Orientation.signs 19 0x654154215460642042a7a463a263526340314350325043b9a386b36550615321216064106310)) = box27719_13_gram103_run0 := by decide +kernel

private theorem box27719_13_gram103_run : box27719_13_gram102_left.bind (run row27719Orientation.signs 19 0x654154215460642042a7a463a263526340314350325043b9a386b36550615321216064106310) = box27719_13_gram103_run0 :=
  box27719_13_gram103_run0_eq

def box27719_13_gram103 : Tree 12 := .close 19 0x654154215460642042a7a463a263526340314350325043b9a386b36550615321216064106310
private theorem box27719_13_gram103_checked : box27719_13_gram103.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram102_left = true :=
  Tree.checkToFrom_close_eq box27719_13_gram103_run (by decide +kernel)

private def box27719_13_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram102_right.bind (run row27719Orientation.signs 20 0x654154216420542042a7a463a2635263a6535062643140314350325043b9a386b365532121606310))).map Grid.toRows)
private def box27719_13_gram104_run0 : Option (Grid 12) := box27719_13_gram104_run0Rows.map Grid.ofRows
private theorem box27719_13_gram104_run0_eq : (box27719_13_gram102_right.bind (run row27719Orientation.signs 20 0x654154216420542042a7a463a2635263a6535062643140314350325043b9a386b365532121606310)) = box27719_13_gram104_run0 := by decide +kernel

private theorem box27719_13_gram104_run : box27719_13_gram102_right.bind (run row27719Orientation.signs 20 0x654154216420542042a7a463a2635263a6535062643140314350325043b9a386b365532121606310) = box27719_13_gram104_run0 :=
  box27719_13_gram104_run0_eq

def box27719_13_gram104 : Tree 12 := .close 20 0x654154216420542042a7a463a2635263a6535062643140314350325043b9a386b365532121606310
private theorem box27719_13_gram104_checked : box27719_13_gram104.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram102_right = true :=
  Tree.checkToFrom_close_eq box27719_13_gram104_run (by decide +kernel)

def box27719_13_gram102 : Tree 12 := .split 10 0x5263645154903250526354b13250b16550616310 0 6 (174970418260589) box27719_13_gram103 box27719_13_gram104
private theorem box27719_13_gram102_checked : box27719_13_gram102.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram101_left = true :=
  Tree.checkToFrom_split_eq box27719_13_gram102_run box27719_13_gram102_left_eq box27719_13_gram102_right_eq box27719_13_gram103_checked box27719_13_gram104_checked

private def box27719_13_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram101_right.bind (run row27719Orientation.signs 4 0x54b1b041b1655061))).map Grid.toRows)
private def box27719_13_gram105_run0 : Option (Grid 12) := box27719_13_gram105_run0Rows.map Grid.ofRows
private theorem box27719_13_gram105_run0_eq : (box27719_13_gram101_right.bind (run row27719Orientation.signs 4 0x54b1b041b1655061)) = box27719_13_gram105_run0 := by decide +kernel

private theorem box27719_13_gram105_run : box27719_13_gram101_right.bind (run row27719Orientation.signs 4 0x54b1b041b1655061) = box27719_13_gram105_run0 :=
  box27719_13_gram105_run0_eq

private def box27719_13_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram105_run0 0 0 0 6 (174970418260589) false).map Grid.toRows)
private def box27719_13_gram105_left : Option (Grid 12) := box27719_13_gram105_leftRows.map Grid.ofRows
private theorem box27719_13_gram105_left_eq : splitChild? row27719Orientation.signs box27719_13_gram105_run0 0 0 0 6 (174970418260589) false = box27719_13_gram105_left := by decide +kernel

private def box27719_13_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram105_run0 0 0 0 6 (174970418260589) true).map Grid.toRows)
private def box27719_13_gram105_right : Option (Grid 12) := box27719_13_gram105_rightRows.map Grid.ofRows
private theorem box27719_13_gram105_right_eq : splitChild? row27719Orientation.signs box27719_13_gram105_run0 0 0 0 6 (174970418260589) true = box27719_13_gram105_right := by decide +kernel

private def box27719_13_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram105_left.bind (run row27719Orientation.signs 30 0x213042a7a4635062435254b1a2635263325064515321b4902130321042a7a463a263526354b140b16451b490213054103210a386b065506121606310))).map Grid.toRows)
private def box27719_13_gram106_run0 : Option (Grid 12) := box27719_13_gram106_run0Rows.map Grid.ofRows
private theorem box27719_13_gram106_run0_eq : (box27719_13_gram105_left.bind (run row27719Orientation.signs 30 0x213042a7a4635062435254b1a2635263325064515321b4902130321042a7a463a263526354b140b16451b490213054103210a386b065506121606310)) = box27719_13_gram106_run0 := by decide +kernel

private theorem box27719_13_gram106_run : box27719_13_gram105_left.bind (run row27719Orientation.signs 30 0x213042a7a4635062435254b1a2635263325064515321b4902130321042a7a463a263526354b140b16451b490213054103210a386b065506121606310) = box27719_13_gram106_run0 :=
  box27719_13_gram106_run0_eq

private def box27719_13_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram106_run0 0 0 1 6 (197880221854728) false).map Grid.toRows)
private def box27719_13_gram106_left : Option (Grid 12) := box27719_13_gram106_leftRows.map Grid.ofRows
private theorem box27719_13_gram106_left_eq : splitChild? row27719Orientation.signs box27719_13_gram106_run0 0 0 1 6 (197880221854728) false = box27719_13_gram106_left := by decide +kernel

private def box27719_13_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram106_run0 0 0 1 6 (197880221854728) true).map Grid.toRows)
private def box27719_13_gram106_right : Option (Grid 12) := box27719_13_gram106_rightRows.map Grid.ofRows
private theorem box27719_13_gram106_right_eq : splitChild? row27719Orientation.signs box27719_13_gram106_run0 0 0 1 6 (197880221854728) true = box27719_13_gram106_right := by decide +kernel

private def box27719_13_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram106_left.bind (run row27719Orientation.signs 14 0x604264514031542043b942a7b365a463a26350616451532121606310))).map Grid.toRows)
private def box27719_13_gram107_run0 : Option (Grid 12) := box27719_13_gram107_run0Rows.map Grid.ofRows
private theorem box27719_13_gram107_run0_eq : (box27719_13_gram106_left.bind (run row27719Orientation.signs 14 0x604264514031542043b942a7b365a463a26350616451532121606310)) = box27719_13_gram107_run0 := by decide +kernel

private theorem box27719_13_gram107_run : box27719_13_gram106_left.bind (run row27719Orientation.signs 14 0x604264514031542043b942a7b365a463a26350616451532121606310) = box27719_13_gram107_run0 :=
  box27719_13_gram107_run0_eq

def box27719_13_gram107 : Tree 12 := .close 14 0x604264514031542043b942a7b365a463a26350616451532121606310
private theorem box27719_13_gram107_checked : box27719_13_gram107.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram106_left = true :=
  Tree.checkToFrom_close_eq box27719_13_gram107_run (by decide +kernel)

private def box27719_13_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram106_right.bind (run row27719Orientation.signs 32 0x40314321402142b03250b24021402130b42042a7b265a463a2635263506240624352b042543254b16451b25142515341b0413250213064205420321042a7a386b265b165a463a2635263435240b1b06150616451532121606310))).map Grid.toRows)
private def box27719_13_gram108_run0 : Option (Grid 12) := box27719_13_gram108_run0Rows.map Grid.ofRows
private theorem box27719_13_gram108_run0_eq : (box27719_13_gram106_right.bind (run row27719Orientation.signs 32 0x40314321402142b03250b24021402130b42042a7b265a463a2635263506240624352b042543254b16451b25142515341b0413250213064205420321042a7a386b265b165a463a2635263435240b1b06150616451532121606310)) = box27719_13_gram108_run0 := by decide +kernel

private def box27719_13_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram108_run0.bind (run row27719Orientation.signs 13 0x40314321402142b03250b24021402130b42042a7b265a463a263))).map Grid.toRows)
private def box27719_13_gram108_run32 : Option (Grid 12) := box27719_13_gram108_run32Rows.map Grid.ofRows
private theorem box27719_13_gram108_run32_eq : (box27719_13_gram108_run0.bind (run row27719Orientation.signs 13 0x40314321402142b03250b24021402130b42042a7b265a463a263)) = box27719_13_gram108_run32 := by decide +kernel

private theorem box27719_13_gram108_run : box27719_13_gram106_right.bind (run row27719Orientation.signs 45 0x40314321402142b03250b24021402130b42042a7b265a463a2635263506240624352b042543254b16451b25142515341b0413250213064205420321042a7a386b265b165a463a2635263435240b1b06150616451532121606310) = box27719_13_gram108_run32 :=
  run_from_eq row27719Orientation.signs 32 13 0x40314321402142b03250b24021402130b42042a7b265a463a2635263506240624352b042543254b16451b25142515341b0413250213064205420321042a7a386b265b165a463a2635263435240b1b06150616451532121606310 box27719_13_gram108_run0_eq (box27719_13_gram108_run32_eq)

def box27719_13_gram108 : Tree 12 := .close 45 0x40314321402142b03250b24021402130b42042a7b265a463a2635263506240624352b042543254b16451b25142515341b0413250213064205420321042a7a386b265b165a463a2635263435240b1b06150616451532121606310
private theorem box27719_13_gram108_checked : box27719_13_gram108.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram106_right = true :=
  Tree.checkToFrom_close_eq box27719_13_gram108_run (by decide +kernel)

def box27719_13_gram106 : Tree 12 := .split 30 0x213042a7a4635062435254b1a2635263325064515321b4902130321042a7a463a263526354b140b16451b490213054103210a386b065506121606310 1 6 (197880221854728) box27719_13_gram107 box27719_13_gram108
private theorem box27719_13_gram106_checked : box27719_13_gram106.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram105_left = true :=
  Tree.checkToFrom_split_eq box27719_13_gram106_run box27719_13_gram106_left_eq box27719_13_gram106_right_eq box27719_13_gram107_checked box27719_13_gram108_checked

private def box27719_13_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram105_right.bind (run row27719Orientation.signs 14 0x506232502165b0655263506253213250526343503250506221606310))).map Grid.toRows)
private def box27719_13_gram109_run0 : Option (Grid 12) := box27719_13_gram109_run0Rows.map Grid.ofRows
private theorem box27719_13_gram109_run0_eq : (box27719_13_gram105_right.bind (run row27719Orientation.signs 14 0x506232502165b0655263506253213250526343503250506221606310)) = box27719_13_gram109_run0 := by decide +kernel

private theorem box27719_13_gram109_run : box27719_13_gram105_right.bind (run row27719Orientation.signs 14 0x506232502165b0655263506253213250526343503250506221606310) = box27719_13_gram109_run0 :=
  box27719_13_gram109_run0_eq

private def box27719_13_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram109_run0 0 0 1 6 (197880221854728) false).map Grid.toRows)
private def box27719_13_gram109_left : Option (Grid 12) := box27719_13_gram109_leftRows.map Grid.ofRows
private theorem box27719_13_gram109_left_eq : splitChild? row27719Orientation.signs box27719_13_gram109_run0 0 0 1 6 (197880221854728) false = box27719_13_gram109_left := by decide +kernel

private def box27719_13_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram109_run0 0 0 1 6 (197880221854728) true).map Grid.toRows)
private def box27719_13_gram109_right : Option (Grid 12) := box27719_13_gram109_rightRows.map Grid.ofRows
private theorem box27719_13_gram109_right_eq : splitChild? row27719Orientation.signs box27719_13_gram109_run0 0 0 1 6 (197880221854728) true = box27719_13_gram109_right := by decide +kernel

private def box27719_13_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram109_left.bind (run row27719Orientation.signs 28 0x54215240542042a7a4635263a253506254b140b1b0616451403153213250541043b9a386b365b1652165526340b1b0615061532121606310))).map Grid.toRows)
private def box27719_13_gram110_run0 : Option (Grid 12) := box27719_13_gram110_run0Rows.map Grid.ofRows
private theorem box27719_13_gram110_run0_eq : (box27719_13_gram109_left.bind (run row27719Orientation.signs 28 0x54215240542042a7a4635263a253506254b140b1b0616451403153213250541043b9a386b365b1652165526340b1b0615061532121606310)) = box27719_13_gram110_run0 := by decide +kernel

private theorem box27719_13_gram110_run : box27719_13_gram109_left.bind (run row27719Orientation.signs 28 0x54215240542042a7a4635263a253506254b140b1b0616451403153213250541043b9a386b365b1652165526340b1b0615061532121606310) = box27719_13_gram110_run0 :=
  box27719_13_gram110_run0_eq

def box27719_13_gram110 : Tree 12 := .close 28 0x54215240542042a7a4635263a253506254b140b1b0616451403153213250541043b9a386b365b1652165526340b1b0615061532121606310
private theorem box27719_13_gram110_checked : box27719_13_gram110.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram109_left = true :=
  Tree.checkToFrom_close_eq box27719_13_gram110_run (by decide +kernel)

private def box27719_13_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram109_right.bind (run row27719Orientation.signs 32 0xa386a376a6b5ba6586b4ba647364ba83a6738463a472a372b352435273427632645142515341b490325021306420542043b942a784a673a6b365b2657364a46384635263a2539053a472506243527642b04240b16451b2515341425042a7b265a463a263526354b164515321b49043503250213054103210a3867386b1652165b0655263905340b1b0615061532121606310))).map Grid.toRows)
private def box27719_13_gram111_run0 : Option (Grid 12) := box27719_13_gram111_run0Rows.map Grid.ofRows
private theorem box27719_13_gram111_run0_eq : (box27719_13_gram109_right.bind (run row27719Orientation.signs 32 0xa386a376a6b5ba6586b4ba647364ba83a6738463a472a372b352435273427632645142515341b490325021306420542043b942a784a673a6b365b2657364a46384635263a2539053a472506243527642b04240b16451b2515341425042a7b265a463a263526354b164515321b49043503250213054103210a3867386b1652165b0655263905340b1b0615061532121606310)) = box27719_13_gram111_run0 := by decide +kernel

private def box27719_13_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram111_run0.bind (run row27719Orientation.signs 32 0xa386a376a6b5ba6586b4ba647364ba83a6738463a472a372b352435273427632645142515341b490325021306420542043b942a784a673a6b365b2657364a46384635263a2539053a472506243527642b042))).map Grid.toRows)
private def box27719_13_gram111_run32 : Option (Grid 12) := box27719_13_gram111_run32Rows.map Grid.ofRows
private theorem box27719_13_gram111_run32_eq : (box27719_13_gram111_run0.bind (run row27719Orientation.signs 32 0xa386a376a6b5ba6586b4ba647364ba83a6738463a472a372b352435273427632645142515341b490325021306420542043b942a784a673a6b365b2657364a46384635263a2539053a472506243527642b042)) = box27719_13_gram111_run32 := by decide +kernel

private def box27719_13_gram111_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram111_run32.bind (run row27719Orientation.signs 9 0xa386a376a6b5ba6586b4ba647364ba83a673))).map Grid.toRows)
private def box27719_13_gram111_run64 : Option (Grid 12) := box27719_13_gram111_run64Rows.map Grid.ofRows
private theorem box27719_13_gram111_run64_eq : (box27719_13_gram111_run32.bind (run row27719Orientation.signs 9 0xa386a376a6b5ba6586b4ba647364ba83a673)) = box27719_13_gram111_run64 := by decide +kernel

private theorem box27719_13_gram111_run : box27719_13_gram109_right.bind (run row27719Orientation.signs 73 0xa386a376a6b5ba6586b4ba647364ba83a6738463a472a372b352435273427632645142515341b490325021306420542043b942a784a673a6b365b2657364a46384635263a2539053a472506243527642b04240b16451b2515341425042a7b265a463a263526354b164515321b49043503250213054103210a3867386b1652165b0655263905340b1b0615061532121606310) = box27719_13_gram111_run64 :=
  run_from_eq row27719Orientation.signs 32 41 0xa386a376a6b5ba6586b4ba647364ba83a6738463a472a372b352435273427632645142515341b490325021306420542043b942a784a673a6b365b2657364a46384635263a2539053a472506243527642b04240b16451b2515341425042a7b265a463a263526354b164515321b49043503250213054103210a3867386b1652165b0655263905340b1b0615061532121606310 box27719_13_gram111_run0_eq (run_from_eq row27719Orientation.signs 32 9 0xa386a376a6b5ba6586b4ba647364ba83a6738463a472a372b352435273427632645142515341b490325021306420542043b942a784a673a6b365b2657364a46384635263a2539053a472506243527642b042 box27719_13_gram111_run32_eq (box27719_13_gram111_run64_eq))

def box27719_13_gram111 : Tree 12 := .close 73 0xa386a376a6b5ba6586b4ba647364ba83a6738463a472a372b352435273427632645142515341b490325021306420542043b942a784a673a6b365b2657364a46384635263a2539053a472506243527642b04240b16451b2515341425042a7b265a463a263526354b164515321b49043503250213054103210a3867386b1652165b0655263905340b1b0615061532121606310
private theorem box27719_13_gram111_checked : box27719_13_gram111.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram109_right = true :=
  Tree.checkToFrom_close_eq box27719_13_gram111_run (by decide +kernel)

def box27719_13_gram109 : Tree 12 := .split 14 0x506232502165b0655263506253213250526343503250506221606310 1 6 (197880221854728) box27719_13_gram110 box27719_13_gram111
private theorem box27719_13_gram109_checked : box27719_13_gram109.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram105_right = true :=
  Tree.checkToFrom_split_eq box27719_13_gram109_run box27719_13_gram109_left_eq box27719_13_gram109_right_eq box27719_13_gram110_checked box27719_13_gram111_checked

def box27719_13_gram105 : Tree 12 := .split 4 0x54b1b041b1655061 0 6 (174970418260589) box27719_13_gram106 box27719_13_gram109
private theorem box27719_13_gram105_checked : box27719_13_gram105.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram101_right = true :=
  Tree.checkToFrom_split_eq box27719_13_gram105_run box27719_13_gram105_left_eq box27719_13_gram105_right_eq box27719_13_gram106_checked box27719_13_gram109_checked

def box27719_13_gram101 : Tree 12 := .split 2 0x52603210 1 6 (186800457873884) box27719_13_gram102 box27719_13_gram105
private theorem box27719_13_gram101_checked : box27719_13_gram101.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram100_left = true :=
  Tree.checkToFrom_split_eq box27719_13_gram101_run box27719_13_gram101_left_eq box27719_13_gram101_right_eq box27719_13_gram102_checked box27719_13_gram105_checked

private def box27719_13_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram100_right.bind (run row27719Orientation.signs 3 0x5260a3656310))).map Grid.toRows)
private def box27719_13_gram112_run0 : Option (Grid 12) := box27719_13_gram112_run0Rows.map Grid.ofRows
private theorem box27719_13_gram112_run0_eq : (box27719_13_gram100_right.bind (run row27719Orientation.signs 3 0x5260a3656310)) = box27719_13_gram112_run0 := by decide +kernel

private theorem box27719_13_gram112_run : box27719_13_gram100_right.bind (run row27719Orientation.signs 3 0x5260a3656310) = box27719_13_gram112_run0 :=
  box27719_13_gram112_run0_eq

private def box27719_13_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram112_run0 0 0 1 6 (186800457873884) false).map Grid.toRows)
private def box27719_13_gram112_left : Option (Grid 12) := box27719_13_gram112_leftRows.map Grid.ofRows
private theorem box27719_13_gram112_left_eq : splitChild? row27719Orientation.signs box27719_13_gram112_run0 0 0 1 6 (186800457873884) false = box27719_13_gram112_left := by decide +kernel

private def box27719_13_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram112_run0 0 0 1 6 (186800457873884) true).map Grid.toRows)
private def box27719_13_gram112_right : Option (Grid 12) := box27719_13_gram112_rightRows.map Grid.ofRows
private theorem box27719_13_gram112_right_eq : splitChild? row27719Orientation.signs box27719_13_gram112_run0 0 0 1 6 (186800457873884) true = box27719_13_gram112_right := by decide +kernel

private def box27719_13_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram112_left.bind (run row27719Orientation.signs 10 0x52633250526354b13210b165b065506121606310))).map Grid.toRows)
private def box27719_13_gram113_run0 : Option (Grid 12) := box27719_13_gram113_run0Rows.map Grid.ofRows
private theorem box27719_13_gram113_run0_eq : (box27719_13_gram112_left.bind (run row27719Orientation.signs 10 0x52633250526354b13210b165b065506121606310)) = box27719_13_gram113_run0 := by decide +kernel

private theorem box27719_13_gram113_run : box27719_13_gram112_left.bind (run row27719Orientation.signs 10 0x52633250526354b13210b165b065506121606310) = box27719_13_gram113_run0 :=
  box27719_13_gram113_run0_eq

private def box27719_13_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram113_run0 0 0 0 6 (197630129977245) false).map Grid.toRows)
private def box27719_13_gram113_left : Option (Grid 12) := box27719_13_gram113_leftRows.map Grid.ofRows
private theorem box27719_13_gram113_left_eq : splitChild? row27719Orientation.signs box27719_13_gram113_run0 0 0 0 6 (197630129977245) false = box27719_13_gram113_left := by decide +kernel

private def box27719_13_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram113_run0 0 0 0 6 (197630129977245) true).map Grid.toRows)
private def box27719_13_gram113_right : Option (Grid 12) := box27719_13_gram113_rightRows.map Grid.ofRows
private theorem box27719_13_gram113_right_eq : splitChild? row27719Orientation.signs box27719_13_gram113_run0 0 0 0 6 (197630129977245) true = box27719_13_gram113_right := by decide +kernel

private def box27719_13_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram113_left.bind (run row27719Orientation.signs 32 0x32a5a274a4635263a653a47243526451423164205420a3b842a743a6a274a463ba53a653a253a47264b1423140315321b490325043b9a3b842a7b365b065a463a2635263ba53a6539053506243b1643140315321325043b9a386b3655263506243b16451532154903250b36552635062b06150615321216032506310))).map Grid.toRows)
private def box27719_13_gram114_run0 : Option (Grid 12) := box27719_13_gram114_run0Rows.map Grid.ofRows
private theorem box27719_13_gram114_run0_eq : (box27719_13_gram113_left.bind (run row27719Orientation.signs 32 0x32a5a274a4635263a653a47243526451423164205420a3b842a743a6a274a463ba53a653a253a47264b1423140315321b490325043b9a3b842a7b365b065a463a2635263ba53a6539053506243b1643140315321325043b9a386b3655263506243b16451532154903250b36552635062b06150615321216032506310)) = box27719_13_gram114_run0 := by decide +kernel

private def box27719_13_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram114_run0.bind (run row27719Orientation.signs 30 0x32a5a274a4635263a653a47243526451423164205420a3b842a743a6a274a463ba53a653a253a47264b1423140315321b490325043b9a3b842a7b365))).map Grid.toRows)
private def box27719_13_gram114_run32 : Option (Grid 12) := box27719_13_gram114_run32Rows.map Grid.ofRows
private theorem box27719_13_gram114_run32_eq : (box27719_13_gram114_run0.bind (run row27719Orientation.signs 30 0x32a5a274a4635263a653a47243526451423164205420a3b842a743a6a274a463ba53a653a253a47264b1423140315321b490325043b9a3b842a7b365)) = box27719_13_gram114_run32 := by decide +kernel

private theorem box27719_13_gram114_run : box27719_13_gram113_left.bind (run row27719Orientation.signs 62 0x32a5a274a4635263a653a47243526451423164205420a3b842a743a6a274a463ba53a653a253a47264b1423140315321b490325043b9a3b842a7b365b065a463a2635263ba53a6539053506243b1643140315321325043b9a386b3655263506243b16451532154903250b36552635062b06150615321216032506310) = box27719_13_gram114_run32 :=
  run_from_eq row27719Orientation.signs 32 30 0x32a5a274a4635263a653a47243526451423164205420a3b842a743a6a274a463ba53a653a253a47264b1423140315321b490325043b9a3b842a7b365b065a463a2635263ba53a6539053506243b1643140315321325043b9a386b3655263506243b16451532154903250b36552635062b06150615321216032506310 box27719_13_gram114_run0_eq (box27719_13_gram114_run32_eq)

def box27719_13_gram114 : Tree 12 := .close 62 0x32a5a274a4635263a653a47243526451423164205420a3b842a743a6a274a463ba53a653a253a47264b1423140315321b490325043b9a3b842a7b365b065a463a2635263ba53a6539053506243b1643140315321325043b9a386b3655263506243b16451532154903250b36552635062b06150615321216032506310
private theorem box27719_13_gram114_checked : box27719_13_gram114.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram113_left = true :=
  Tree.checkToFrom_close_eq box27719_13_gram114_run (by decide +kernel)

private def box27719_13_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram113_right.bind (run row27719Orientation.signs 14 0xb3658493526343b164515321216598b3b36552635321216032506310))).map Grid.toRows)
private def box27719_13_gram115_run0 : Option (Grid 12) := box27719_13_gram115_run0Rows.map Grid.ofRows
private theorem box27719_13_gram115_run0_eq : (box27719_13_gram113_right.bind (run row27719Orientation.signs 14 0xb3658493526343b164515321216598b3b36552635321216032506310)) = box27719_13_gram115_run0 := by decide +kernel

private theorem box27719_13_gram115_run : box27719_13_gram113_right.bind (run row27719Orientation.signs 14 0xb3658493526343b164515321216598b3b36552635321216032506310) = box27719_13_gram115_run0 :=
  box27719_13_gram115_run0_eq

private def box27719_13_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram115_run0 0 0 1 6 (175720693893040) false).map Grid.toRows)
private def box27719_13_gram115_left : Option (Grid 12) := box27719_13_gram115_leftRows.map Grid.ofRows
private theorem box27719_13_gram115_left_eq : splitChild? row27719Orientation.signs box27719_13_gram115_run0 0 0 1 6 (175720693893040) false = box27719_13_gram115_left := by decide +kernel

private def box27719_13_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram115_run0 0 0 1 6 (175720693893040) true).map Grid.toRows)
private def box27719_13_gram115_right : Option (Grid 12) := box27719_13_gram115_rightRows.map Grid.ofRows
private theorem box27719_13_gram115_right_eq : splitChild? row27719Orientation.signs box27719_13_gram115_run0 0 0 1 6 (175720693893040) true = box27719_13_gram115_right := by decide +kernel

private def box27719_13_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram115_left.bind (run row27719Orientation.signs 24 0x42a7a486a263a65386b184b164b1643142315321b490325043b9a386b365b1655263905343b1b0615061532121606310))).map Grid.toRows)
private def box27719_13_gram116_run0 : Option (Grid 12) := box27719_13_gram116_run0Rows.map Grid.ofRows
private theorem box27719_13_gram116_run0_eq : (box27719_13_gram115_left.bind (run row27719Orientation.signs 24 0x42a7a486a263a65386b184b164b1643142315321b490325043b9a386b365b1655263905343b1b0615061532121606310)) = box27719_13_gram116_run0 := by decide +kernel

private theorem box27719_13_gram116_run : box27719_13_gram115_left.bind (run row27719Orientation.signs 24 0x42a7a486a263a65386b184b164b1643142315321b490325043b9a386b365b1655263905343b1b0615061532121606310) = box27719_13_gram116_run0 :=
  box27719_13_gram116_run0_eq

def box27719_13_gram116 : Tree 12 := .close 24 0x42a7a486a263a65386b184b164b1643142315321b490325043b9a386b365b1655263905343b1b0615061532121606310
private theorem box27719_13_gram116_checked : box27719_13_gram116.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram115_left = true :=
  Tree.checkToFrom_close_eq box27719_13_gram116_run (by decide +kernel)

private def box27719_13_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram115_right.bind (run row27719Orientation.signs 26 0x5421542042a7a4865263a653a253506284b164b164515321b49054903250a386b165216552639053b06150614231532121606310))).map Grid.toRows)
private def box27719_13_gram117_run0 : Option (Grid 12) := box27719_13_gram117_run0Rows.map Grid.ofRows
private theorem box27719_13_gram117_run0_eq : (box27719_13_gram115_right.bind (run row27719Orientation.signs 26 0x5421542042a7a4865263a653a253506284b164b164515321b49054903250a386b165216552639053b06150614231532121606310)) = box27719_13_gram117_run0 := by decide +kernel

private theorem box27719_13_gram117_run : box27719_13_gram115_right.bind (run row27719Orientation.signs 26 0x5421542042a7a4865263a653a253506284b164b164515321b49054903250a386b165216552639053b06150614231532121606310) = box27719_13_gram117_run0 :=
  box27719_13_gram117_run0_eq

def box27719_13_gram117 : Tree 12 := .close 26 0x5421542042a7a4865263a653a253506284b164b164515321b49054903250a386b165216552639053b06150614231532121606310
private theorem box27719_13_gram117_checked : box27719_13_gram117.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram115_right = true :=
  Tree.checkToFrom_close_eq box27719_13_gram117_run (by decide +kernel)

def box27719_13_gram115 : Tree 12 := .split 14 0xb3658493526343b164515321216598b3b36552635321216032506310 1 6 (175720693893040) box27719_13_gram116 box27719_13_gram117
private theorem box27719_13_gram115_checked : box27719_13_gram115.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram113_right = true :=
  Tree.checkToFrom_split_eq box27719_13_gram115_run box27719_13_gram115_left_eq box27719_13_gram115_right_eq box27719_13_gram116_checked box27719_13_gram117_checked

def box27719_13_gram113 : Tree 12 := .split 10 0x52633250526354b13210b165b065506121606310 0 6 (197630129977245) box27719_13_gram114 box27719_13_gram115
private theorem box27719_13_gram113_checked : box27719_13_gram113.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram112_left = true :=
  Tree.checkToFrom_split_eq box27719_13_gram113_run box27719_13_gram113_left_eq box27719_13_gram113_right_eq box27719_13_gram114_checked box27719_13_gram115_checked

private def box27719_13_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram112_right.bind (run row27719Orientation.signs 1 0xb165))).map Grid.toRows)
private def box27719_13_gram118_run0 : Option (Grid 12) := box27719_13_gram118_run0Rows.map Grid.ofRows
private theorem box27719_13_gram118_run0_eq : (box27719_13_gram112_right.bind (run row27719Orientation.signs 1 0xb165)) = box27719_13_gram118_run0 := by decide +kernel

private theorem box27719_13_gram118_run : box27719_13_gram112_right.bind (run row27719Orientation.signs 1 0xb165) = box27719_13_gram118_run0 :=
  box27719_13_gram118_run0_eq

private def box27719_13_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram118_run0 0 0 0 6 (197630129977245) false).map Grid.toRows)
private def box27719_13_gram118_left : Option (Grid 12) := box27719_13_gram118_leftRows.map Grid.ofRows
private theorem box27719_13_gram118_left_eq : splitChild? row27719Orientation.signs box27719_13_gram118_run0 0 0 0 6 (197630129977245) false = box27719_13_gram118_left := by decide +kernel

private def box27719_13_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram118_run0 0 0 0 6 (197630129977245) true).map Grid.toRows)
private def box27719_13_gram118_right : Option (Grid 12) := box27719_13_gram118_rightRows.map Grid.ofRows
private theorem box27719_13_gram118_right_eq : splitChild? row27719Orientation.signs box27719_13_gram118_run0 0 0 0 6 (197630129977245) true = box27719_13_gram118_right := by decide +kernel

private def box27719_13_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram118_left.bind (run row27719Orientation.signs 26 0x506240b15321b490549032102165b0655263506253213210216552635321321021658493526398b143b13210b365506121606310))).map Grid.toRows)
private def box27719_13_gram119_run0 : Option (Grid 12) := box27719_13_gram119_run0Rows.map Grid.ofRows
private theorem box27719_13_gram119_run0_eq : (box27719_13_gram118_left.bind (run row27719Orientation.signs 26 0x506240b15321b490549032102165b0655263506253213210216552635321321021658493526398b143b13210b365506121606310)) = box27719_13_gram119_run0 := by decide +kernel

private theorem box27719_13_gram119_run : box27719_13_gram118_left.bind (run row27719Orientation.signs 26 0x506240b15321b490549032102165b0655263506253213210216552635321321021658493526398b143b13210b365506121606310) = box27719_13_gram119_run0 :=
  box27719_13_gram119_run0_eq

private def box27719_13_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram119_run0 0 0 1 6 (197880221854728) false).map Grid.toRows)
private def box27719_13_gram119_left : Option (Grid 12) := box27719_13_gram119_leftRows.map Grid.ofRows
private theorem box27719_13_gram119_left_eq : splitChild? row27719Orientation.signs box27719_13_gram119_run0 0 0 1 6 (197880221854728) false = box27719_13_gram119_left := by decide +kernel

private def box27719_13_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram119_run0 0 0 1 6 (197880221854728) true).map Grid.toRows)
private def box27719_13_gram119_right : Option (Grid 12) := box27719_13_gram119_rightRows.map Grid.ofRows
private theorem box27719_13_gram119_right_eq : splitChild? row27719Orientation.signs box27719_13_gram119_run0 0 0 1 6 (197880221854728) true = box27719_13_gram119_right := by decide +kernel

private def box27719_13_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram119_left.bind (run row27719Orientation.signs 30 0x645154216420542042a7a486a653a25384b164b154b140b164514031b4904350325043b9a386b365b165b0655263905340b1b0615061532121606310))).map Grid.toRows)
private def box27719_13_gram120_run0 : Option (Grid 12) := box27719_13_gram120_run0Rows.map Grid.ofRows
private theorem box27719_13_gram120_run0_eq : (box27719_13_gram119_left.bind (run row27719Orientation.signs 30 0x645154216420542042a7a486a653a25384b164b154b140b164514031b4904350325043b9a386b365b165b0655263905340b1b0615061532121606310)) = box27719_13_gram120_run0 := by decide +kernel

private theorem box27719_13_gram120_run : box27719_13_gram119_left.bind (run row27719Orientation.signs 30 0x645154216420542042a7a486a653a25384b164b154b140b164514031b4904350325043b9a386b365b165b0655263905340b1b0615061532121606310) = box27719_13_gram120_run0 :=
  box27719_13_gram120_run0_eq

def box27719_13_gram120 : Tree 12 := .close 30 0x645154216420542042a7a486a653a25384b164b154b140b164514031b4904350325043b9a386b365b165b0655263905340b1b0615061532121606310
private theorem box27719_13_gram120_checked : box27719_13_gram120.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram119_left = true :=
  Tree.checkToFrom_close_eq box27719_13_gram120_run (by decide +kernel)

private def box27719_13_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram119_right.bind (run row27719Orientation.signs 32 0xb2412150b2405240b420542042a7a486b26586b45263a25340b25062b04284b16451b051534142b0b490b2406420321042a784a6a486b26521655263a2539053a472506284b154b140b164514251b0515341b02195b042b0b4904310b2103210b26521655263a2539053506254b140b1b0515321b02195b0b4903210a386b265b1652165b0655263905350616310))).map Grid.toRows)
private def box27719_13_gram121_run0 : Option (Grid 12) := box27719_13_gram121_run0Rows.map Grid.ofRows
private theorem box27719_13_gram121_run0_eq : (box27719_13_gram119_right.bind (run row27719Orientation.signs 32 0xb2412150b2405240b420542042a7a486b26586b45263a25340b25062b04284b16451b051534142b0b490b2406420321042a784a6a486b26521655263a2539053a472506284b154b140b164514251b0515341b02195b042b0b4904310b2103210b26521655263a2539053506254b140b1b0515321b02195b0b4903210a386b265b1652165b0655263905350616310)) = box27719_13_gram121_run0 := by decide +kernel

private def box27719_13_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram121_run0.bind (run row27719Orientation.signs 32 0xb2412150b2405240b420542042a7a486b26586b45263a25340b25062b04284b16451b051534142b0b490b2406420321042a784a6a486b26521655263a2539053a472506284b154b140b164514251))).map Grid.toRows)
private def box27719_13_gram121_run32 : Option (Grid 12) := box27719_13_gram121_run32Rows.map Grid.ofRows
private theorem box27719_13_gram121_run32_eq : (box27719_13_gram121_run0.bind (run row27719Orientation.signs 32 0xb2412150b2405240b420542042a7a486b26586b45263a25340b25062b04284b16451b051534142b0b490b2406420321042a784a6a486b26521655263a2539053a472506284b154b140b164514251)) = box27719_13_gram121_run32 := by decide +kernel

private def box27719_13_gram121_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram121_run32.bind (run row27719Orientation.signs 7 0xb2412150b2405240b420542042a7))).map Grid.toRows)
private def box27719_13_gram121_run64 : Option (Grid 12) := box27719_13_gram121_run64Rows.map Grid.ofRows
private theorem box27719_13_gram121_run64_eq : (box27719_13_gram121_run32.bind (run row27719Orientation.signs 7 0xb2412150b2405240b420542042a7)) = box27719_13_gram121_run64 := by decide +kernel

private theorem box27719_13_gram121_run : box27719_13_gram119_right.bind (run row27719Orientation.signs 71 0xb2412150b2405240b420542042a7a486b26586b45263a25340b25062b04284b16451b051534142b0b490b2406420321042a784a6a486b26521655263a2539053a472506284b154b140b164514251b0515341b02195b042b0b4904310b2103210b26521655263a2539053506254b140b1b0515321b02195b0b4903210a386b265b1652165b0655263905350616310) = box27719_13_gram121_run64 :=
  run_from_eq row27719Orientation.signs 32 39 0xb2412150b2405240b420542042a7a486b26586b45263a25340b25062b04284b16451b051534142b0b490b2406420321042a784a6a486b26521655263a2539053a472506284b154b140b164514251b0515341b02195b042b0b4904310b2103210b26521655263a2539053506254b140b1b0515321b02195b0b4903210a386b265b1652165b0655263905350616310 box27719_13_gram121_run0_eq (run_from_eq row27719Orientation.signs 32 7 0xb2412150b2405240b420542042a7a486b26586b45263a25340b25062b04284b16451b051534142b0b490b2406420321042a784a6a486b26521655263a2539053a472506284b154b140b164514251 box27719_13_gram121_run32_eq (box27719_13_gram121_run64_eq))

def box27719_13_gram121 : Tree 12 := .close 71 0xb2412150b2405240b420542042a7a486b26586b45263a25340b25062b04284b16451b051534142b0b490b2406420321042a784a6a486b26521655263a2539053a472506284b154b140b164514251b0515341b02195b042b0b4904310b2103210b26521655263a2539053506254b140b1b0515321b02195b0b4903210a386b265b1652165b0655263905350616310
private theorem box27719_13_gram121_checked : box27719_13_gram121.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram119_right = true :=
  Tree.checkToFrom_close_eq box27719_13_gram121_run (by decide +kernel)

def box27719_13_gram119 : Tree 12 := .split 26 0x506240b15321b490549032102165b0655263506253213210216552635321321021658493526398b143b13210b365506121606310 1 6 (197880221854728) box27719_13_gram120 box27719_13_gram121
private theorem box27719_13_gram119_checked : box27719_13_gram119.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram118_left = true :=
  Tree.checkToFrom_split_eq box27719_13_gram119_run box27719_13_gram119_left_eq box27719_13_gram119_right_eq box27719_13_gram120_checked box27719_13_gram121_checked

private def box27719_13_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram118_right.bind (run row27719Orientation.signs 16 0xb0515021b265b06550628493526343b13210b3652165526398b1321021606310))).map Grid.toRows)
private def box27719_13_gram122_run0 : Option (Grid 12) := box27719_13_gram122_run0Rows.map Grid.ofRows
private theorem box27719_13_gram122_run0_eq : (box27719_13_gram118_right.bind (run row27719Orientation.signs 16 0xb0515021b265b06550628493526343b13210b3652165526398b1321021606310)) = box27719_13_gram122_run0 := by decide +kernel

private theorem box27719_13_gram122_run : box27719_13_gram118_right.bind (run row27719Orientation.signs 16 0xb0515021b265b06550628493526343b13210b3652165526398b1321021606310) = box27719_13_gram122_run0 :=
  box27719_13_gram122_run0_eq

private def box27719_13_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram122_run0 0 0 1 6 (197880221854728) false).map Grid.toRows)
private def box27719_13_gram122_left : Option (Grid 12) := box27719_13_gram122_leftRows.map Grid.ofRows
private theorem box27719_13_gram122_left_eq : splitChild? row27719Orientation.signs box27719_13_gram122_run0 0 0 1 6 (197880221854728) false = box27719_13_gram122_left := by decide +kernel

private def box27719_13_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram122_run0 0 0 1 6 (197880221854728) true).map Grid.toRows)
private def box27719_13_gram122_right : Option (Grid 12) := box27719_13_gram122_rightRows.map Grid.ofRows
private theorem box27719_13_gram122_right_eq : splitChild? row27719Orientation.signs box27719_13_gram122_run0 0 0 1 6 (197880221854728) true = box27719_13_gram122_right := by decide +kernel

private def box27719_13_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram122_left.bind (run row27719Orientation.signs 29 0xb42042a7a486b2655263a653a25384b164b164514031532154b0b490321043b9a386b365b1652165b0655263905343b15061b321532121606310))).map Grid.toRows)
private def box27719_13_gram123_run0 : Option (Grid 12) := box27719_13_gram123_run0Rows.map Grid.ofRows
private theorem box27719_13_gram123_run0_eq : (box27719_13_gram122_left.bind (run row27719Orientation.signs 29 0xb42042a7a486b2655263a653a25384b164b164514031532154b0b490321043b9a386b365b1652165b0655263905343b15061b321532121606310)) = box27719_13_gram123_run0 := by decide +kernel

private theorem box27719_13_gram123_run : box27719_13_gram122_left.bind (run row27719Orientation.signs 29 0xb42042a7a486b2655263a653a25384b164b164514031532154b0b490321043b9a386b365b1652165b0655263905343b15061b321532121606310) = box27719_13_gram123_run0 :=
  box27719_13_gram123_run0_eq

def box27719_13_gram123 : Tree 12 := .close 29 0xb42042a7a486b2655263a653a25384b164b164514031532154b0b490321043b9a386b365b1652165b0655263905343b15061b321532121606310
private theorem box27719_13_gram123_checked : box27719_13_gram123.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram122_left = true :=
  Tree.checkToFrom_close_eq box27719_13_gram123_run (by decide +kernel)

private def box27719_13_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram122_right.bind (run row27719Orientation.signs 4 0x6052502152102165))).map Grid.toRows)
private def box27719_13_gram124_run0 : Option (Grid 12) := box27719_13_gram124_run0Rows.map Grid.ofRows
private theorem box27719_13_gram124_run0_eq : (box27719_13_gram122_right.bind (run row27719Orientation.signs 4 0x6052502152102165)) = box27719_13_gram124_run0 := by decide +kernel

private theorem box27719_13_gram124_run : box27719_13_gram122_right.bind (run row27719Orientation.signs 4 0x6052502152102165) = box27719_13_gram124_run0 :=
  box27719_13_gram124_run0_eq

def box27719_13_gram124 : Tree 12 := .close 4 0x6052502152102165
private theorem box27719_13_gram124_checked : box27719_13_gram124.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram122_right = true :=
  Tree.checkToFrom_close_eq box27719_13_gram124_run (by decide +kernel)

def box27719_13_gram122 : Tree 12 := .split 16 0xb0515021b265b06550628493526343b13210b3652165526398b1321021606310 1 6 (197880221854728) box27719_13_gram123 box27719_13_gram124
private theorem box27719_13_gram122_checked : box27719_13_gram122.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram118_right = true :=
  Tree.checkToFrom_split_eq box27719_13_gram122_run box27719_13_gram122_left_eq box27719_13_gram122_right_eq box27719_13_gram123_checked box27719_13_gram124_checked

def box27719_13_gram118 : Tree 12 := .split 1 0xb165 0 6 (197630129977245) box27719_13_gram119 box27719_13_gram122
private theorem box27719_13_gram118_checked : box27719_13_gram118.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram112_right = true :=
  Tree.checkToFrom_split_eq box27719_13_gram118_run box27719_13_gram118_left_eq box27719_13_gram118_right_eq box27719_13_gram119_checked box27719_13_gram122_checked

def box27719_13_gram112 : Tree 12 := .split 3 0x5260a3656310 1 6 (186800457873884) box27719_13_gram113 box27719_13_gram118
private theorem box27719_13_gram112_checked : box27719_13_gram112.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram100_right = true :=
  Tree.checkToFrom_split_eq box27719_13_gram112_run box27719_13_gram112_left_eq box27719_13_gram112_right_eq box27719_13_gram113_checked box27719_13_gram118_checked

def box27719_13_gram100 : Tree 12 := .split 1 0x5061 0 6 (186300274118917) box27719_13_gram101 box27719_13_gram112
theorem box27719_13_gram100_checked : box27719_13_gram100.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram80_right = true :=
  Tree.checkToFrom_split_eq box27719_13_gram100_run box27719_13_gram100_left_eq box27719_13_gram100_right_eq box27719_13_gram101_checked box27719_13_gram112_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
