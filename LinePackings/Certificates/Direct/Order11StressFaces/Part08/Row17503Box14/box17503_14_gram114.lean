module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_14_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram113_left.bind (run row17503Orientation.signs 3 0x4081518384a1))).map Grid.toRows)
private def box17503_14_gram114_run0 : Option (Grid 11) := box17503_14_gram114_run0Rows.map Grid.ofRows
private theorem box17503_14_gram114_run0_eq : (box17503_14_gram113_left.bind (run row17503Orientation.signs 3 0x4081518384a1)) = box17503_14_gram114_run0 := by decide +kernel

private theorem box17503_14_gram114_run : box17503_14_gram113_left.bind (run row17503Orientation.signs 3 0x4081518384a1) = box17503_14_gram114_run0 :=
  box17503_14_gram114_run0_eq

private def box17503_14_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram114_run0 0 0 1 10 (28069434922940) false).map Grid.toRows)
private def box17503_14_gram114_left : Option (Grid 11) := box17503_14_gram114_leftRows.map Grid.ofRows
private theorem box17503_14_gram114_left_eq : splitChild? row17503Orientation.signs box17503_14_gram114_run0 0 0 1 10 (28069434922940) false = box17503_14_gram114_left := by decide +kernel

private def box17503_14_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram114_run0 0 0 1 10 (28069434922940) true).map Grid.toRows)
private def box17503_14_gram114_right : Option (Grid 11) := box17503_14_gram114_rightRows.map Grid.ofRows
private theorem box17503_14_gram114_right_eq : splitChild? row17503Orientation.signs box17503_14_gram114_run0 0 0 1 10 (28069434922940) true = box17503_14_gram114_right := by decide +kernel

private def box17503_14_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram114_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_14_gram115_run0 : Option (Grid 11) := box17503_14_gram115_run0Rows.map Grid.ofRows
private theorem box17503_14_gram115_run0_eq : (box17503_14_gram114_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_14_gram115_run0 := by decide +kernel

private theorem box17503_14_gram115_run : box17503_14_gram114_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_14_gram115_run0 :=
  box17503_14_gram115_run0_eq

private def box17503_14_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram115_run0 0 0 8 10 (-126695877778564) false).map Grid.toRows)
private def box17503_14_gram115_left : Option (Grid 11) := box17503_14_gram115_leftRows.map Grid.ofRows
private theorem box17503_14_gram115_left_eq : splitChild? row17503Orientation.signs box17503_14_gram115_run0 0 0 8 10 (-126695877778564) false = box17503_14_gram115_left := by decide +kernel

private def box17503_14_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram115_run0 0 0 8 10 (-126695877778564) true).map Grid.toRows)
private def box17503_14_gram115_right : Option (Grid 11) := box17503_14_gram115_rightRows.map Grid.ofRows
private theorem box17503_14_gram115_right_eq : splitChild? row17503Orientation.signs box17503_14_gram115_run0 0 0 8 10 (-126695877778564) true = box17503_14_gram115_right := by decide +kernel

private def box17503_14_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram115_left.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28592a182a172a1a9819781a871a251873121a05187a087a2859184718370838173a07387a175a184a182a1803175a851a8a28587a3a381))).map Grid.toRows)
private def box17503_14_gram116_run0 : Option (Grid 11) := box17503_14_gram116_run0Rows.map Grid.ofRows
private theorem box17503_14_gram116_run0_eq : (box17503_14_gram115_left.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28592a182a172a1a9819781a871a251873121a05187a087a2859184718370838173a07387a175a184a182a1803175a851a8a28587a3a381)) = box17503_14_gram116_run0 := by decide +kernel

private def box17503_14_gram116_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram116_run0.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28592a182a172a1a9819781a871a251873121a05187a087a2859184718370838173a07387a175a1))).map Grid.toRows)
private def box17503_14_gram116_run8 : Option (Grid 11) := box17503_14_gram116_run8Rows.map Grid.ofRows
private theorem box17503_14_gram116_run8_eq : (box17503_14_gram116_run0.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28592a182a172a1a9819781a871a251873121a05187a087a2859184718370838173a07387a175a1)) = box17503_14_gram116_run8 := by decide +kernel

private def box17503_14_gram116_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram116_run8.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28592a182a172a1a9819781a871a251873121a05187a087))).map Grid.toRows)
private def box17503_14_gram116_run16 : Option (Grid 11) := box17503_14_gram116_run16Rows.map Grid.ofRows
private theorem box17503_14_gram116_run16_eq : (box17503_14_gram116_run8.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28592a182a172a1a9819781a871a251873121a05187a087)) = box17503_14_gram116_run16 := by decide +kernel

private def box17503_14_gram116_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram116_run16.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28592a182a172a1))).map Grid.toRows)
private def box17503_14_gram116_run24 : Option (Grid 11) := box17503_14_gram116_run24Rows.map Grid.ofRows
private theorem box17503_14_gram116_run24_eq : (box17503_14_gram116_run16.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28592a182a172a1)) = box17503_14_gram116_run24 := by decide +kernel

private theorem box17503_14_gram116_run : box17503_14_gram115_left.bind (run row17503Orientation.signs 32 0x21a72187729682a5a28592a182a172a1a9819781a871a251873121a05187a087a2859184718370838173a07387a175a184a182a1803175a851a8a28587a3a381) = box17503_14_gram116_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x21a72187729682a5a28592a182a172a1a9819781a871a251873121a05187a087a2859184718370838173a07387a175a184a182a1803175a851a8a28587a3a381 box17503_14_gram116_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x21a72187729682a5a28592a182a172a1a9819781a871a251873121a05187a087a2859184718370838173a07387a175a1 box17503_14_gram116_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x21a72187729682a5a28592a182a172a1a9819781a871a251873121a05187a087 box17503_14_gram116_run16_eq (box17503_14_gram116_run24_eq)))

def box17503_14_gram116 : Tree 11 := .close 32 0x21a72187729682a5a28592a182a172a1a9819781a871a251873121a05187a087a2859184718370838173a07387a175a184a182a1803175a851a8a28587a3a381
private theorem box17503_14_gram116_checked : box17503_14_gram116.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram115_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram116_run (by decide +kernel)

private def box17503_14_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram115_right.bind (run row17503Orientation.signs 6 0xa871873171a881a787a3a381))).map Grid.toRows)
private def box17503_14_gram117_run0 : Option (Grid 11) := box17503_14_gram117_run0Rows.map Grid.ofRows
private theorem box17503_14_gram117_run0_eq : (box17503_14_gram115_right.bind (run row17503Orientation.signs 6 0xa871873171a881a787a3a381)) = box17503_14_gram117_run0 := by decide +kernel

private theorem box17503_14_gram117_run : box17503_14_gram115_right.bind (run row17503Orientation.signs 6 0xa871873171a881a787a3a381) = box17503_14_gram117_run0 :=
  box17503_14_gram117_run0_eq

def box17503_14_gram117 : Tree 11 := .close 6 0xa871873171a881a787a3a381
private theorem box17503_14_gram117_checked : box17503_14_gram117.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram115_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram117_run (by decide +kernel)

def box17503_14_gram115 : Tree 11 := .split 1 0xa371 8 10 (-126695877778564) box17503_14_gram116 box17503_14_gram117
private theorem box17503_14_gram115_checked : box17503_14_gram115.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram114_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram115_run box17503_14_gram115_left_eq box17503_14_gram115_right_eq box17503_14_gram116_checked box17503_14_gram117_checked

private def box17503_14_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram114_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_14_gram118_run0 : Option (Grid 11) := box17503_14_gram118_run0Rows.map Grid.ofRows
private theorem box17503_14_gram118_run0_eq : (box17503_14_gram114_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_14_gram118_run0 := by decide +kernel

private theorem box17503_14_gram118_run : box17503_14_gram114_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_14_gram118_run0 :=
  box17503_14_gram118_run0_eq

private def box17503_14_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram118_run0 0 0 8 10 (-126695877778564) false).map Grid.toRows)
private def box17503_14_gram118_left : Option (Grid 11) := box17503_14_gram118_leftRows.map Grid.ofRows
private theorem box17503_14_gram118_left_eq : splitChild? row17503Orientation.signs box17503_14_gram118_run0 0 0 8 10 (-126695877778564) false = box17503_14_gram118_left := by decide +kernel

private def box17503_14_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram118_run0 0 0 8 10 (-126695877778564) true).map Grid.toRows)
private def box17503_14_gram118_right : Option (Grid 11) := box17503_14_gram118_rightRows.map Grid.ofRows
private theorem box17503_14_gram118_right_eq : splitChild? row17503Orientation.signs box17503_14_gram118_run0 0 0 8 10 (-126695877778564) true = box17503_14_gram118_right := by decide +kernel

private def box17503_14_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram118_left.bind (run row17503Orientation.signs 2 0x53a882a5))).map Grid.toRows)
private def box17503_14_gram119_run0 : Option (Grid 11) := box17503_14_gram119_run0Rows.map Grid.ofRows
private theorem box17503_14_gram119_run0_eq : (box17503_14_gram118_left.bind (run row17503Orientation.signs 2 0x53a882a5)) = box17503_14_gram119_run0 := by decide +kernel

private theorem box17503_14_gram119_run : box17503_14_gram118_left.bind (run row17503Orientation.signs 2 0x53a882a5) = box17503_14_gram119_run0 :=
  box17503_14_gram119_run0_eq

private def box17503_14_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram119_run0 0 0 1 8 (128795131357800) false).map Grid.toRows)
private def box17503_14_gram119_left : Option (Grid 11) := box17503_14_gram119_leftRows.map Grid.ofRows
private theorem box17503_14_gram119_left_eq : splitChild? row17503Orientation.signs box17503_14_gram119_run0 0 0 1 8 (128795131357800) false = box17503_14_gram119_left := by decide +kernel

private def box17503_14_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram119_run0 0 0 1 8 (128795131357800) true).map Grid.toRows)
private def box17503_14_gram119_right : Option (Grid 11) := box17503_14_gram119_rightRows.map Grid.ofRows
private theorem box17503_14_gram119_right_eq : splitChild? row17503Orientation.signs box17503_14_gram119_run0 0 0 1 8 (128795131357800) true = box17503_14_gram119_right := by decide +kernel

private def box17503_14_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram119_left.bind (run row17503Orientation.signs 8 0xa08282a1a081a871a071a25187318031215051a850a85187a087758371837083817350a287a1a08187318031))).map Grid.toRows)
private def box17503_14_gram120_run0 : Option (Grid 11) := box17503_14_gram120_run0Rows.map Grid.ofRows
private theorem box17503_14_gram120_run0_eq : (box17503_14_gram119_left.bind (run row17503Orientation.signs 8 0xa08282a1a081a871a071a25187318031215051a850a85187a087758371837083817350a287a1a08187318031)) = box17503_14_gram120_run0 := by decide +kernel

private def box17503_14_gram120_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram120_run0.bind (run row17503Orientation.signs 8 0xa08282a1a081a871a071a25187318031215051a850a85187a0877583))).map Grid.toRows)
private def box17503_14_gram120_run8 : Option (Grid 11) := box17503_14_gram120_run8Rows.map Grid.ofRows
private theorem box17503_14_gram120_run8_eq : (box17503_14_gram120_run0.bind (run row17503Orientation.signs 8 0xa08282a1a081a871a071a25187318031215051a850a85187a0877583)) = box17503_14_gram120_run8 := by decide +kernel

private def box17503_14_gram120_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram120_run8.bind (run row17503Orientation.signs 6 0xa08282a1a081a871a071a251))).map Grid.toRows)
private def box17503_14_gram120_run16 : Option (Grid 11) := box17503_14_gram120_run16Rows.map Grid.ofRows
private theorem box17503_14_gram120_run16_eq : (box17503_14_gram120_run8.bind (run row17503Orientation.signs 6 0xa08282a1a081a871a071a251)) = box17503_14_gram120_run16 := by decide +kernel

private theorem box17503_14_gram120_run : box17503_14_gram119_left.bind (run row17503Orientation.signs 22 0xa08282a1a081a871a071a25187318031215051a850a85187a087758371837083817350a287a1a08187318031) = box17503_14_gram120_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa08282a1a081a871a071a25187318031215051a850a85187a087758371837083817350a287a1a08187318031 box17503_14_gram120_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa08282a1a081a871a071a25187318031215051a850a85187a0877583 box17503_14_gram120_run8_eq (box17503_14_gram120_run16_eq))

def box17503_14_gram120 : Tree 11 := .close 22 0xa08282a1a081a871a071a25187318031215051a850a85187a087758371837083817350a287a1a08187318031
private theorem box17503_14_gram120_checked : box17503_14_gram120.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram119_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram120_run (by decide +kernel)

private def box17503_14_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram119_right.bind (run row17503Orientation.signs 8 0x91a491a2a92121a0a9809276a2857285905282a050879276a28550a275a182a172a19781a2515187a087718387a175a175a851a870a8918487a3518384a1a381a0818031))).map Grid.toRows)
private def box17503_14_gram121_run0 : Option (Grid 11) := box17503_14_gram121_run0Rows.map Grid.ofRows
private theorem box17503_14_gram121_run0_eq : (box17503_14_gram119_right.bind (run row17503Orientation.signs 8 0x91a491a2a92121a0a9809276a2857285905282a050879276a28550a275a182a172a19781a2515187a087718387a175a175a851a870a8918487a3518384a1a381a0818031)) = box17503_14_gram121_run0 := by decide +kernel

private def box17503_14_gram121_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram121_run0.bind (run row17503Orientation.signs 8 0x91a491a2a92121a0a9809276a2857285905282a050879276a28550a275a182a172a19781a2515187a087718387a175a175a851a8))).map Grid.toRows)
private def box17503_14_gram121_run8 : Option (Grid 11) := box17503_14_gram121_run8Rows.map Grid.ofRows
private theorem box17503_14_gram121_run8_eq : (box17503_14_gram121_run0.bind (run row17503Orientation.signs 8 0x91a491a2a92121a0a9809276a2857285905282a050879276a28550a275a182a172a19781a2515187a087718387a175a175a851a8)) = box17503_14_gram121_run8 := by decide +kernel

private def box17503_14_gram121_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram121_run8.bind (run row17503Orientation.signs 8 0x91a491a2a92121a0a9809276a2857285905282a050879276a28550a275a182a172a19781))).map Grid.toRows)
private def box17503_14_gram121_run16 : Option (Grid 11) := box17503_14_gram121_run16Rows.map Grid.ofRows
private theorem box17503_14_gram121_run16_eq : (box17503_14_gram121_run8.bind (run row17503Orientation.signs 8 0x91a491a2a92121a0a9809276a2857285905282a050879276a28550a275a182a172a19781)) = box17503_14_gram121_run16 := by decide +kernel

private def box17503_14_gram121_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram121_run16.bind (run row17503Orientation.signs 8 0x91a491a2a92121a0a9809276a2857285905282a0))).map Grid.toRows)
private def box17503_14_gram121_run24 : Option (Grid 11) := box17503_14_gram121_run24Rows.map Grid.ofRows
private theorem box17503_14_gram121_run24_eq : (box17503_14_gram121_run16.bind (run row17503Orientation.signs 8 0x91a491a2a92121a0a9809276a2857285905282a0)) = box17503_14_gram121_run24 := by decide +kernel

private def box17503_14_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram121_run24.bind (run row17503Orientation.signs 2 0x91a491a2))).map Grid.toRows)
private def box17503_14_gram121_run32 : Option (Grid 11) := box17503_14_gram121_run32Rows.map Grid.ofRows
private theorem box17503_14_gram121_run32_eq : (box17503_14_gram121_run24.bind (run row17503Orientation.signs 2 0x91a491a2)) = box17503_14_gram121_run32 := by decide +kernel

private theorem box17503_14_gram121_run : box17503_14_gram119_right.bind (run row17503Orientation.signs 34 0x91a491a2a92121a0a9809276a2857285905282a050879276a28550a275a182a172a19781a2515187a087718387a175a175a851a870a8918487a3518384a1a381a0818031) = box17503_14_gram121_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x91a491a2a92121a0a9809276a2857285905282a050879276a28550a275a182a172a19781a2515187a087718387a175a175a851a870a8918487a3518384a1a381a0818031 box17503_14_gram121_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x91a491a2a92121a0a9809276a2857285905282a050879276a28550a275a182a172a19781a2515187a087718387a175a175a851a8 box17503_14_gram121_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x91a491a2a92121a0a9809276a2857285905282a050879276a28550a275a182a172a19781 box17503_14_gram121_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x91a491a2a92121a0a9809276a2857285905282a0 box17503_14_gram121_run24_eq (box17503_14_gram121_run32_eq))))

def box17503_14_gram121 : Tree 11 := .close 34 0x91a491a2a92121a0a9809276a2857285905282a050879276a28550a275a182a172a19781a2515187a087718387a175a175a851a870a8918487a3518384a1a381a0818031
private theorem box17503_14_gram121_checked : box17503_14_gram121.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram119_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram121_run (by decide +kernel)

def box17503_14_gram119 : Tree 11 := .split 2 0x53a882a5 1 8 (128795131357800) box17503_14_gram120 box17503_14_gram121
private theorem box17503_14_gram119_checked : box17503_14_gram119.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram118_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram119_run box17503_14_gram119_left_eq box17503_14_gram119_right_eq box17503_14_gram120_checked box17503_14_gram121_checked

private def box17503_14_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram118_right.bind (run row17503Orientation.signs 5 0xa25151a8518353a8a381))).map Grid.toRows)
private def box17503_14_gram122_run0 : Option (Grid 11) := box17503_14_gram122_run0Rows.map Grid.ofRows
private theorem box17503_14_gram122_run0_eq : (box17503_14_gram118_right.bind (run row17503Orientation.signs 5 0xa25151a8518353a8a381)) = box17503_14_gram122_run0 := by decide +kernel

private theorem box17503_14_gram122_run : box17503_14_gram118_right.bind (run row17503Orientation.signs 5 0xa25151a8518353a8a381) = box17503_14_gram122_run0 :=
  box17503_14_gram122_run0_eq

private def box17503_14_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram122_run0 0 0 1 8 (128795131357800) false).map Grid.toRows)
private def box17503_14_gram122_left : Option (Grid 11) := box17503_14_gram122_leftRows.map Grid.ofRows
private theorem box17503_14_gram122_left_eq : splitChild? row17503Orientation.signs box17503_14_gram122_run0 0 0 1 8 (128795131357800) false = box17503_14_gram122_left := by decide +kernel

private def box17503_14_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram122_run0 0 0 1 8 (128795131357800) true).map Grid.toRows)
private def box17503_14_gram122_right : Option (Grid 11) := box17503_14_gram122_rightRows.map Grid.ofRows
private theorem box17503_14_gram122_right_eq : splitChild? row17503Orientation.signs box17503_14_gram122_run0 0 0 1 8 (128795131357800) true = box17503_14_gram122_right := by decide +kernel

private def box17503_14_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram122_left.bind (run row17503Orientation.signs 2 0x87a18731))).map Grid.toRows)
private def box17503_14_gram123_run0 : Option (Grid 11) := box17503_14_gram123_run0Rows.map Grid.ofRows
private theorem box17503_14_gram123_run0_eq : (box17503_14_gram122_left.bind (run row17503Orientation.signs 2 0x87a18731)) = box17503_14_gram123_run0 := by decide +kernel

private theorem box17503_14_gram123_run : box17503_14_gram122_left.bind (run row17503Orientation.signs 2 0x87a18731) = box17503_14_gram123_run0 :=
  box17503_14_gram123_run0_eq

def box17503_14_gram123 : Tree 11 := .close 2 0x87a18731
private theorem box17503_14_gram123_checked : box17503_14_gram123.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram122_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram123_run (by decide +kernel)

private def box17503_14_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram122_right.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a25182a021a0a9805187a087a28571837083817387a175a182a151a8a28587a382a1a3818031))).map Grid.toRows)
private def box17503_14_gram124_run0 : Option (Grid 11) := box17503_14_gram124_run0Rows.map Grid.ofRows
private theorem box17503_14_gram124_run0_eq : (box17503_14_gram122_right.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a25182a021a0a9805187a087a28571837083817387a175a182a151a8a28587a382a1a3818031)) = box17503_14_gram124_run0 := by decide +kernel

private def box17503_14_gram124_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram124_run0.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a25182a021a0a9805187a087a28571837083817387a1))).map Grid.toRows)
private def box17503_14_gram124_run8 : Option (Grid 11) := box17503_14_gram124_run8Rows.map Grid.ofRows
private theorem box17503_14_gram124_run8_eq : (box17503_14_gram124_run0.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a25182a021a0a9805187a087a28571837083817387a1)) = box17503_14_gram124_run8 := by decide +kernel

private def box17503_14_gram124_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram124_run8.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a25182a021a0))).map Grid.toRows)
private def box17503_14_gram124_run16 : Option (Grid 11) := box17503_14_gram124_run16Rows.map Grid.ofRows
private theorem box17503_14_gram124_run16_eq : (box17503_14_gram124_run8.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a25182a021a0)) = box17503_14_gram124_run16 := by decide +kernel

private theorem box17503_14_gram124_run : box17503_14_gram122_right.bind (run row17503Orientation.signs 24 0x7296728575a192a19781a25182a021a0a9805187a087a28571837083817387a175a182a151a8a28587a382a1a3818031) = box17503_14_gram124_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x7296728575a192a19781a25182a021a0a9805187a087a28571837083817387a175a182a151a8a28587a382a1a3818031 box17503_14_gram124_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x7296728575a192a19781a25182a021a0a9805187a087a28571837083817387a1 box17503_14_gram124_run8_eq (box17503_14_gram124_run16_eq))

def box17503_14_gram124 : Tree 11 := .close 24 0x7296728575a192a19781a25182a021a0a9805187a087a28571837083817387a175a182a151a8a28587a382a1a3818031
private theorem box17503_14_gram124_checked : box17503_14_gram124.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram122_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram124_run (by decide +kernel)

def box17503_14_gram122 : Tree 11 := .split 5 0xa25151a8518353a8a381 1 8 (128795131357800) box17503_14_gram123 box17503_14_gram124
private theorem box17503_14_gram122_checked : box17503_14_gram122.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram118_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram122_run box17503_14_gram122_left_eq box17503_14_gram122_right_eq box17503_14_gram123_checked box17503_14_gram124_checked

def box17503_14_gram118 : Tree 11 := .split 1 0xa041 8 10 (-126695877778564) box17503_14_gram119 box17503_14_gram122
private theorem box17503_14_gram118_checked : box17503_14_gram118.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram114_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram118_run box17503_14_gram118_left_eq box17503_14_gram118_right_eq box17503_14_gram119_checked box17503_14_gram122_checked

def box17503_14_gram114 : Tree 11 := .split 3 0x4081518384a1 1 10 (28069434922940) box17503_14_gram115 box17503_14_gram118
theorem box17503_14_gram114_checked : box17503_14_gram114.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram113_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram114_run box17503_14_gram114_left_eq box17503_14_gram114_right_eq box17503_14_gram115_checked box17503_14_gram118_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
