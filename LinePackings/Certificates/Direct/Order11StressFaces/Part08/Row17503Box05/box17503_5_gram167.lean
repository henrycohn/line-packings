module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

/-! # Gram checks for row 17503 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_5_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram166_left.bind (run row17503Orientation.signs 2 0x40314381))).map Grid.toRows)
private def box17503_5_gram167_run0 : Option (Grid 11) := box17503_5_gram167_run0Rows.map Grid.ofRows
private theorem box17503_5_gram167_run0_eq : (box17503_5_gram166_left.bind (run row17503Orientation.signs 2 0x40314381)) = box17503_5_gram167_run0 := by decide +kernel

private theorem box17503_5_gram167_run : box17503_5_gram166_left.bind (run row17503Orientation.signs 2 0x40314381) = box17503_5_gram167_run0 :=
  box17503_5_gram167_run0_eq

private def box17503_5_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram167_run0 0 0 1 10 (69117883029706) false).map Grid.toRows)
private def box17503_5_gram167_left : Option (Grid 11) := box17503_5_gram167_leftRows.map Grid.ofRows
private theorem box17503_5_gram167_left_eq : splitChild? row17503Orientation.signs box17503_5_gram167_run0 0 0 1 10 (69117883029706) false = box17503_5_gram167_left := by decide +kernel

private def box17503_5_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram167_run0 0 0 1 10 (69117883029706) true).map Grid.toRows)
private def box17503_5_gram167_right : Option (Grid 11) := box17503_5_gram167_rightRows.map Grid.ofRows
private theorem box17503_5_gram167_right_eq : splitChild? row17503Orientation.signs box17503_5_gram167_run0 0 0 1 10 (69117883029706) true = box17503_5_gram167_right := by decide +kernel

private def box17503_5_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram167_left.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_5_gram168_run0 : Option (Grid 11) := box17503_5_gram168_run0Rows.map Grid.ofRows
private theorem box17503_5_gram168_run0_eq : (box17503_5_gram167_left.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_5_gram168_run0 := by decide +kernel

private theorem box17503_5_gram168_run : box17503_5_gram167_left.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_5_gram168_run0 :=
  box17503_5_gram168_run0_eq

private def box17503_5_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram168_run0 0 0 8 10 (-120189499548354) false).map Grid.toRows)
private def box17503_5_gram168_left : Option (Grid 11) := box17503_5_gram168_leftRows.map Grid.ofRows
private theorem box17503_5_gram168_left_eq : splitChild? row17503Orientation.signs box17503_5_gram168_run0 0 0 8 10 (-120189499548354) false = box17503_5_gram168_left := by decide +kernel

private def box17503_5_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram168_run0 0 0 8 10 (-120189499548354) true).map Grid.toRows)
private def box17503_5_gram168_right : Option (Grid 11) := box17503_5_gram168_rightRows.map Grid.ofRows
private theorem box17503_5_gram168_right_eq : splitChild? row17503Orientation.signs box17503_5_gram168_run0 0 0 8 10 (-120189499548354) true = box17503_5_gram168_right := by decide +kernel

private def box17503_5_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram168_left.bind (run row17503Orientation.signs 3 0x53a882a5a285))).map Grid.toRows)
private def box17503_5_gram169_run0 : Option (Grid 11) := box17503_5_gram169_run0Rows.map Grid.ofRows
private theorem box17503_5_gram169_run0_eq : (box17503_5_gram168_left.bind (run row17503Orientation.signs 3 0x53a882a5a285)) = box17503_5_gram169_run0 := by decide +kernel

private theorem box17503_5_gram169_run : box17503_5_gram168_left.bind (run row17503Orientation.signs 3 0x53a882a5a285) = box17503_5_gram169_run0 :=
  box17503_5_gram169_run0_eq

private def box17503_5_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram169_run0 0 0 1 8 (122614586246532) false).map Grid.toRows)
private def box17503_5_gram169_left : Option (Grid 11) := box17503_5_gram169_leftRows.map Grid.ofRows
private theorem box17503_5_gram169_left_eq : splitChild? row17503Orientation.signs box17503_5_gram169_run0 0 0 1 8 (122614586246532) false = box17503_5_gram169_left := by decide +kernel

private def box17503_5_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram169_run0 0 0 1 8 (122614586246532) true).map Grid.toRows)
private def box17503_5_gram169_right : Option (Grid 11) := box17503_5_gram169_rightRows.map Grid.ofRows
private theorem box17503_5_gram169_right_eq : splitChild? row17503Orientation.signs box17503_5_gram169_run0 0 0 1 8 (122614586246532) true = box17503_5_gram169_right := by decide +kernel

private def box17503_5_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram169_left.bind (run row17503Orientation.signs 8 0xa280a087a285a085708350a287a182a1a0818031))).map Grid.toRows)
private def box17503_5_gram170_run0 : Option (Grid 11) := box17503_5_gram170_run0Rows.map Grid.ofRows
private theorem box17503_5_gram170_run0_eq : (box17503_5_gram169_left.bind (run row17503Orientation.signs 8 0xa280a087a285a085708350a287a182a1a0818031)) = box17503_5_gram170_run0 := by decide +kernel

private def box17503_5_gram170_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram170_run0.bind (run row17503Orientation.signs 2 0xa280a087))).map Grid.toRows)
private def box17503_5_gram170_run8 : Option (Grid 11) := box17503_5_gram170_run8Rows.map Grid.ofRows
private theorem box17503_5_gram170_run8_eq : (box17503_5_gram170_run0.bind (run row17503Orientation.signs 2 0xa280a087)) = box17503_5_gram170_run8 := by decide +kernel

private theorem box17503_5_gram170_run : box17503_5_gram169_left.bind (run row17503Orientation.signs 10 0xa280a087a285a085708350a287a182a1a0818031) = box17503_5_gram170_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa280a087a285a085708350a287a182a1a0818031 box17503_5_gram170_run0_eq (box17503_5_gram170_run8_eq)

def box17503_5_gram170 : Tree 11 := .close 10 0xa280a087a285a085708350a287a182a1a0818031
private theorem box17503_5_gram170_checked : box17503_5_gram170.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram169_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram170_run (by decide +kernel)

private def box17503_5_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram169_right.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a25182a021a021a951879276a2859184a97475a174a182a172a197817481a25184a051a85187a0877183708387a175a1408175a8918487a3518384a1a381a0818031))).map Grid.toRows)
private def box17503_5_gram171_run0 : Option (Grid 11) := box17503_5_gram171_run0Rows.map Grid.ofRows
private theorem box17503_5_gram171_run0_eq : (box17503_5_gram169_right.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a25182a021a021a951879276a2859184a97475a174a182a172a197817481a25184a051a85187a0877183708387a175a1408175a8918487a3518384a1a381a0818031)) = box17503_5_gram171_run0 := by decide +kernel

private def box17503_5_gram171_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram171_run0.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a25182a021a021a951879276a2859184a97475a174a182a172a197817481a25184a051a85187a0877183708387a175a14081))).map Grid.toRows)
private def box17503_5_gram171_run8 : Option (Grid 11) := box17503_5_gram171_run8Rows.map Grid.ofRows
private theorem box17503_5_gram171_run8_eq : (box17503_5_gram171_run0.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a25182a021a021a951879276a2859184a97475a174a182a172a197817481a25184a051a85187a0877183708387a175a14081)) = box17503_5_gram171_run8 := by decide +kernel

private def box17503_5_gram171_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram171_run8.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a25182a021a021a951879276a2859184a97475a174a182a172a197817481a25184a0))).map Grid.toRows)
private def box17503_5_gram171_run16 : Option (Grid 11) := box17503_5_gram171_run16Rows.map Grid.ofRows
private theorem box17503_5_gram171_run16_eq : (box17503_5_gram171_run8.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a25182a021a021a951879276a2859184a97475a174a182a172a197817481a25184a0)) = box17503_5_gram171_run16 := by decide +kernel

private def box17503_5_gram171_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram171_run16.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a25182a021a021a951879276a2859184a974))).map Grid.toRows)
private def box17503_5_gram171_run24 : Option (Grid 11) := box17503_5_gram171_run24Rows.map Grid.ofRows
private theorem box17503_5_gram171_run24_eq : (box17503_5_gram171_run16.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a25182a021a021a951879276a2859184a974)) = box17503_5_gram171_run24 := by decide +kernel

private def box17503_5_gram171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram171_run24.bind (run row17503Orientation.signs 6 0x7296728575a192a19781a251))).map Grid.toRows)
private def box17503_5_gram171_run32 : Option (Grid 11) := box17503_5_gram171_run32Rows.map Grid.ofRows
private theorem box17503_5_gram171_run32_eq : (box17503_5_gram171_run24.bind (run row17503Orientation.signs 6 0x7296728575a192a19781a251)) = box17503_5_gram171_run32 := by decide +kernel

private theorem box17503_5_gram171_run : box17503_5_gram169_right.bind (run row17503Orientation.signs 38 0x7296728575a192a19781a25182a021a021a951879276a2859184a97475a174a182a172a197817481a25184a051a85187a0877183708387a175a1408175a8918487a3518384a1a381a0818031) = box17503_5_gram171_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x7296728575a192a19781a25182a021a021a951879276a2859184a97475a174a182a172a197817481a25184a051a85187a0877183708387a175a1408175a8918487a3518384a1a381a0818031 box17503_5_gram171_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x7296728575a192a19781a25182a021a021a951879276a2859184a97475a174a182a172a197817481a25184a051a85187a0877183708387a175a14081 box17503_5_gram171_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x7296728575a192a19781a25182a021a021a951879276a2859184a97475a174a182a172a197817481a25184a0 box17503_5_gram171_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x7296728575a192a19781a25182a021a021a951879276a2859184a974 box17503_5_gram171_run24_eq (box17503_5_gram171_run32_eq))))

def box17503_5_gram171 : Tree 11 := .close 38 0x7296728575a192a19781a25182a021a021a951879276a2859184a97475a174a182a172a197817481a25184a051a85187a0877183708387a175a1408175a8918487a3518384a1a381a0818031
private theorem box17503_5_gram171_checked : box17503_5_gram171.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram169_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram171_run (by decide +kernel)

def box17503_5_gram169 : Tree 11 := .split 3 0x53a882a5a285 1 8 (122614586246532) box17503_5_gram170 box17503_5_gram171
private theorem box17503_5_gram169_checked : box17503_5_gram169.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram168_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram169_run box17503_5_gram169_left_eq box17503_5_gram169_right_eq box17503_5_gram170_checked box17503_5_gram171_checked

private def box17503_5_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram168_right.bind (run row17503Orientation.signs 8 0xa28582a1a28582a1a25151a8518353a8a381))).map Grid.toRows)
private def box17503_5_gram172_run0 : Option (Grid 11) := box17503_5_gram172_run0Rows.map Grid.ofRows
private theorem box17503_5_gram172_run0_eq : (box17503_5_gram168_right.bind (run row17503Orientation.signs 8 0xa28582a1a28582a1a25151a8518353a8a381)) = box17503_5_gram172_run0 := by decide +kernel

private def box17503_5_gram172_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram172_run0.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_5_gram172_run8 : Option (Grid 11) := box17503_5_gram172_run8Rows.map Grid.ofRows
private theorem box17503_5_gram172_run8_eq : (box17503_5_gram172_run0.bind (run row17503Orientation.signs 1 0xa285)) = box17503_5_gram172_run8 := by decide +kernel

private theorem box17503_5_gram172_run : box17503_5_gram168_right.bind (run row17503Orientation.signs 9 0xa28582a1a28582a1a25151a8518353a8a381) = box17503_5_gram172_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa28582a1a28582a1a25151a8518353a8a381 box17503_5_gram172_run0_eq (box17503_5_gram172_run8_eq)

private def box17503_5_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram172_run8 0 0 1 8 (122614586246532) false).map Grid.toRows)
private def box17503_5_gram172_left : Option (Grid 11) := box17503_5_gram172_leftRows.map Grid.ofRows
private theorem box17503_5_gram172_left_eq : splitChild? row17503Orientation.signs box17503_5_gram172_run8 0 0 1 8 (122614586246532) false = box17503_5_gram172_left := by decide +kernel

private def box17503_5_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram172_run8 0 0 1 8 (122614586246532) true).map Grid.toRows)
private def box17503_5_gram172_right : Option (Grid 11) := box17503_5_gram172_rightRows.map Grid.ofRows
private theorem box17503_5_gram172_right_eq : splitChild? row17503Orientation.signs box17503_5_gram172_run8 0 0 1 8 (122614586246532) true = box17503_5_gram172_right := by decide +kernel

private def box17503_5_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram172_left.bind (run row17503Orientation.signs 3 0xa87387a18731))).map Grid.toRows)
private def box17503_5_gram173_run0 : Option (Grid 11) := box17503_5_gram173_run0Rows.map Grid.ofRows
private theorem box17503_5_gram173_run0_eq : (box17503_5_gram172_left.bind (run row17503Orientation.signs 3 0xa87387a18731)) = box17503_5_gram173_run0 := by decide +kernel

private theorem box17503_5_gram173_run : box17503_5_gram172_left.bind (run row17503Orientation.signs 3 0xa87387a18731) = box17503_5_gram173_run0 :=
  box17503_5_gram173_run0_eq

def box17503_5_gram173 : Tree 11 := .close 3 0xa87387a18731
private theorem box17503_5_gram173_checked : box17503_5_gram173.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram172_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram173_run (by decide +kernel)

private def box17503_5_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram172_right.bind (run row17503Orientation.signs 8 0xa94292a142a1a251a92142a021a0a9805187a08742969276a285728597a47083817387a175a174a174819041873182a071a851a8a28587a382a1a381a0818031))).map Grid.toRows)
private def box17503_5_gram174_run0 : Option (Grid 11) := box17503_5_gram174_run0Rows.map Grid.ofRows
private theorem box17503_5_gram174_run0_eq : (box17503_5_gram172_right.bind (run row17503Orientation.signs 8 0xa94292a142a1a251a92142a021a0a9805187a08742969276a285728597a47083817387a175a174a174819041873182a071a851a8a28587a382a1a381a0818031)) = box17503_5_gram174_run0 := by decide +kernel

private def box17503_5_gram174_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram174_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a251a92142a021a0a9805187a08742969276a285728597a47083817387a175a174a174819041873182a0))).map Grid.toRows)
private def box17503_5_gram174_run8 : Option (Grid 11) := box17503_5_gram174_run8Rows.map Grid.ofRows
private theorem box17503_5_gram174_run8_eq : (box17503_5_gram174_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a251a92142a021a0a9805187a08742969276a285728597a47083817387a175a174a174819041873182a0)) = box17503_5_gram174_run8 := by decide +kernel

private def box17503_5_gram174_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram174_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a251a92142a021a0a9805187a08742969276a285728597a47083))).map Grid.toRows)
private def box17503_5_gram174_run16 : Option (Grid 11) := box17503_5_gram174_run16Rows.map Grid.ofRows
private theorem box17503_5_gram174_run16_eq : (box17503_5_gram174_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a251a92142a021a0a9805187a08742969276a285728597a47083)) = box17503_5_gram174_run16 := by decide +kernel

private def box17503_5_gram174_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram174_run16.bind (run row17503Orientation.signs 8 0xa94292a142a1a251a92142a021a0a980))).map Grid.toRows)
private def box17503_5_gram174_run24 : Option (Grid 11) := box17503_5_gram174_run24Rows.map Grid.ofRows
private theorem box17503_5_gram174_run24_eq : (box17503_5_gram174_run16.bind (run row17503Orientation.signs 8 0xa94292a142a1a251a92142a021a0a980)) = box17503_5_gram174_run24 := by decide +kernel

private theorem box17503_5_gram174_run : box17503_5_gram172_right.bind (run row17503Orientation.signs 32 0xa94292a142a1a251a92142a021a0a9805187a08742969276a285728597a47083817387a175a174a174819041873182a071a851a8a28587a382a1a381a0818031) = box17503_5_gram174_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa94292a142a1a251a92142a021a0a9805187a08742969276a285728597a47083817387a175a174a174819041873182a071a851a8a28587a382a1a381a0818031 box17503_5_gram174_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa94292a142a1a251a92142a021a0a9805187a08742969276a285728597a47083817387a175a174a174819041873182a0 box17503_5_gram174_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa94292a142a1a251a92142a021a0a9805187a08742969276a285728597a47083 box17503_5_gram174_run16_eq (box17503_5_gram174_run24_eq)))

def box17503_5_gram174 : Tree 11 := .close 32 0xa94292a142a1a251a92142a021a0a9805187a08742969276a285728597a47083817387a175a174a174819041873182a071a851a8a28587a382a1a381a0818031
private theorem box17503_5_gram174_checked : box17503_5_gram174.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram172_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram174_run (by decide +kernel)

def box17503_5_gram172 : Tree 11 := .split 9 0xa28582a1a28582a1a25151a8518353a8a381 1 8 (122614586246532) box17503_5_gram173 box17503_5_gram174
private theorem box17503_5_gram172_checked : box17503_5_gram172.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram168_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram172_run box17503_5_gram172_left_eq box17503_5_gram172_right_eq box17503_5_gram173_checked box17503_5_gram174_checked

def box17503_5_gram168 : Tree 11 := .split 3 0xa041408184a1 8 10 (-120189499548354) box17503_5_gram169 box17503_5_gram172
private theorem box17503_5_gram168_checked : box17503_5_gram168.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram167_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram168_run box17503_5_gram168_left_eq box17503_5_gram168_right_eq box17503_5_gram169_checked box17503_5_gram172_checked

private def box17503_5_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram167_right.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_5_gram175_run0 : Option (Grid 11) := box17503_5_gram175_run0Rows.map Grid.ofRows
private theorem box17503_5_gram175_run0_eq : (box17503_5_gram167_right.bind (run row17503Orientation.signs 1 0xa371)) = box17503_5_gram175_run0 := by decide +kernel

private theorem box17503_5_gram175_run : box17503_5_gram167_right.bind (run row17503Orientation.signs 1 0xa371) = box17503_5_gram175_run0 :=
  box17503_5_gram175_run0_eq

private def box17503_5_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram175_run0 0 0 8 10 (-120189499548354) false).map Grid.toRows)
private def box17503_5_gram175_left : Option (Grid 11) := box17503_5_gram175_leftRows.map Grid.ofRows
private theorem box17503_5_gram175_left_eq : splitChild? row17503Orientation.signs box17503_5_gram175_run0 0 0 8 10 (-120189499548354) false = box17503_5_gram175_left := by decide +kernel

private def box17503_5_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram175_run0 0 0 8 10 (-120189499548354) true).map Grid.toRows)
private def box17503_5_gram175_right : Option (Grid 11) := box17503_5_gram175_rightRows.map Grid.ofRows
private theorem box17503_5_gram175_right_eq : splitChild? row17503Orientation.signs box17503_5_gram175_run0 0 0 8 10 (-120189499548354) true = box17503_5_gram175_right := by decide +kernel

private def box17503_5_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram175_left.bind (run row17503Orientation.signs 3 0x75a853a882a5))).map Grid.toRows)
private def box17503_5_gram176_run0 : Option (Grid 11) := box17503_5_gram176_run0Rows.map Grid.ofRows
private theorem box17503_5_gram176_run0_eq : (box17503_5_gram175_left.bind (run row17503Orientation.signs 3 0x75a853a882a5)) = box17503_5_gram176_run0 := by decide +kernel

private theorem box17503_5_gram176_run : box17503_5_gram175_left.bind (run row17503Orientation.signs 3 0x75a853a882a5) = box17503_5_gram176_run0 :=
  box17503_5_gram176_run0_eq

private def box17503_5_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram176_run0 0 0 1 8 (122614586246532) false).map Grid.toRows)
private def box17503_5_gram176_left : Option (Grid 11) := box17503_5_gram176_leftRows.map Grid.ofRows
private theorem box17503_5_gram176_left_eq : splitChild? row17503Orientation.signs box17503_5_gram176_run0 0 0 1 8 (122614586246532) false = box17503_5_gram176_left := by decide +kernel

private def box17503_5_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram176_run0 0 0 1 8 (122614586246532) true).map Grid.toRows)
private def box17503_5_gram176_right : Option (Grid 11) := box17503_5_gram176_rightRows.map Grid.ofRows
private theorem box17503_5_gram176_right_eq : splitChild? row17503Orientation.signs box17503_5_gram176_run0 0 0 1 8 (122614586246532) true = box17503_5_gram176_right := by decide +kernel

private def box17503_5_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram176_left.bind (run row17503Orientation.signs 8 0x976297a192a1a2817281a921218082702130321021a99276a2859184a97474a182a19781a2517251703184a075a85187a087718387a175a171a474a174309184438184a070a8a073408184a070a8a08175a851a887a35183a08384a1a38187318031))).map Grid.toRows)
private def box17503_5_gram177_run0 : Option (Grid 11) := box17503_5_gram177_run0Rows.map Grid.ofRows
private theorem box17503_5_gram177_run0_eq : (box17503_5_gram176_left.bind (run row17503Orientation.signs 8 0x976297a192a1a2817281a921218082702130321021a99276a2859184a97474a182a19781a2517251703184a075a85187a087718387a175a171a474a174309184438184a070a8a073408184a070a8a08175a851a887a35183a08384a1a38187318031)) = box17503_5_gram177_run0 := by decide +kernel

private def box17503_5_gram177_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram177_run0.bind (run row17503Orientation.signs 8 0x976297a192a1a2817281a921218082702130321021a99276a2859184a97474a182a19781a2517251703184a075a85187a087718387a175a171a474a174309184438184a070a8a073408184a070a8a08175a8))).map Grid.toRows)
private def box17503_5_gram177_run8 : Option (Grid 11) := box17503_5_gram177_run8Rows.map Grid.ofRows
private theorem box17503_5_gram177_run8_eq : (box17503_5_gram177_run0.bind (run row17503Orientation.signs 8 0x976297a192a1a2817281a921218082702130321021a99276a2859184a97474a182a19781a2517251703184a075a85187a087718387a175a171a474a174309184438184a070a8a073408184a070a8a08175a8)) = box17503_5_gram177_run8 := by decide +kernel

private def box17503_5_gram177_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram177_run8.bind (run row17503Orientation.signs 8 0x976297a192a1a2817281a921218082702130321021a99276a2859184a97474a182a19781a2517251703184a075a85187a087718387a175a171a474a1743091844381))).map Grid.toRows)
private def box17503_5_gram177_run16 : Option (Grid 11) := box17503_5_gram177_run16Rows.map Grid.ofRows
private theorem box17503_5_gram177_run16_eq : (box17503_5_gram177_run8.bind (run row17503Orientation.signs 8 0x976297a192a1a2817281a921218082702130321021a99276a2859184a97474a182a19781a2517251703184a075a85187a087718387a175a171a474a1743091844381)) = box17503_5_gram177_run16 := by decide +kernel

private def box17503_5_gram177_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram177_run16.bind (run row17503Orientation.signs 8 0x976297a192a1a2817281a921218082702130321021a99276a2859184a97474a182a19781a2517251703184a075a85187a087))).map Grid.toRows)
private def box17503_5_gram177_run24 : Option (Grid 11) := box17503_5_gram177_run24Rows.map Grid.ofRows
private theorem box17503_5_gram177_run24_eq : (box17503_5_gram177_run16.bind (run row17503Orientation.signs 8 0x976297a192a1a2817281a921218082702130321021a99276a2859184a97474a182a19781a2517251703184a075a85187a087)) = box17503_5_gram177_run24 := by decide +kernel

private def box17503_5_gram177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram177_run24.bind (run row17503Orientation.signs 8 0x976297a192a1a2817281a921218082702130321021a99276a2859184a97474a182a1))).map Grid.toRows)
private def box17503_5_gram177_run32 : Option (Grid 11) := box17503_5_gram177_run32Rows.map Grid.ofRows
private theorem box17503_5_gram177_run32_eq : (box17503_5_gram177_run24.bind (run row17503Orientation.signs 8 0x976297a192a1a2817281a921218082702130321021a99276a2859184a97474a182a1)) = box17503_5_gram177_run32 := by decide +kernel

private def box17503_5_gram177_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram177_run32.bind (run row17503Orientation.signs 8 0x976297a192a1a2817281a921218082702130))).map Grid.toRows)
private def box17503_5_gram177_run40 : Option (Grid 11) := box17503_5_gram177_run40Rows.map Grid.ofRows
private theorem box17503_5_gram177_run40_eq : (box17503_5_gram177_run32.bind (run row17503Orientation.signs 8 0x976297a192a1a2817281a921218082702130)) = box17503_5_gram177_run40 := by decide +kernel

private def box17503_5_gram177_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram177_run40.bind (run row17503Orientation.signs 1 0x9762))).map Grid.toRows)
private def box17503_5_gram177_run48 : Option (Grid 11) := box17503_5_gram177_run48Rows.map Grid.ofRows
private theorem box17503_5_gram177_run48_eq : (box17503_5_gram177_run40.bind (run row17503Orientation.signs 1 0x9762)) = box17503_5_gram177_run48 := by decide +kernel

private theorem box17503_5_gram177_run : box17503_5_gram176_left.bind (run row17503Orientation.signs 49 0x976297a192a1a2817281a921218082702130321021a99276a2859184a97474a182a19781a2517251703184a075a85187a087718387a175a171a474a174309184438184a070a8a073408184a070a8a08175a851a887a35183a08384a1a38187318031) = box17503_5_gram177_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x976297a192a1a2817281a921218082702130321021a99276a2859184a97474a182a19781a2517251703184a075a85187a087718387a175a171a474a174309184438184a070a8a073408184a070a8a08175a851a887a35183a08384a1a38187318031 box17503_5_gram177_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x976297a192a1a2817281a921218082702130321021a99276a2859184a97474a182a19781a2517251703184a075a85187a087718387a175a171a474a174309184438184a070a8a073408184a070a8a08175a8 box17503_5_gram177_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x976297a192a1a2817281a921218082702130321021a99276a2859184a97474a182a19781a2517251703184a075a85187a087718387a175a171a474a1743091844381 box17503_5_gram177_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x976297a192a1a2817281a921218082702130321021a99276a2859184a97474a182a19781a2517251703184a075a85187a087 box17503_5_gram177_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x976297a192a1a2817281a921218082702130321021a99276a2859184a97474a182a1 box17503_5_gram177_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x976297a192a1a2817281a921218082702130 box17503_5_gram177_run40_eq (box17503_5_gram177_run48_eq))))))

def box17503_5_gram177 : Tree 11 := .close 49 0x976297a192a1a2817281a921218082702130321021a99276a2859184a97474a182a19781a2517251703184a075a85187a087718387a175a171a474a174309184438184a070a8a073408184a070a8a08175a851a887a35183a08384a1a38187318031
private theorem box17503_5_gram177_checked : box17503_5_gram177.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram176_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram177_run (by decide +kernel)

private def box17503_5_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram176_right.bind (run row17503Orientation.signs 4 0xa041408184a18031))).map Grid.toRows)
private def box17503_5_gram178_run0 : Option (Grid 11) := box17503_5_gram178_run0Rows.map Grid.ofRows
private theorem box17503_5_gram178_run0_eq : (box17503_5_gram176_right.bind (run row17503Orientation.signs 4 0xa041408184a18031)) = box17503_5_gram178_run0 := by decide +kernel

private theorem box17503_5_gram178_run : box17503_5_gram176_right.bind (run row17503Orientation.signs 4 0xa041408184a18031) = box17503_5_gram178_run0 :=
  box17503_5_gram178_run0_eq

private def box17503_5_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram178_run0 0 0 1 10 (81885787159368) false).map Grid.toRows)
private def box17503_5_gram178_left : Option (Grid 11) := box17503_5_gram178_leftRows.map Grid.ofRows
private theorem box17503_5_gram178_left_eq : splitChild? row17503Orientation.signs box17503_5_gram178_run0 0 0 1 10 (81885787159368) false = box17503_5_gram178_left := by decide +kernel

private def box17503_5_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram178_run0 0 0 1 10 (81885787159368) true).map Grid.toRows)
private def box17503_5_gram178_right : Option (Grid 11) := box17503_5_gram178_rightRows.map Grid.ofRows
private theorem box17503_5_gram178_right_eq : splitChild? row17503Orientation.signs box17503_5_gram178_run0 0 0 1 10 (81885787159368) true = box17503_5_gram178_right := by decide +kernel

private def box17503_5_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram178_left.bind (run row17503Orientation.signs 8 0x21a921a772969276a285728592434392934275a192a142a1a251425182a02130321021a9429851879276a97475a154a182a197819381a25172515187918475a174a184a051a8518771a487a175a174a174814381408184a0512051a850a887a384a140a1a381a081))).map Grid.toRows)
private def box17503_5_gram179_run0 : Option (Grid 11) := box17503_5_gram179_run0Rows.map Grid.ofRows
private theorem box17503_5_gram179_run0_eq : (box17503_5_gram178_left.bind (run row17503Orientation.signs 8 0x21a921a772969276a285728592434392934275a192a142a1a251425182a02130321021a9429851879276a97475a154a182a197819381a25172515187918475a174a184a051a8518771a487a175a174a174814381408184a0512051a850a887a384a140a1a381a081)) = box17503_5_gram179_run0 := by decide +kernel

private def box17503_5_gram179_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram179_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a285728592434392934275a192a142a1a251425182a02130321021a9429851879276a97475a154a182a197819381a25172515187918475a174a184a051a8518771a487a175a174a174814381408184a0))).map Grid.toRows)
private def box17503_5_gram179_run8 : Option (Grid 11) := box17503_5_gram179_run8Rows.map Grid.ofRows
private theorem box17503_5_gram179_run8_eq : (box17503_5_gram179_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a285728592434392934275a192a142a1a251425182a02130321021a9429851879276a97475a154a182a197819381a25172515187918475a174a184a051a8518771a487a175a174a174814381408184a0)) = box17503_5_gram179_run8 := by decide +kernel

private def box17503_5_gram179_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram179_run8.bind (run row17503Orientation.signs 8 0x21a921a772969276a285728592434392934275a192a142a1a251425182a02130321021a9429851879276a97475a154a182a197819381a25172515187918475a174a184a051a85187))).map Grid.toRows)
private def box17503_5_gram179_run16 : Option (Grid 11) := box17503_5_gram179_run16Rows.map Grid.ofRows
private theorem box17503_5_gram179_run16_eq : (box17503_5_gram179_run8.bind (run row17503Orientation.signs 8 0x21a921a772969276a285728592434392934275a192a142a1a251425182a02130321021a9429851879276a97475a154a182a197819381a25172515187918475a174a184a051a85187)) = box17503_5_gram179_run16 := by decide +kernel

private def box17503_5_gram179_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram179_run16.bind (run row17503Orientation.signs 8 0x21a921a772969276a285728592434392934275a192a142a1a251425182a02130321021a9429851879276a97475a154a182a197819381a251))).map Grid.toRows)
private def box17503_5_gram179_run24 : Option (Grid 11) := box17503_5_gram179_run24Rows.map Grid.ofRows
private theorem box17503_5_gram179_run24_eq : (box17503_5_gram179_run16.bind (run row17503Orientation.signs 8 0x21a921a772969276a285728592434392934275a192a142a1a251425182a02130321021a9429851879276a97475a154a182a197819381a251)) = box17503_5_gram179_run24 := by decide +kernel

private def box17503_5_gram179_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram179_run24.bind (run row17503Orientation.signs 8 0x21a921a772969276a285728592434392934275a192a142a1a251425182a02130321021a942985187))).map Grid.toRows)
private def box17503_5_gram179_run32 : Option (Grid 11) := box17503_5_gram179_run32Rows.map Grid.ofRows
private theorem box17503_5_gram179_run32_eq : (box17503_5_gram179_run24.bind (run row17503Orientation.signs 8 0x21a921a772969276a285728592434392934275a192a142a1a251425182a02130321021a942985187)) = box17503_5_gram179_run32 := by decide +kernel

private def box17503_5_gram179_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram179_run32.bind (run row17503Orientation.signs 8 0x21a921a772969276a285728592434392934275a192a142a1))).map Grid.toRows)
private def box17503_5_gram179_run40 : Option (Grid 11) := box17503_5_gram179_run40Rows.map Grid.ofRows
private theorem box17503_5_gram179_run40_eq : (box17503_5_gram179_run32.bind (run row17503Orientation.signs 8 0x21a921a772969276a285728592434392934275a192a142a1)) = box17503_5_gram179_run40 := by decide +kernel

private def box17503_5_gram179_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram179_run40.bind (run row17503Orientation.signs 4 0x21a921a772969276))).map Grid.toRows)
private def box17503_5_gram179_run48 : Option (Grid 11) := box17503_5_gram179_run48Rows.map Grid.ofRows
private theorem box17503_5_gram179_run48_eq : (box17503_5_gram179_run40.bind (run row17503Orientation.signs 4 0x21a921a772969276)) = box17503_5_gram179_run48 := by decide +kernel

private theorem box17503_5_gram179_run : box17503_5_gram178_left.bind (run row17503Orientation.signs 52 0x21a921a772969276a285728592434392934275a192a142a1a251425182a02130321021a9429851879276a97475a154a182a197819381a25172515187918475a174a184a051a8518771a487a175a174a174814381408184a0512051a850a887a384a140a1a381a081) = box17503_5_gram179_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x21a921a772969276a285728592434392934275a192a142a1a251425182a02130321021a9429851879276a97475a154a182a197819381a25172515187918475a174a184a051a8518771a487a175a174a174814381408184a0512051a850a887a384a140a1a381a081 box17503_5_gram179_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x21a921a772969276a285728592434392934275a192a142a1a251425182a02130321021a9429851879276a97475a154a182a197819381a25172515187918475a174a184a051a8518771a487a175a174a174814381408184a0 box17503_5_gram179_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x21a921a772969276a285728592434392934275a192a142a1a251425182a02130321021a9429851879276a97475a154a182a197819381a25172515187918475a174a184a051a85187 box17503_5_gram179_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x21a921a772969276a285728592434392934275a192a142a1a251425182a02130321021a9429851879276a97475a154a182a197819381a251 box17503_5_gram179_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x21a921a772969276a285728592434392934275a192a142a1a251425182a02130321021a942985187 box17503_5_gram179_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x21a921a772969276a285728592434392934275a192a142a1 box17503_5_gram179_run40_eq (box17503_5_gram179_run48_eq))))))

def box17503_5_gram179 : Tree 11 := .close 52 0x21a921a772969276a285728592434392934275a192a142a1a251425182a02130321021a9429851879276a97475a154a182a197819381a25172515187918475a174a184a051a8518771a487a175a174a174814381408184a0512051a850a887a384a140a1a381a081
private theorem box17503_5_gram179_checked : box17503_5_gram179.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram178_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram179_run (by decide +kernel)

private def box17503_5_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram178_right.bind (run row17503Orientation.signs 2 0x51a4a371))).map Grid.toRows)
private def box17503_5_gram180_run0 : Option (Grid 11) := box17503_5_gram180_run0Rows.map Grid.ofRows
private theorem box17503_5_gram180_run0_eq : (box17503_5_gram178_right.bind (run row17503Orientation.signs 2 0x51a4a371)) = box17503_5_gram180_run0 := by decide +kernel

private theorem box17503_5_gram180_run : box17503_5_gram178_right.bind (run row17503Orientation.signs 2 0x51a4a371) = box17503_5_gram180_run0 :=
  box17503_5_gram180_run0_eq

private def box17503_5_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram180_run0 0 0 8 10 (-132957403678016) false).map Grid.toRows)
private def box17503_5_gram180_left : Option (Grid 11) := box17503_5_gram180_leftRows.map Grid.ofRows
private theorem box17503_5_gram180_left_eq : splitChild? row17503Orientation.signs box17503_5_gram180_run0 0 0 8 10 (-132957403678016) false = box17503_5_gram180_left := by decide +kernel

private def box17503_5_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram180_run0 0 0 8 10 (-132957403678016) true).map Grid.toRows)
private def box17503_5_gram180_right : Option (Grid 11) := box17503_5_gram180_rightRows.map Grid.ofRows
private theorem box17503_5_gram180_right_eq : splitChild? row17503Orientation.signs box17503_5_gram180_run0 0 0 8 10 (-132957403678016) true = box17503_5_gram180_right := by decide +kernel

private def box17503_5_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram180_left.bind (run row17503Orientation.signs 8 0xa42142a02130321021a932a84298927672a5a28582a021a097a475a174a1a371a251a98051a871a474a174819041512050a882a5918487a384a140a1a381a081))).map Grid.toRows)
private def box17503_5_gram181_run0 : Option (Grid 11) := box17503_5_gram181_run0Rows.map Grid.ofRows
private theorem box17503_5_gram181_run0_eq : (box17503_5_gram180_left.bind (run row17503Orientation.signs 8 0xa42142a02130321021a932a84298927672a5a28582a021a097a475a174a1a371a251a98051a871a474a174819041512050a882a5918487a384a140a1a381a081)) = box17503_5_gram181_run0 := by decide +kernel

private def box17503_5_gram181_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram181_run0.bind (run row17503Orientation.signs 8 0xa42142a02130321021a932a84298927672a5a28582a021a097a475a174a1a371a251a98051a871a474a1748190415120))).map Grid.toRows)
private def box17503_5_gram181_run8 : Option (Grid 11) := box17503_5_gram181_run8Rows.map Grid.ofRows
private theorem box17503_5_gram181_run8_eq : (box17503_5_gram181_run0.bind (run row17503Orientation.signs 8 0xa42142a02130321021a932a84298927672a5a28582a021a097a475a174a1a371a251a98051a871a474a1748190415120)) = box17503_5_gram181_run8 := by decide +kernel

private def box17503_5_gram181_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram181_run8.bind (run row17503Orientation.signs 8 0xa42142a02130321021a932a84298927672a5a28582a021a097a475a174a1a371))).map Grid.toRows)
private def box17503_5_gram181_run16 : Option (Grid 11) := box17503_5_gram181_run16Rows.map Grid.ofRows
private theorem box17503_5_gram181_run16_eq : (box17503_5_gram181_run8.bind (run row17503Orientation.signs 8 0xa42142a02130321021a932a84298927672a5a28582a021a097a475a174a1a371)) = box17503_5_gram181_run16 := by decide +kernel

private def box17503_5_gram181_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram181_run16.bind (run row17503Orientation.signs 8 0xa42142a02130321021a932a842989276))).map Grid.toRows)
private def box17503_5_gram181_run24 : Option (Grid 11) := box17503_5_gram181_run24Rows.map Grid.ofRows
private theorem box17503_5_gram181_run24_eq : (box17503_5_gram181_run16.bind (run row17503Orientation.signs 8 0xa42142a02130321021a932a842989276)) = box17503_5_gram181_run24 := by decide +kernel

private theorem box17503_5_gram181_run : box17503_5_gram180_left.bind (run row17503Orientation.signs 32 0xa42142a02130321021a932a84298927672a5a28582a021a097a475a174a1a371a251a98051a871a474a174819041512050a882a5918487a384a140a1a381a081) = box17503_5_gram181_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa42142a02130321021a932a84298927672a5a28582a021a097a475a174a1a371a251a98051a871a474a174819041512050a882a5918487a384a140a1a381a081 box17503_5_gram181_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa42142a02130321021a932a84298927672a5a28582a021a097a475a174a1a371a251a98051a871a474a1748190415120 box17503_5_gram181_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa42142a02130321021a932a84298927672a5a28582a021a097a475a174a1a371 box17503_5_gram181_run16_eq (box17503_5_gram181_run24_eq)))

def box17503_5_gram181 : Tree 11 := .close 32 0xa42142a02130321021a932a84298927672a5a28582a021a097a475a174a1a371a251a98051a871a474a174819041512050a882a5918487a384a140a1a381a081
private theorem box17503_5_gram181_checked : box17503_5_gram181.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram180_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram181_run (by decide +kernel)

private def box17503_5_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram180_right.bind (run row17503Orientation.signs 8 0x321021a932a89276a28572859184a97475a19781a37184a082a071a487a174a174814081a25151a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_5_gram182_run0 : Option (Grid 11) := box17503_5_gram182_run0Rows.map Grid.ofRows
private theorem box17503_5_gram182_run0_eq : (box17503_5_gram180_right.bind (run row17503Orientation.signs 8 0x321021a932a89276a28572859184a97475a19781a37184a082a071a487a174a174814081a25151a8918487a384a1a381a081)) = box17503_5_gram182_run0 := by decide +kernel

private def box17503_5_gram182_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram182_run0.bind (run row17503Orientation.signs 8 0x321021a932a89276a28572859184a97475a19781a37184a082a071a487a174a17481))).map Grid.toRows)
private def box17503_5_gram182_run8 : Option (Grid 11) := box17503_5_gram182_run8Rows.map Grid.ofRows
private theorem box17503_5_gram182_run8_eq : (box17503_5_gram182_run0.bind (run row17503Orientation.signs 8 0x321021a932a89276a28572859184a97475a19781a37184a082a071a487a174a17481)) = box17503_5_gram182_run8 := by decide +kernel

private def box17503_5_gram182_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram182_run8.bind (run row17503Orientation.signs 8 0x321021a932a89276a28572859184a97475a1))).map Grid.toRows)
private def box17503_5_gram182_run16 : Option (Grid 11) := box17503_5_gram182_run16Rows.map Grid.ofRows
private theorem box17503_5_gram182_run16_eq : (box17503_5_gram182_run8.bind (run row17503Orientation.signs 8 0x321021a932a89276a28572859184a97475a1)) = box17503_5_gram182_run16 := by decide +kernel

private def box17503_5_gram182_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram182_run16.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_5_gram182_run24 : Option (Grid 11) := box17503_5_gram182_run24Rows.map Grid.ofRows
private theorem box17503_5_gram182_run24_eq : (box17503_5_gram182_run16.bind (run row17503Orientation.signs 1 0x3210)) = box17503_5_gram182_run24 := by decide +kernel

private theorem box17503_5_gram182_run : box17503_5_gram180_right.bind (run row17503Orientation.signs 25 0x321021a932a89276a28572859184a97475a19781a37184a082a071a487a174a174814081a25151a8918487a384a1a381a081) = box17503_5_gram182_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x321021a932a89276a28572859184a97475a19781a37184a082a071a487a174a174814081a25151a8918487a384a1a381a081 box17503_5_gram182_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x321021a932a89276a28572859184a97475a19781a37184a082a071a487a174a17481 box17503_5_gram182_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x321021a932a89276a28572859184a97475a1 box17503_5_gram182_run16_eq (box17503_5_gram182_run24_eq)))

def box17503_5_gram182 : Tree 11 := .close 25 0x321021a932a89276a28572859184a97475a19781a37184a082a071a487a174a174814081a25151a8918487a384a1a381a081
private theorem box17503_5_gram182_checked : box17503_5_gram182.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram180_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram182_run (by decide +kernel)

def box17503_5_gram180 : Tree 11 := .split 2 0x51a4a371 8 10 (-132957403678016) box17503_5_gram181 box17503_5_gram182
private theorem box17503_5_gram180_checked : box17503_5_gram180.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram178_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram180_run box17503_5_gram180_left_eq box17503_5_gram180_right_eq box17503_5_gram181_checked box17503_5_gram182_checked

def box17503_5_gram178 : Tree 11 := .split 4 0xa041408184a18031 1 10 (81885787159368) box17503_5_gram179 box17503_5_gram180
private theorem box17503_5_gram178_checked : box17503_5_gram178.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram176_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram178_run box17503_5_gram178_left_eq box17503_5_gram178_right_eq box17503_5_gram179_checked box17503_5_gram180_checked

def box17503_5_gram176 : Tree 11 := .split 3 0x75a853a882a5 1 8 (122614586246532) box17503_5_gram177 box17503_5_gram178
private theorem box17503_5_gram176_checked : box17503_5_gram176.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram175_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram176_run box17503_5_gram176_left_eq box17503_5_gram176_right_eq box17503_5_gram177_checked box17503_5_gram178_checked

private def box17503_5_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram175_right.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_5_gram183_run0 : Option (Grid 11) := box17503_5_gram183_run0Rows.map Grid.ofRows
private theorem box17503_5_gram183_run0_eq : (box17503_5_gram175_right.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_5_gram183_run0 := by decide +kernel

private theorem box17503_5_gram183_run : box17503_5_gram175_right.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_5_gram183_run0 :=
  box17503_5_gram183_run0_eq

private def box17503_5_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram183_run0 0 0 1 8 (122614586246532) false).map Grid.toRows)
private def box17503_5_gram183_left : Option (Grid 11) := box17503_5_gram183_leftRows.map Grid.ofRows
private theorem box17503_5_gram183_left_eq : splitChild? row17503Orientation.signs box17503_5_gram183_run0 0 0 1 8 (122614586246532) false = box17503_5_gram183_left := by decide +kernel

private def box17503_5_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram183_run0 0 0 1 8 (122614586246532) true).map Grid.toRows)
private def box17503_5_gram183_right : Option (Grid 11) := box17503_5_gram183_rightRows.map Grid.ofRows
private theorem box17503_5_gram183_right_eq : splitChild? row17503Orientation.signs box17503_5_gram183_run0 0 0 1 8 (122614586246532) true = box17503_5_gram183_right := by decide +kernel

private def box17503_5_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram183_left.bind (run row17503Orientation.signs 8 0x9076908460739762605292a197814081a2517251703184a021a0a980a25075a851a850a863a7a387a1875187a087918471837083817387a140819041873184a075a871a8918487a350a284a1a381a081408187318031))).map Grid.toRows)
private def box17503_5_gram184_run0 : Option (Grid 11) := box17503_5_gram184_run0Rows.map Grid.ofRows
private theorem box17503_5_gram184_run0_eq : (box17503_5_gram183_left.bind (run row17503Orientation.signs 8 0x9076908460739762605292a197814081a2517251703184a021a0a980a25075a851a850a863a7a387a1875187a087918471837083817387a140819041873184a075a871a8918487a350a284a1a381a081408187318031)) = box17503_5_gram184_run0 := by decide +kernel

private def box17503_5_gram184_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram184_run0.bind (run row17503Orientation.signs 8 0x9076908460739762605292a197814081a2517251703184a021a0a980a25075a851a850a863a7a387a1875187a087918471837083817387a140819041873184a075a871a89184))).map Grid.toRows)
private def box17503_5_gram184_run8 : Option (Grid 11) := box17503_5_gram184_run8Rows.map Grid.ofRows
private theorem box17503_5_gram184_run8_eq : (box17503_5_gram184_run0.bind (run row17503Orientation.signs 8 0x9076908460739762605292a197814081a2517251703184a021a0a980a25075a851a850a863a7a387a1875187a087918471837083817387a140819041873184a075a871a89184)) = box17503_5_gram184_run8 := by decide +kernel

private def box17503_5_gram184_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram184_run8.bind (run row17503Orientation.signs 8 0x9076908460739762605292a197814081a2517251703184a021a0a980a25075a851a850a863a7a387a1875187a0879184718370838173))).map Grid.toRows)
private def box17503_5_gram184_run16 : Option (Grid 11) := box17503_5_gram184_run16Rows.map Grid.ofRows
private theorem box17503_5_gram184_run16_eq : (box17503_5_gram184_run8.bind (run row17503Orientation.signs 8 0x9076908460739762605292a197814081a2517251703184a021a0a980a25075a851a850a863a7a387a1875187a0879184718370838173)) = box17503_5_gram184_run16 := by decide +kernel

private def box17503_5_gram184_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram184_run16.bind (run row17503Orientation.signs 8 0x9076908460739762605292a197814081a2517251703184a021a0a980a25075a851a850a863a7))).map Grid.toRows)
private def box17503_5_gram184_run24 : Option (Grid 11) := box17503_5_gram184_run24Rows.map Grid.ofRows
private theorem box17503_5_gram184_run24_eq : (box17503_5_gram184_run16.bind (run row17503Orientation.signs 8 0x9076908460739762605292a197814081a2517251703184a021a0a980a25075a851a850a863a7)) = box17503_5_gram184_run24 := by decide +kernel

private def box17503_5_gram184_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram184_run24.bind (run row17503Orientation.signs 8 0x9076908460739762605292a197814081a25172517031))).map Grid.toRows)
private def box17503_5_gram184_run32 : Option (Grid 11) := box17503_5_gram184_run32Rows.map Grid.ofRows
private theorem box17503_5_gram184_run32_eq : (box17503_5_gram184_run24.bind (run row17503Orientation.signs 8 0x9076908460739762605292a197814081a25172517031)) = box17503_5_gram184_run32 := by decide +kernel

private def box17503_5_gram184_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram184_run32.bind (run row17503Orientation.signs 3 0x907690846073))).map Grid.toRows)
private def box17503_5_gram184_run40 : Option (Grid 11) := box17503_5_gram184_run40Rows.map Grid.ofRows
private theorem box17503_5_gram184_run40_eq : (box17503_5_gram184_run32.bind (run row17503Orientation.signs 3 0x907690846073)) = box17503_5_gram184_run40 := by decide +kernel

private theorem box17503_5_gram184_run : box17503_5_gram183_left.bind (run row17503Orientation.signs 43 0x9076908460739762605292a197814081a2517251703184a021a0a980a25075a851a850a863a7a387a1875187a087918471837083817387a140819041873184a075a871a8918487a350a284a1a381a081408187318031) = box17503_5_gram184_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x9076908460739762605292a197814081a2517251703184a021a0a980a25075a851a850a863a7a387a1875187a087918471837083817387a140819041873184a075a871a8918487a350a284a1a381a081408187318031 box17503_5_gram184_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x9076908460739762605292a197814081a2517251703184a021a0a980a25075a851a850a863a7a387a1875187a087918471837083817387a140819041873184a075a871a89184 box17503_5_gram184_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x9076908460739762605292a197814081a2517251703184a021a0a980a25075a851a850a863a7a387a1875187a0879184718370838173 box17503_5_gram184_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x9076908460739762605292a197814081a2517251703184a021a0a980a25075a851a850a863a7 box17503_5_gram184_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x9076908460739762605292a197814081a25172517031 box17503_5_gram184_run32_eq (box17503_5_gram184_run40_eq)))))

def box17503_5_gram184 : Tree 11 := .close 43 0x9076908460739762605292a197814081a2517251703184a021a0a980a25075a851a850a863a7a387a1875187a087918471837083817387a140819041873184a075a871a8918487a350a284a1a381a081408187318031
private theorem box17503_5_gram184_checked : box17503_5_gram184.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram183_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram184_run (by decide +kernel)

private def box17503_5_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram183_right.bind (run row17503Orientation.signs 8 0x8051502121a0512021a951879276a28572859184a97450a275a174a197817481a25184a082a0827050a85187a08791847183708387a14081725187a575a1a25184a051a8518375a853a884a1a381a08140818031))).map Grid.toRows)
private def box17503_5_gram185_run0 : Option (Grid 11) := box17503_5_gram185_run0Rows.map Grid.ofRows
private theorem box17503_5_gram185_run0_eq : (box17503_5_gram183_right.bind (run row17503Orientation.signs 8 0x8051502121a0512021a951879276a28572859184a97450a275a174a197817481a25184a082a0827050a85187a08791847183708387a14081725187a575a1a25184a051a8518375a853a884a1a381a08140818031)) = box17503_5_gram185_run0 := by decide +kernel

private def box17503_5_gram185_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram185_run0.bind (run row17503Orientation.signs 8 0x8051502121a0512021a951879276a28572859184a97450a275a174a197817481a25184a082a0827050a85187a08791847183708387a14081725187a575a1a25184a051a8))).map Grid.toRows)
private def box17503_5_gram185_run8 : Option (Grid 11) := box17503_5_gram185_run8Rows.map Grid.ofRows
private theorem box17503_5_gram185_run8_eq : (box17503_5_gram185_run0.bind (run row17503Orientation.signs 8 0x8051502121a0512021a951879276a28572859184a97450a275a174a197817481a25184a082a0827050a85187a08791847183708387a14081725187a575a1a25184a051a8)) = box17503_5_gram185_run8 := by decide +kernel

private def box17503_5_gram185_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram185_run8.bind (run row17503Orientation.signs 8 0x8051502121a0512021a951879276a28572859184a97450a275a174a197817481a25184a082a0827050a85187a087918471837083))).map Grid.toRows)
private def box17503_5_gram185_run16 : Option (Grid 11) := box17503_5_gram185_run16Rows.map Grid.ofRows
private theorem box17503_5_gram185_run16_eq : (box17503_5_gram185_run8.bind (run row17503Orientation.signs 8 0x8051502121a0512021a951879276a28572859184a97450a275a174a197817481a25184a082a0827050a85187a087918471837083)) = box17503_5_gram185_run16 := by decide +kernel

private def box17503_5_gram185_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram185_run16.bind (run row17503Orientation.signs 8 0x8051502121a0512021a951879276a28572859184a97450a275a174a197817481a25184a0))).map Grid.toRows)
private def box17503_5_gram185_run24 : Option (Grid 11) := box17503_5_gram185_run24Rows.map Grid.ofRows
private theorem box17503_5_gram185_run24_eq : (box17503_5_gram185_run16.bind (run row17503Orientation.signs 8 0x8051502121a0512021a951879276a28572859184a97450a275a174a197817481a25184a0)) = box17503_5_gram185_run24 := by decide +kernel

private def box17503_5_gram185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram185_run24.bind (run row17503Orientation.signs 8 0x8051502121a0512021a951879276a28572859184))).map Grid.toRows)
private def box17503_5_gram185_run32 : Option (Grid 11) := box17503_5_gram185_run32Rows.map Grid.ofRows
private theorem box17503_5_gram185_run32_eq : (box17503_5_gram185_run24.bind (run row17503Orientation.signs 8 0x8051502121a0512021a951879276a28572859184)) = box17503_5_gram185_run32 := by decide +kernel

private def box17503_5_gram185_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram185_run32.bind (run row17503Orientation.signs 2 0x80515021))).map Grid.toRows)
private def box17503_5_gram185_run40 : Option (Grid 11) := box17503_5_gram185_run40Rows.map Grid.ofRows
private theorem box17503_5_gram185_run40_eq : (box17503_5_gram185_run32.bind (run row17503Orientation.signs 2 0x80515021)) = box17503_5_gram185_run40 := by decide +kernel

private theorem box17503_5_gram185_run : box17503_5_gram183_right.bind (run row17503Orientation.signs 42 0x8051502121a0512021a951879276a28572859184a97450a275a174a197817481a25184a082a0827050a85187a08791847183708387a14081725187a575a1a25184a051a8518375a853a884a1a381a08140818031) = box17503_5_gram185_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x8051502121a0512021a951879276a28572859184a97450a275a174a197817481a25184a082a0827050a85187a08791847183708387a14081725187a575a1a25184a051a8518375a853a884a1a381a08140818031 box17503_5_gram185_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x8051502121a0512021a951879276a28572859184a97450a275a174a197817481a25184a082a0827050a85187a08791847183708387a14081725187a575a1a25184a051a8 box17503_5_gram185_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x8051502121a0512021a951879276a28572859184a97450a275a174a197817481a25184a082a0827050a85187a087918471837083 box17503_5_gram185_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x8051502121a0512021a951879276a28572859184a97450a275a174a197817481a25184a0 box17503_5_gram185_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x8051502121a0512021a951879276a28572859184 box17503_5_gram185_run32_eq (box17503_5_gram185_run40_eq)))))

def box17503_5_gram185 : Tree 11 := .close 42 0x8051502121a0512021a951879276a28572859184a97450a275a174a197817481a25184a082a0827050a85187a08791847183708387a14081725187a575a1a25184a051a8518375a853a884a1a381a08140818031
private theorem box17503_5_gram185_checked : box17503_5_gram185.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram183_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram185_run (by decide +kernel)

def box17503_5_gram183 : Tree 11 := .split 3 0xa041408184a1 1 8 (122614586246532) box17503_5_gram184 box17503_5_gram185
private theorem box17503_5_gram183_checked : box17503_5_gram183.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram175_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram183_run box17503_5_gram183_left_eq box17503_5_gram183_right_eq box17503_5_gram184_checked box17503_5_gram185_checked

def box17503_5_gram175 : Tree 11 := .split 1 0xa371 8 10 (-120189499548354) box17503_5_gram176 box17503_5_gram183
private theorem box17503_5_gram175_checked : box17503_5_gram175.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram167_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram175_run box17503_5_gram175_left_eq box17503_5_gram175_right_eq box17503_5_gram176_checked box17503_5_gram183_checked

def box17503_5_gram167 : Tree 11 := .split 2 0x40314381 1 10 (69117883029706) box17503_5_gram168 box17503_5_gram175
theorem box17503_5_gram167_checked : box17503_5_gram167.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram166_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram167_run box17503_5_gram167_left_eq box17503_5_gram167_right_eq box17503_5_gram168_checked box17503_5_gram175_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
