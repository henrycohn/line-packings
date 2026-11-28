module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box10.Bounds

/-! # Gram checks for row 18909 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_10_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram142_left.bind (run row18909Orientation.signs 2 0x63979083))).map Grid.toRows)
private def box18909_10_gram143_run0 : Option (Grid 12) := box18909_10_gram143_run0Rows.map Grid.ofRows
private theorem box18909_10_gram143_run0_eq : (box18909_10_gram142_left.bind (run row18909Orientation.signs 2 0x63979083)) = box18909_10_gram143_run0 := by decide +kernel

private theorem box18909_10_gram143_run : box18909_10_gram142_left.bind (run row18909Orientation.signs 2 0x63979083) = box18909_10_gram143_run0 :=
  box18909_10_gram143_run0_eq

private def box18909_10_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram143_run0 0 0 5 9 (128229147663349) false).map Grid.toRows)
private def box18909_10_gram143_left : Option (Grid 12) := box18909_10_gram143_leftRows.map Grid.ofRows
private theorem box18909_10_gram143_left_eq : splitChild? row18909Orientation.signs box18909_10_gram143_run0 0 0 5 9 (128229147663349) false = box18909_10_gram143_left := by decide +kernel

private def box18909_10_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram143_run0 0 0 5 9 (128229147663349) true).map Grid.toRows)
private def box18909_10_gram143_right : Option (Grid 12) := box18909_10_gram143_rightRows.map Grid.ofRows
private theorem box18909_10_gram143_right_eq : splitChild? row18909Orientation.signs box18909_10_gram143_run0 0 0 5 9 (128229147663349) true = box18909_10_gram143_right := by decide +kernel

private def box18909_10_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram143_left.bind (run row18909Orientation.signs 1 0x9130))).map Grid.toRows)
private def box18909_10_gram144_run0 : Option (Grid 12) := box18909_10_gram144_run0Rows.map Grid.ofRows
private theorem box18909_10_gram144_run0_eq : (box18909_10_gram143_left.bind (run row18909Orientation.signs 1 0x9130)) = box18909_10_gram144_run0 := by decide +kernel

private theorem box18909_10_gram144_run : box18909_10_gram143_left.bind (run row18909Orientation.signs 1 0x9130) = box18909_10_gram144_run0 :=
  box18909_10_gram144_run0_eq

private def box18909_10_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram144_run0 0 0 1 9 (78243344139159) false).map Grid.toRows)
private def box18909_10_gram144_left : Option (Grid 12) := box18909_10_gram144_leftRows.map Grid.ofRows
private theorem box18909_10_gram144_left_eq : splitChild? row18909Orientation.signs box18909_10_gram144_run0 0 0 1 9 (78243344139159) false = box18909_10_gram144_left := by decide +kernel

private def box18909_10_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram144_run0 0 0 1 9 (78243344139159) true).map Grid.toRows)
private def box18909_10_gram144_right : Option (Grid 12) := box18909_10_gram144_rightRows.map Grid.ofRows
private theorem box18909_10_gram144_right_eq : splitChild? row18909Orientation.signs box18909_10_gram144_run0 0 0 1 9 (78243344139159) true = box18909_10_gram144_right := by decide +kernel

private theorem box18909_10_gram145_run : box18909_10_gram144_left.bind (run row18909Orientation.signs 0 0x0) = box18909_10_gram144_left :=
  run_from_zero row18909Orientation.signs 0 box18909_10_gram144_left

private def box18909_10_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram144_left 0 0 3 9 (-161990188302143) false).map Grid.toRows)
private def box18909_10_gram145_left : Option (Grid 12) := box18909_10_gram145_leftRows.map Grid.ofRows
private theorem box18909_10_gram145_left_eq : splitChild? row18909Orientation.signs box18909_10_gram144_left 0 0 3 9 (-161990188302143) false = box18909_10_gram145_left := by decide +kernel

private def box18909_10_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram144_left 0 0 3 9 (-161990188302143) true).map Grid.toRows)
private def box18909_10_gram145_right : Option (Grid 12) := box18909_10_gram145_rightRows.map Grid.ofRows
private theorem box18909_10_gram145_right_eq : splitChild? row18909Orientation.signs box18909_10_gram144_left 0 0 3 9 (-161990188302143) true = box18909_10_gram145_right := by decide +kernel

private def box18909_10_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram145_left.bind (run row18909Orientation.signs 1 0x9043))).map Grid.toRows)
private def box18909_10_gram146_run0 : Option (Grid 12) := box18909_10_gram146_run0Rows.map Grid.ofRows
private theorem box18909_10_gram146_run0_eq : (box18909_10_gram145_left.bind (run row18909Orientation.signs 1 0x9043)) = box18909_10_gram146_run0 := by decide +kernel

private theorem box18909_10_gram146_run : box18909_10_gram145_left.bind (run row18909Orientation.signs 1 0x9043) = box18909_10_gram146_run0 :=
  box18909_10_gram146_run0_eq

def box18909_10_gram146 : Tree 12 := .close 1 0x9043
private theorem box18909_10_gram146_checked : box18909_10_gram146.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram145_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram146_run (by decide +kernel)

private theorem box18909_10_gram147_run : box18909_10_gram145_right.bind (run row18909Orientation.signs 0 0x0) = box18909_10_gram145_right :=
  run_from_zero row18909Orientation.signs 0 box18909_10_gram145_right

private def box18909_10_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram145_right 0 0 5 9 (96618046687068) false).map Grid.toRows)
private def box18909_10_gram147_left : Option (Grid 12) := box18909_10_gram147_leftRows.map Grid.ofRows
private theorem box18909_10_gram147_left_eq : splitChild? row18909Orientation.signs box18909_10_gram145_right 0 0 5 9 (96618046687068) false = box18909_10_gram147_left := by decide +kernel

private def box18909_10_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram145_right 0 0 5 9 (96618046687068) true).map Grid.toRows)
private def box18909_10_gram147_right : Option (Grid 12) := box18909_10_gram147_rightRows.map Grid.ofRows
private theorem box18909_10_gram147_right_eq : splitChild? row18909Orientation.signs box18909_10_gram145_right 0 0 5 9 (96618046687068) true = box18909_10_gram147_right := by decide +kernel

private def box18909_10_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram147_left.bind (run row18909Orientation.signs 1 0xa195))).map Grid.toRows)
private def box18909_10_gram148_run0 : Option (Grid 12) := box18909_10_gram148_run0Rows.map Grid.ofRows
private theorem box18909_10_gram148_run0_eq : (box18909_10_gram147_left.bind (run row18909Orientation.signs 1 0xa195)) = box18909_10_gram148_run0 := by decide +kernel

private theorem box18909_10_gram148_run : box18909_10_gram147_left.bind (run row18909Orientation.signs 1 0xa195) = box18909_10_gram148_run0 :=
  box18909_10_gram148_run0_eq

private def box18909_10_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram148_run0 0 0 1 9 (51324531501704) false).map Grid.toRows)
private def box18909_10_gram148_left : Option (Grid 12) := box18909_10_gram148_leftRows.map Grid.ofRows
private theorem box18909_10_gram148_left_eq : splitChild? row18909Orientation.signs box18909_10_gram148_run0 0 0 1 9 (51324531501704) false = box18909_10_gram148_left := by decide +kernel

private def box18909_10_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram148_run0 0 0 1 9 (51324531501704) true).map Grid.toRows)
private def box18909_10_gram148_right : Option (Grid 12) := box18909_10_gram148_rightRows.map Grid.ofRows
private theorem box18909_10_gram148_right_eq : splitChild? row18909Orientation.signs box18909_10_gram148_run0 0 0 1 9 (51324531501704) true = box18909_10_gram148_right := by decide +kernel

private def box18909_10_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram148_left.bind (run row18909Orientation.signs 32 0x5397637275a172a17691a291321021536152653276a16390615260526532639021303210a195215360526591a971a95190518541503161205397605275a172915031539792a572a5a19575a1a291a971a195a971a19561947253814375914391a97192519831))).map Grid.toRows)
private def box18909_10_gram149_run0 : Option (Grid 12) := box18909_10_gram149_run0Rows.map Grid.ofRows
private theorem box18909_10_gram149_run0_eq : (box18909_10_gram148_left.bind (run row18909Orientation.signs 32 0x5397637275a172a17691a291321021536152653276a16390615260526532639021303210a195215360526591a971a95190518541503161205397605275a172915031539792a572a5a19575a1a291a971a195a971a19561947253814375914391a97192519831)) = box18909_10_gram149_run0 := by decide +kernel

private def box18909_10_gram149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram149_run0.bind (run row18909Orientation.signs 19 0x5397637275a172a17691a291321021536152653276a16390615260526532639021303210a195))).map Grid.toRows)
private def box18909_10_gram149_run32 : Option (Grid 12) := box18909_10_gram149_run32Rows.map Grid.ofRows
private theorem box18909_10_gram149_run32_eq : (box18909_10_gram149_run0.bind (run row18909Orientation.signs 19 0x5397637275a172a17691a291321021536152653276a16390615260526532639021303210a195)) = box18909_10_gram149_run32 := by decide +kernel

private theorem box18909_10_gram149_run : box18909_10_gram148_left.bind (run row18909Orientation.signs 51 0x5397637275a172a17691a291321021536152653276a16390615260526532639021303210a195215360526591a971a95190518541503161205397605275a172915031539792a572a5a19575a1a291a971a195a971a19561947253814375914391a97192519831) = box18909_10_gram149_run32 :=
  run_from_eq row18909Orientation.signs 32 19 0x5397637275a172a17691a291321021536152653276a16390615260526532639021303210a195215360526591a971a95190518541503161205397605275a172915031539792a572a5a19575a1a291a971a195a971a19561947253814375914391a97192519831 box18909_10_gram149_run0_eq (box18909_10_gram149_run32_eq)

private def box18909_10_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram149_run32 0 0 3 9 (-139059443395828) false).map Grid.toRows)
private def box18909_10_gram149_left : Option (Grid 12) := box18909_10_gram149_leftRows.map Grid.ofRows
private theorem box18909_10_gram149_left_eq : splitChild? row18909Orientation.signs box18909_10_gram149_run32 0 0 3 9 (-139059443395828) false = box18909_10_gram149_left := by decide +kernel

private def box18909_10_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram149_run32 0 0 3 9 (-139059443395828) true).map Grid.toRows)
private def box18909_10_gram149_right : Option (Grid 12) := box18909_10_gram149_rightRows.map Grid.ofRows
private theorem box18909_10_gram149_right_eq : splitChild? row18909Orientation.signs box18909_10_gram149_run32 0 0 3 9 (-139059443395828) true = box18909_10_gram149_right := by decide +kernel

private def box18909_10_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram149_left.bind (run row18909Orientation.signs 32 0xb098b096b0849853b05260526532b9a1b591b291b961905140518531543150313210b498b1985397b9868694b1847593609398539253215386919831853161702130b498639753978695859375938193709390836052653285914391a971983190315031))).map Grid.toRows)
private def box18909_10_gram150_run0 : Option (Grid 12) := box18909_10_gram150_run0Rows.map Grid.ofRows
private theorem box18909_10_gram150_run0_eq : (box18909_10_gram149_left.bind (run row18909Orientation.signs 32 0xb098b096b0849853b05260526532b9a1b591b291b961905140518531543150313210b498b1985397b9868694b1847593609398539253215386919831853161702130b498639753978695859375938193709390836052653285914391a971983190315031)) = box18909_10_gram150_run0 := by decide +kernel

private def box18909_10_gram150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram150_run0.bind (run row18909Orientation.signs 18 0xb098b096b0849853b05260526532b9a1b591b291b961905140518531543150313210b498))).map Grid.toRows)
private def box18909_10_gram150_run32 : Option (Grid 12) := box18909_10_gram150_run32Rows.map Grid.ofRows
private theorem box18909_10_gram150_run32_eq : (box18909_10_gram150_run0.bind (run row18909Orientation.signs 18 0xb098b096b0849853b05260526532b9a1b591b291b961905140518531543150313210b498)) = box18909_10_gram150_run32 := by decide +kernel

private theorem box18909_10_gram150_run : box18909_10_gram149_left.bind (run row18909Orientation.signs 50 0xb098b096b0849853b05260526532b9a1b591b291b961905140518531543150313210b498b1985397b9868694b1847593609398539253215386919831853161702130b498639753978695859375938193709390836052653285914391a971983190315031) = box18909_10_gram150_run32 :=
  run_from_eq row18909Orientation.signs 32 18 0xb098b096b0849853b05260526532b9a1b591b291b961905140518531543150313210b498b1985397b9868694b1847593609398539253215386919831853161702130b498639753978695859375938193709390836052653285914391a971983190315031 box18909_10_gram150_run0_eq (box18909_10_gram150_run32_eq)

def box18909_10_gram150 : Tree 12 := .close 50 0xb098b096b0849853b05260526532b9a1b591b291b961905140518531543150313210b498b1985397b9868694b1847593609398539253215386919831853161702130b498639753978695859375938193709390836052653285914391a971983190315031
private theorem box18909_10_gram150_checked : box18909_10_gram150.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram149_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram150_run (by decide +kernel)

private def box18909_10_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram149_right.bind (run row18909Orientation.signs 24 0x213032106395215365322130321053976395215365322130321063957593215365325397639575936532a97163902130))).map Grid.toRows)
private def box18909_10_gram151_run0 : Option (Grid 12) := box18909_10_gram151_run0Rows.map Grid.ofRows
private theorem box18909_10_gram151_run0_eq : (box18909_10_gram149_right.bind (run row18909Orientation.signs 24 0x213032106395215365322130321053976395215365322130321063957593215365325397639575936532a97163902130)) = box18909_10_gram151_run0 := by decide +kernel

private theorem box18909_10_gram151_run : box18909_10_gram149_right.bind (run row18909Orientation.signs 24 0x213032106395215365322130321053976395215365322130321063957593215365325397639575936532a97163902130) = box18909_10_gram151_run0 :=
  box18909_10_gram151_run0_eq

private def box18909_10_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram151_run0 0 0 5 9 (80812496198928) false).map Grid.toRows)
private def box18909_10_gram151_left : Option (Grid 12) := box18909_10_gram151_leftRows.map Grid.ofRows
private theorem box18909_10_gram151_left_eq : splitChild? row18909Orientation.signs box18909_10_gram151_run0 0 0 5 9 (80812496198928) false = box18909_10_gram151_left := by decide +kernel

private def box18909_10_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram151_run0 0 0 5 9 (80812496198928) true).map Grid.toRows)
private def box18909_10_gram151_right : Option (Grid 12) := box18909_10_gram151_rightRows.map Grid.ofRows
private theorem box18909_10_gram151_right_eq : splitChild? row18909Orientation.signs box18909_10_gram151_run0 0 0 5 9 (80812496198928) true = box18909_10_gram151_right := by decide +kernel

private def box18909_10_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram151_left.bind (run row18909Orientation.signs 32 0x8563865365808560852086ba85a9a6b8a8b682b6a895a695869563959865b265b56260526532a9718541853182315031321086baa6b85397a8b65496a895a69586956395a195985321538143653275a1a691a971a951854185314380213032105397549664956395a195619564532153653275a18591a971a95140512130321053976395a195985321536532859154913210))).map Grid.toRows)
private def box18909_10_gram152_run0 : Option (Grid 12) := box18909_10_gram152_run0Rows.map Grid.ofRows
private theorem box18909_10_gram152_run0_eq : (box18909_10_gram151_left.bind (run row18909Orientation.signs 32 0x8563865365808560852086ba85a9a6b8a8b682b6a895a695869563959865b265b56260526532a9718541853182315031321086baa6b85397a8b65496a895a69586956395a195985321538143653275a1a691a971a951854185314380213032105397549664956395a195619564532153653275a18591a971a95140512130321053976395a195985321536532859154913210)) = box18909_10_gram152_run0 := by decide +kernel

private def box18909_10_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram152_run0.bind (run row18909Orientation.signs 32 0x8563865365808560852086ba85a9a6b8a8b682b6a895a695869563959865b265b56260526532a9718541853182315031321086baa6b85397a8b65496a895a69586956395a195985321538143653275a1a691))).map Grid.toRows)
private def box18909_10_gram152_run32 : Option (Grid 12) := box18909_10_gram152_run32Rows.map Grid.ofRows
private theorem box18909_10_gram152_run32_eq : (box18909_10_gram152_run0.bind (run row18909Orientation.signs 32 0x8563865365808560852086ba85a9a6b8a8b682b6a895a695869563959865b265b56260526532a9718541853182315031321086baa6b85397a8b65496a895a69586956395a195985321538143653275a1a691)) = box18909_10_gram152_run32 := by decide +kernel

private def box18909_10_gram152_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram152_run32.bind (run row18909Orientation.signs 9 0x8563865365808560852086ba85a9a6b8a8b6))).map Grid.toRows)
private def box18909_10_gram152_run64 : Option (Grid 12) := box18909_10_gram152_run64Rows.map Grid.ofRows
private theorem box18909_10_gram152_run64_eq : (box18909_10_gram152_run32.bind (run row18909Orientation.signs 9 0x8563865365808560852086ba85a9a6b8a8b6)) = box18909_10_gram152_run64 := by decide +kernel

private theorem box18909_10_gram152_run : box18909_10_gram151_left.bind (run row18909Orientation.signs 73 0x8563865365808560852086ba85a9a6b8a8b682b6a895a695869563959865b265b56260526532a9718541853182315031321086baa6b85397a8b65496a895a69586956395a195985321538143653275a1a691a971a951854185314380213032105397549664956395a195619564532153653275a18591a971a95140512130321053976395a195985321536532859154913210) = box18909_10_gram152_run64 :=
  run_from_eq row18909Orientation.signs 32 41 0x8563865365808560852086ba85a9a6b8a8b682b6a895a695869563959865b265b56260526532a9718541853182315031321086baa6b85397a8b65496a895a69586956395a195985321538143653275a1a691a971a951854185314380213032105397549664956395a195619564532153653275a18591a971a95140512130321053976395a195985321536532859154913210 box18909_10_gram152_run0_eq (run_from_eq row18909Orientation.signs 32 9 0x8563865365808560852086ba85a9a6b8a8b682b6a895a695869563959865b265b56260526532a9718541853182315031321086baa6b85397a8b65496a895a69586956395a195985321538143653275a1a691 box18909_10_gram152_run32_eq (box18909_10_gram152_run64_eq))

def box18909_10_gram152 : Tree 12 := .close 73 0x8563865365808560852086ba85a9a6b8a8b682b6a895a695869563959865b265b56260526532a9718541853182315031321086baa6b85397a8b65496a895a69586956395a195985321538143653275a1a691a971a951854185314380213032105397549664956395a195619564532153653275a18591a971a95140512130321053976395a195985321536532859154913210
private theorem box18909_10_gram152_checked : box18909_10_gram152.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram151_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram152_run (by decide +kernel)

private def box18909_10_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram151_right.bind (run row18909Orientation.signs 9 0x10a3a052a231a031a397a395a195a052a951))).map Grid.toRows)
private def box18909_10_gram153_run0 : Option (Grid 12) := box18909_10_gram153_run0Rows.map Grid.ofRows
private theorem box18909_10_gram153_run0_eq : (box18909_10_gram151_right.bind (run row18909Orientation.signs 9 0x10a3a052a231a031a397a395a195a052a951)) = box18909_10_gram153_run0 := by decide +kernel

private theorem box18909_10_gram153_run : box18909_10_gram151_right.bind (run row18909Orientation.signs 9 0x10a3a052a231a031a397a395a195a052a951) = box18909_10_gram153_run0 :=
  box18909_10_gram153_run0_eq

def box18909_10_gram153 : Tree 12 := .close 9 0x10a3a052a231a031a397a395a195a052a951
private theorem box18909_10_gram153_checked : box18909_10_gram153.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram151_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram153_run (by decide +kernel)

def box18909_10_gram151 : Tree 12 := .split 24 0x213032106395215365322130321053976395215365322130321063957593215365325397639575936532a97163902130 5 9 (80812496198928) box18909_10_gram152 box18909_10_gram153
private theorem box18909_10_gram151_checked : box18909_10_gram151.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram149_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram151_run box18909_10_gram151_left_eq box18909_10_gram151_right_eq box18909_10_gram152_checked box18909_10_gram153_checked

def box18909_10_gram149 : Tree 12 := .split 51 0x5397637275a172a17691a291321021536152653276a16390615260526532639021303210a195215360526591a971a95190518541503161205397605275a172915031539792a572a5a19575a1a291a971a195a971a19561947253814375914391a97192519831 3 9 (-139059443395828) box18909_10_gram150 box18909_10_gram151
private theorem box18909_10_gram149_checked : box18909_10_gram149.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram148_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram149_run box18909_10_gram149_left_eq box18909_10_gram149_right_eq box18909_10_gram150_checked box18909_10_gram151_checked

private def box18909_10_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram148_right.bind (run row18909Orientation.signs 6 0x605250315341549143919051))).map Grid.toRows)
private def box18909_10_gram154_run0 : Option (Grid 12) := box18909_10_gram154_run0Rows.map Grid.ofRows
private theorem box18909_10_gram154_run0_eq : (box18909_10_gram148_right.bind (run row18909Orientation.signs 6 0x605250315341549143919051)) = box18909_10_gram154_run0 := by decide +kernel

private theorem box18909_10_gram154_run : box18909_10_gram148_right.bind (run row18909Orientation.signs 6 0x605250315341549143919051) = box18909_10_gram154_run0 :=
  box18909_10_gram154_run0_eq

private def box18909_10_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram154_run0 0 0 3 9 (-139059443395828) false).map Grid.toRows)
private def box18909_10_gram154_left : Option (Grid 12) := box18909_10_gram154_leftRows.map Grid.ofRows
private theorem box18909_10_gram154_left_eq : splitChild? row18909Orientation.signs box18909_10_gram154_run0 0 0 3 9 (-139059443395828) false = box18909_10_gram154_left := by decide +kernel

private def box18909_10_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram154_run0 0 0 3 9 (-139059443395828) true).map Grid.toRows)
private def box18909_10_gram154_right : Option (Grid 12) := box18909_10_gram154_rightRows.map Grid.ofRows
private theorem box18909_10_gram154_right_eq : splitChild? row18909Orientation.signs box18909_10_gram154_run0 0 0 3 9 (-139059443395828) true = box18909_10_gram154_right := by decide +kernel

private def box18909_10_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram154_left.bind (run row18909Orientation.signs 1 0x9531))).map Grid.toRows)
private def box18909_10_gram155_run0 : Option (Grid 12) := box18909_10_gram155_run0Rows.map Grid.ofRows
private theorem box18909_10_gram155_run0_eq : (box18909_10_gram154_left.bind (run row18909Orientation.signs 1 0x9531)) = box18909_10_gram155_run0 := by decide +kernel

private theorem box18909_10_gram155_run : box18909_10_gram154_left.bind (run row18909Orientation.signs 1 0x9531) = box18909_10_gram155_run0 :=
  box18909_10_gram155_run0_eq

def box18909_10_gram155 : Tree 12 := .close 1 0x9531
private theorem box18909_10_gram155_checked : box18909_10_gram155.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram154_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram155_run (by decide +kernel)

private def box18909_10_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram154_right.bind (run row18909Orientation.signs 32 0x3160613063106395605353625062605265326591603132106395619521536532639163956194645365326391321063956194645321536152653263906052653290316390))).map Grid.toRows)
private def box18909_10_gram156_run0 : Option (Grid 12) := box18909_10_gram156_run0Rows.map Grid.ofRows
private theorem box18909_10_gram156_run0_eq : (box18909_10_gram154_right.bind (run row18909Orientation.signs 32 0x3160613063106395605353625062605265326591603132106395619521536532639163956194645365326391321063956194645321536152653263906052653290316390)) = box18909_10_gram156_run0 := by decide +kernel

private def box18909_10_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram156_run0.bind (run row18909Orientation.signs 2 0x31606130))).map Grid.toRows)
private def box18909_10_gram156_run32 : Option (Grid 12) := box18909_10_gram156_run32Rows.map Grid.ofRows
private theorem box18909_10_gram156_run32_eq : (box18909_10_gram156_run0.bind (run row18909Orientation.signs 2 0x31606130)) = box18909_10_gram156_run32 := by decide +kernel

private theorem box18909_10_gram156_run : box18909_10_gram154_right.bind (run row18909Orientation.signs 34 0x3160613063106395605353625062605265326591603132106395619521536532639163956194645365326391321063956194645321536152653263906052653290316390) = box18909_10_gram156_run32 :=
  run_from_eq row18909Orientation.signs 32 2 0x3160613063106395605353625062605265326591603132106395619521536532639163956194645365326391321063956194645321536152653263906052653290316390 box18909_10_gram156_run0_eq (box18909_10_gram156_run32_eq)

def box18909_10_gram156 : Tree 12 := .close 34 0x3160613063106395605353625062605265326591603132106395619521536532639163956194645365326391321063956194645321536152653263906052653290316390
private theorem box18909_10_gram156_checked : box18909_10_gram156.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram154_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram156_run (by decide +kernel)

def box18909_10_gram154 : Tree 12 := .split 6 0x605250315341549143919051 3 9 (-139059443395828) box18909_10_gram155 box18909_10_gram156
private theorem box18909_10_gram154_checked : box18909_10_gram154.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram148_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram154_run box18909_10_gram154_left_eq box18909_10_gram154_right_eq box18909_10_gram155_checked box18909_10_gram156_checked

def box18909_10_gram148 : Tree 12 := .split 1 0xa195 1 9 (51324531501704) box18909_10_gram149 box18909_10_gram154
private theorem box18909_10_gram148_checked : box18909_10_gram148.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram147_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram148_run box18909_10_gram148_left_eq box18909_10_gram148_right_eq box18909_10_gram149_checked box18909_10_gram154_checked

private def box18909_10_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram147_right.bind (run row18909Orientation.signs 13 0xa195a971a951a195a971a195a971a951a195a971a951a195a971))).map Grid.toRows)
private def box18909_10_gram157_run0 : Option (Grid 12) := box18909_10_gram157_run0Rows.map Grid.ofRows
private theorem box18909_10_gram157_run0_eq : (box18909_10_gram147_right.bind (run row18909Orientation.signs 13 0xa195a971a951a195a971a195a971a951a195a971a951a195a971)) = box18909_10_gram157_run0 := by decide +kernel

private theorem box18909_10_gram157_run : box18909_10_gram147_right.bind (run row18909Orientation.signs 13 0xa195a971a951a195a971a195a971a951a195a971a951a195a971) = box18909_10_gram157_run0 :=
  box18909_10_gram157_run0_eq

private def box18909_10_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram157_run0 0 0 1 9 (51324531501704) false).map Grid.toRows)
private def box18909_10_gram157_left : Option (Grid 12) := box18909_10_gram157_leftRows.map Grid.ofRows
private theorem box18909_10_gram157_left_eq : splitChild? row18909Orientation.signs box18909_10_gram157_run0 0 0 1 9 (51324531501704) false = box18909_10_gram157_left := by decide +kernel

private def box18909_10_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram157_run0 0 0 1 9 (51324531501704) true).map Grid.toRows)
private def box18909_10_gram157_right : Option (Grid 12) := box18909_10_gram157_rightRows.map Grid.ofRows
private theorem box18909_10_gram157_right_eq : splitChild? row18909Orientation.signs box18909_10_gram157_run0 0 0 1 9 (51324531501704) true = box18909_10_gram157_right := by decide +kernel

private def box18909_10_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram157_left.bind (run row18909Orientation.signs 10 0x10a3a031a397a195a352a052a291a971a9519251))).map Grid.toRows)
private def box18909_10_gram158_run0 : Option (Grid 12) := box18909_10_gram158_run0Rows.map Grid.ofRows
private theorem box18909_10_gram158_run0_eq : (box18909_10_gram157_left.bind (run row18909Orientation.signs 10 0x10a3a031a397a195a352a052a291a971a9519251)) = box18909_10_gram158_run0 := by decide +kernel

private theorem box18909_10_gram158_run : box18909_10_gram157_left.bind (run row18909Orientation.signs 10 0x10a3a031a397a195a352a052a291a971a9519251) = box18909_10_gram158_run0 :=
  box18909_10_gram158_run0_eq

def box18909_10_gram158 : Tree 12 := .close 10 0x10a3a031a397a195a352a052a291a971a9519251
private theorem box18909_10_gram158_checked : box18909_10_gram158.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram157_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram158_run (by decide +kernel)

private def box18909_10_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram157_right.bind (run row18909Orientation.signs 32 0x312032a52153a210a3975397a1952153a05275a1a971a951a231a03121303210a3975397a195215375a1a971a9515397a097a195709375a17591a971a9519031))).map Grid.toRows)
private def box18909_10_gram159_run0 : Option (Grid 12) := box18909_10_gram159_run0Rows.map Grid.ofRows
private theorem box18909_10_gram159_run0_eq : (box18909_10_gram157_right.bind (run row18909Orientation.signs 32 0x312032a52153a210a3975397a1952153a05275a1a971a951a231a03121303210a3975397a195215375a1a971a9515397a097a195709375a17591a971a9519031)) = box18909_10_gram159_run0 := by decide +kernel

private theorem box18909_10_gram159_run : box18909_10_gram157_right.bind (run row18909Orientation.signs 32 0x312032a52153a210a3975397a1952153a05275a1a971a951a231a03121303210a3975397a195215375a1a971a9515397a097a195709375a17591a971a9519031) = box18909_10_gram159_run0 :=
  box18909_10_gram159_run0_eq

def box18909_10_gram159 : Tree 12 := .close 32 0x312032a52153a210a3975397a1952153a05275a1a971a951a231a03121303210a3975397a195215375a1a971a9515397a097a195709375a17591a971a9519031
private theorem box18909_10_gram159_checked : box18909_10_gram159.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram157_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram159_run (by decide +kernel)

def box18909_10_gram157 : Tree 12 := .split 13 0xa195a971a951a195a971a195a971a951a195a971a951a195a971 1 9 (51324531501704) box18909_10_gram158 box18909_10_gram159
private theorem box18909_10_gram157_checked : box18909_10_gram157.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram147_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram157_run box18909_10_gram157_left_eq box18909_10_gram157_right_eq box18909_10_gram158_checked box18909_10_gram159_checked

def box18909_10_gram147 : Tree 12 := .split 0 0x0 5 9 (96618046687068) box18909_10_gram148 box18909_10_gram157
private theorem box18909_10_gram147_checked : box18909_10_gram147.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram145_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram147_run box18909_10_gram147_left_eq box18909_10_gram147_right_eq box18909_10_gram148_checked box18909_10_gram157_checked

def box18909_10_gram145 : Tree 12 := .split 0 0x0 3 9 (-161990188302143) box18909_10_gram146 box18909_10_gram147
private theorem box18909_10_gram145_checked : box18909_10_gram145.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram144_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram145_run box18909_10_gram145_left_eq box18909_10_gram145_right_eq box18909_10_gram146_checked box18909_10_gram147_checked

private def box18909_10_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram144_right.bind (run row18909Orientation.signs 28 0x10a3a352a052a231a031a097a195a975759370939153215375a15391935153419130a397a195913254914391a97193519251953190319321))).map Grid.toRows)
private def box18909_10_gram160_run0 : Option (Grid 12) := box18909_10_gram160_run0Rows.map Grid.ofRows
private theorem box18909_10_gram160_run0_eq : (box18909_10_gram144_right.bind (run row18909Orientation.signs 28 0x10a3a352a052a231a031a097a195a975759370939153215375a15391935153419130a397a195913254914391a97193519251953190319321)) = box18909_10_gram160_run0 := by decide +kernel

private theorem box18909_10_gram160_run : box18909_10_gram144_right.bind (run row18909Orientation.signs 28 0x10a3a352a052a231a031a097a195a975759370939153215375a15391935153419130a397a195913254914391a97193519251953190319321) = box18909_10_gram160_run0 :=
  box18909_10_gram160_run0_eq

def box18909_10_gram160 : Tree 12 := .close 28 0x10a3a352a052a231a031a097a195a975759370939153215375a15391935153419130a397a195913254914391a97193519251953190319321
private theorem box18909_10_gram160_checked : box18909_10_gram160.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram144_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram160_run (by decide +kernel)

def box18909_10_gram144 : Tree 12 := .split 1 0x9130 1 9 (78243344139159) box18909_10_gram145 box18909_10_gram160
private theorem box18909_10_gram144_checked : box18909_10_gram144.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram143_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram144_run box18909_10_gram144_left_eq box18909_10_gram144_right_eq box18909_10_gram145_checked box18909_10_gram160_checked

private theorem box18909_10_gram161_run : box18909_10_gram143_right.bind (run row18909Orientation.signs 0 0x0) = box18909_10_gram143_right :=
  run_from_zero row18909Orientation.signs 0 box18909_10_gram143_right

private def box18909_10_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram143_right 0 0 1 9 (73653652740997) false).map Grid.toRows)
private def box18909_10_gram161_left : Option (Grid 12) := box18909_10_gram161_leftRows.map Grid.ofRows
private theorem box18909_10_gram161_left_eq : splitChild? row18909Orientation.signs box18909_10_gram143_right 0 0 1 9 (73653652740997) false = box18909_10_gram161_left := by decide +kernel

private def box18909_10_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram143_right 0 0 1 9 (73653652740997) true).map Grid.toRows)
private def box18909_10_gram161_right : Option (Grid 12) := box18909_10_gram161_rightRows.map Grid.ofRows
private theorem box18909_10_gram161_right_eq : splitChild? row18909Orientation.signs box18909_10_gram143_right 0 0 1 9 (73653652740997) true = box18909_10_gram161_right := by decide +kernel

private theorem box18909_10_gram162_run : box18909_10_gram161_left.bind (run row18909Orientation.signs 0 0x0) = box18909_10_gram161_left :=
  run_from_zero row18909Orientation.signs 0 box18909_10_gram161_left

private def box18909_10_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram161_left 0 0 3 9 (-161990188302143) false).map Grid.toRows)
private def box18909_10_gram162_left : Option (Grid 12) := box18909_10_gram162_leftRows.map Grid.ofRows
private theorem box18909_10_gram162_left_eq : splitChild? row18909Orientation.signs box18909_10_gram161_left 0 0 3 9 (-161990188302143) false = box18909_10_gram162_left := by decide +kernel

private def box18909_10_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram161_left 0 0 3 9 (-161990188302143) true).map Grid.toRows)
private def box18909_10_gram162_right : Option (Grid 12) := box18909_10_gram162_rightRows.map Grid.ofRows
private theorem box18909_10_gram162_right_eq : splitChild? row18909Orientation.signs box18909_10_gram161_left 0 0 3 9 (-161990188302143) true = box18909_10_gram162_right := by decide +kernel

private def box18909_10_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram162_left.bind (run row18909Orientation.signs 1 0x9043))).map Grid.toRows)
private def box18909_10_gram163_run0 : Option (Grid 12) := box18909_10_gram163_run0Rows.map Grid.ofRows
private theorem box18909_10_gram163_run0_eq : (box18909_10_gram162_left.bind (run row18909Orientation.signs 1 0x9043)) = box18909_10_gram163_run0 := by decide +kernel

private theorem box18909_10_gram163_run : box18909_10_gram162_left.bind (run row18909Orientation.signs 1 0x9043) = box18909_10_gram163_run0 :=
  box18909_10_gram163_run0_eq

def box18909_10_gram163 : Tree 12 := .close 1 0x9043
private theorem box18909_10_gram163_checked : box18909_10_gram163.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram162_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram163_run (by decide +kernel)

private def box18909_10_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram162_right.bind (run row18909Orientation.signs 2 0xa1759532))).map Grid.toRows)
private def box18909_10_gram164_run0 : Option (Grid 12) := box18909_10_gram164_run0Rows.map Grid.ofRows
private theorem box18909_10_gram164_run0_eq : (box18909_10_gram162_right.bind (run row18909Orientation.signs 2 0xa1759532)) = box18909_10_gram164_run0 := by decide +kernel

private theorem box18909_10_gram164_run : box18909_10_gram162_right.bind (run row18909Orientation.signs 2 0xa1759532) = box18909_10_gram164_run0 :=
  box18909_10_gram164_run0_eq

private def box18909_10_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram164_run0 0 0 5 9 (157126291382039) false).map Grid.toRows)
private def box18909_10_gram164_left : Option (Grid 12) := box18909_10_gram164_leftRows.map Grid.ofRows
private theorem box18909_10_gram164_left_eq : splitChild? row18909Orientation.signs box18909_10_gram164_run0 0 0 5 9 (157126291382039) false = box18909_10_gram164_left := by decide +kernel

private def box18909_10_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram164_run0 0 0 5 9 (157126291382039) true).map Grid.toRows)
private def box18909_10_gram164_right : Option (Grid 12) := box18909_10_gram164_rightRows.map Grid.ofRows
private theorem box18909_10_gram164_right_eq : splitChild? row18909Orientation.signs box18909_10_gram164_run0 0 0 5 9 (157126291382039) true = box18909_10_gram164_right := by decide +kernel

private def box18909_10_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram164_left.bind (run row18909Orientation.signs 13 0xa253a352a2313210a397a195a971a95121303210a1952195a951))).map Grid.toRows)
private def box18909_10_gram165_run0 : Option (Grid 12) := box18909_10_gram165_run0Rows.map Grid.ofRows
private theorem box18909_10_gram165_run0_eq : (box18909_10_gram164_left.bind (run row18909Orientation.signs 13 0xa253a352a2313210a397a195a971a95121303210a1952195a951)) = box18909_10_gram165_run0 := by decide +kernel

private theorem box18909_10_gram165_run : box18909_10_gram164_left.bind (run row18909Orientation.signs 13 0xa253a352a2313210a397a195a971a95121303210a1952195a951) = box18909_10_gram165_run0 :=
  box18909_10_gram165_run0_eq

def box18909_10_gram165 : Tree 12 := .close 13 0xa253a352a2313210a397a195a971a95121303210a1952195a951
private theorem box18909_10_gram165_checked : box18909_10_gram165.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram164_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram165_run (by decide +kernel)

private def box18909_10_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram164_right.bind (run row18909Orientation.signs 1 0x2195))).map Grid.toRows)
private def box18909_10_gram166_run0 : Option (Grid 12) := box18909_10_gram166_run0Rows.map Grid.ofRows
private theorem box18909_10_gram166_run0_eq : (box18909_10_gram164_right.bind (run row18909Orientation.signs 1 0x2195)) = box18909_10_gram166_run0 := by decide +kernel

private theorem box18909_10_gram166_run : box18909_10_gram164_right.bind (run row18909Orientation.signs 1 0x2195) = box18909_10_gram166_run0 :=
  box18909_10_gram166_run0_eq

def box18909_10_gram166 : Tree 12 := .close 1 0x2195
private theorem box18909_10_gram166_checked : box18909_10_gram166.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram164_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram166_run (by decide +kernel)

def box18909_10_gram164 : Tree 12 := .split 2 0xa1759532 5 9 (157126291382039) box18909_10_gram165 box18909_10_gram166
private theorem box18909_10_gram164_checked : box18909_10_gram164.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram162_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram164_run box18909_10_gram164_left_eq box18909_10_gram164_right_eq box18909_10_gram165_checked box18909_10_gram166_checked

def box18909_10_gram162 : Tree 12 := .split 0 0x0 3 9 (-161990188302143) box18909_10_gram163 box18909_10_gram164
private theorem box18909_10_gram162_checked : box18909_10_gram162.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram161_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram162_run box18909_10_gram162_left_eq box18909_10_gram162_right_eq box18909_10_gram163_checked box18909_10_gram164_checked

private def box18909_10_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram161_right.bind (run row18909Orientation.signs 1 0xa971))).map Grid.toRows)
private def box18909_10_gram167_run0 : Option (Grid 12) := box18909_10_gram167_run0Rows.map Grid.ofRows
private theorem box18909_10_gram167_run0_eq : (box18909_10_gram161_right.bind (run row18909Orientation.signs 1 0xa971)) = box18909_10_gram167_run0 := by decide +kernel

private theorem box18909_10_gram167_run : box18909_10_gram161_right.bind (run row18909Orientation.signs 1 0xa971) = box18909_10_gram167_run0 :=
  box18909_10_gram167_run0_eq

private def box18909_10_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram167_run0 0 0 3 9 (-145937710118478) false).map Grid.toRows)
private def box18909_10_gram167_left : Option (Grid 12) := box18909_10_gram167_leftRows.map Grid.ofRows
private theorem box18909_10_gram167_left_eq : splitChild? row18909Orientation.signs box18909_10_gram167_run0 0 0 3 9 (-145937710118478) false = box18909_10_gram167_left := by decide +kernel

private def box18909_10_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram167_run0 0 0 3 9 (-145937710118478) true).map Grid.toRows)
private def box18909_10_gram167_right : Option (Grid 12) := box18909_10_gram167_rightRows.map Grid.ofRows
private theorem box18909_10_gram167_right_eq : splitChild? row18909Orientation.signs box18909_10_gram167_run0 0 0 3 9 (-145937710118478) true = box18909_10_gram167_right := by decide +kernel

private def box18909_10_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram167_left.bind (run row18909Orientation.signs 1 0x9031))).map Grid.toRows)
private def box18909_10_gram168_run0 : Option (Grid 12) := box18909_10_gram168_run0Rows.map Grid.ofRows
private theorem box18909_10_gram168_run0_eq : (box18909_10_gram167_left.bind (run row18909Orientation.signs 1 0x9031)) = box18909_10_gram168_run0 := by decide +kernel

private theorem box18909_10_gram168_run : box18909_10_gram167_left.bind (run row18909Orientation.signs 1 0x9031) = box18909_10_gram168_run0 :=
  box18909_10_gram168_run0_eq

def box18909_10_gram168 : Tree 12 := .close 1 0x9031
private theorem box18909_10_gram168_checked : box18909_10_gram168.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram167_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram168_run (by decide +kernel)

private def box18909_10_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram167_right.bind (run row18909Orientation.signs 4 0x9130903191309031))).map Grid.toRows)
private def box18909_10_gram169_run0 : Option (Grid 12) := box18909_10_gram169_run0Rows.map Grid.ofRows
private theorem box18909_10_gram169_run0_eq : (box18909_10_gram167_right.bind (run row18909Orientation.signs 4 0x9130903191309031)) = box18909_10_gram169_run0 := by decide +kernel

private theorem box18909_10_gram169_run : box18909_10_gram167_right.bind (run row18909Orientation.signs 4 0x9130903191309031) = box18909_10_gram169_run0 :=
  box18909_10_gram169_run0_eq

private def box18909_10_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram169_run0 0 0 5 9 (156176349724085) false).map Grid.toRows)
private def box18909_10_gram169_left : Option (Grid 12) := box18909_10_gram169_leftRows.map Grid.ofRows
private theorem box18909_10_gram169_left_eq : splitChild? row18909Orientation.signs box18909_10_gram169_run0 0 0 5 9 (156176349724085) false = box18909_10_gram169_left := by decide +kernel

private def box18909_10_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram169_run0 0 0 5 9 (156176349724085) true).map Grid.toRows)
private def box18909_10_gram169_right : Option (Grid 12) := box18909_10_gram169_rightRows.map Grid.ofRows
private theorem box18909_10_gram169_right_eq : splitChild? row18909Orientation.signs box18909_10_gram169_run0 0 0 5 9 (156176349724085) true = box18909_10_gram169_right := by decide +kernel

private def box18909_10_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram169_left.bind (run row18909Orientation.signs 11 0x312032a5a231a397a195a971a951a195a971a951a195))).map Grid.toRows)
private def box18909_10_gram170_run0 : Option (Grid 12) := box18909_10_gram170_run0Rows.map Grid.ofRows
private theorem box18909_10_gram170_run0_eq : (box18909_10_gram169_left.bind (run row18909Orientation.signs 11 0x312032a5a231a397a195a971a951a195a971a951a195)) = box18909_10_gram170_run0 := by decide +kernel

private theorem box18909_10_gram170_run : box18909_10_gram169_left.bind (run row18909Orientation.signs 11 0x312032a5a231a397a195a971a951a195a971a951a195) = box18909_10_gram170_run0 :=
  box18909_10_gram170_run0_eq

def box18909_10_gram170 : Tree 12 := .close 11 0x312032a5a231a397a195a971a951a195a971a951a195
private theorem box18909_10_gram170_checked : box18909_10_gram170.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram169_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram170_run (by decide +kernel)

private def box18909_10_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram169_right.bind (run row18909Orientation.signs 3 0x312032952195))).map Grid.toRows)
private def box18909_10_gram171_run0 : Option (Grid 12) := box18909_10_gram171_run0Rows.map Grid.ofRows
private theorem box18909_10_gram171_run0_eq : (box18909_10_gram169_right.bind (run row18909Orientation.signs 3 0x312032952195)) = box18909_10_gram171_run0 := by decide +kernel

private theorem box18909_10_gram171_run : box18909_10_gram169_right.bind (run row18909Orientation.signs 3 0x312032952195) = box18909_10_gram171_run0 :=
  box18909_10_gram171_run0_eq

def box18909_10_gram171 : Tree 12 := .close 3 0x312032952195
private theorem box18909_10_gram171_checked : box18909_10_gram171.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram169_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram171_run (by decide +kernel)

def box18909_10_gram169 : Tree 12 := .split 4 0x9130903191309031 5 9 (156176349724085) box18909_10_gram170 box18909_10_gram171
private theorem box18909_10_gram169_checked : box18909_10_gram169.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram167_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram169_run box18909_10_gram169_left_eq box18909_10_gram169_right_eq box18909_10_gram170_checked box18909_10_gram171_checked

def box18909_10_gram167 : Tree 12 := .split 1 0xa971 3 9 (-145937710118478) box18909_10_gram168 box18909_10_gram169
private theorem box18909_10_gram167_checked : box18909_10_gram167.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram161_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram167_run box18909_10_gram167_left_eq box18909_10_gram167_right_eq box18909_10_gram168_checked box18909_10_gram169_checked

def box18909_10_gram161 : Tree 12 := .split 0 0x0 1 9 (73653652740997) box18909_10_gram162 box18909_10_gram167
private theorem box18909_10_gram161_checked : box18909_10_gram161.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram143_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram161_run box18909_10_gram161_left_eq box18909_10_gram161_right_eq box18909_10_gram162_checked box18909_10_gram167_checked

def box18909_10_gram143 : Tree 12 := .split 2 0x63979083 5 9 (128229147663349) box18909_10_gram144 box18909_10_gram161
theorem box18909_10_gram143_checked : box18909_10_gram143.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram142_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram143_run box18909_10_gram143_left_eq box18909_10_gram143_right_eq box18909_10_gram144_checked box18909_10_gram161_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
