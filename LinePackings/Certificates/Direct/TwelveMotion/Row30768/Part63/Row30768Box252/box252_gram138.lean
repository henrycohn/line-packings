module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part63.Row30768Box252.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part63.Row30768Box252.Bounds

/-! # Motion replay on coherence interval 252
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box252_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram118_right.bind (run (encodedSigns sides) 12 0x63818061a73165316310a985a86381636021213073106310))).map Grid.toRows)
private def box252_gram138_run0 : Option (Grid 12) := box252_gram138_run0Rows.map Grid.ofRows
private theorem box252_gram138_run0_eq : (box252_gram118_right.bind (run (encodedSigns sides) 12 0x63818061a73165316310a985a86381636021213073106310)) = box252_gram138_run0 := by decide +kernel

private theorem box252_gram138_run : box252_gram118_right.bind (run (encodedSigns sides) 12 0x63818061a73165316310a985a86381636021213073106310) = box252_gram138_run0 :=
  box252_gram138_run0_eq

private def box252_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram138_run0 0 0 3 5 (-82545135379608) false).map Grid.toRows)
private def box252_gram138_left : Option (Grid 12) := box252_gram138_leftRows.map Grid.ofRows
private theorem box252_gram138_left_eq : splitChild? (encodedSigns sides) box252_gram138_run0 0 0 3 5 (-82545135379608) false = box252_gram138_left := by decide +kernel

private def box252_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram138_run0 0 0 3 5 (-82545135379608) true).map Grid.toRows)
private def box252_gram138_right : Option (Grid 12) := box252_gram138_rightRows.map Grid.ofRows
private theorem box252_gram138_right_eq : splitChild? (encodedSigns sides) box252_gram138_run0 0 0 3 5 (-82545135379608) true = box252_gram138_right := by decide +kernel

private def box252_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram138_left.bind (run (encodedSigns sides) 12 0x3281216332813210216332813210216332812163a1533281))).map Grid.toRows)
private def box252_gram139_run0 : Option (Grid 12) := box252_gram139_run0Rows.map Grid.ofRows
private theorem box252_gram139_run0_eq : (box252_gram138_left.bind (run (encodedSigns sides) 12 0x3281216332813210216332813210216332812163a1533281)) = box252_gram139_run0 := by decide +kernel

private theorem box252_gram139_run : box252_gram138_left.bind (run (encodedSigns sides) 12 0x3281216332813210216332813210216332812163a1533281) = box252_gram139_run0 :=
  box252_gram139_run0_eq

private def box252_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram139_run0 0 0 1 3 (102866457713183) false).map Grid.toRows)
private def box252_gram139_left : Option (Grid 12) := box252_gram139_leftRows.map Grid.ofRows
private theorem box252_gram139_left_eq : splitChild? (encodedSigns sides) box252_gram139_run0 0 0 1 3 (102866457713183) false = box252_gram139_left := by decide +kernel

private def box252_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram139_run0 0 0 1 3 (102866457713183) true).map Grid.toRows)
private def box252_gram139_right : Option (Grid 12) := box252_gram139_rightRows.map Grid.ofRows
private theorem box252_gram139_right_eq : splitChild? (encodedSigns sides) box252_gram139_run0 0 0 1 3 (102866457713183) true = box252_gram139_right := by decide +kernel

private def box252_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram139_left.bind (run (encodedSigns sides) 32 0x4097a574216370623281a731763175909450754073103210216370623281763173103210216370623281763171a421633281a7317310321071a484632163706264517631a75075407310321073a471a45061603140317590a750754065a843a691839083a86381632163638132815061a541a03180314031321065a8a18681632163435186316531603163103210))).map Grid.toRows)
private def box252_gram140_run0 : Option (Grid 12) := box252_gram140_run0Rows.map Grid.ofRows
private theorem box252_gram140_run0_eq : (box252_gram139_left.bind (run (encodedSigns sides) 32 0x4097a574216370623281a731763175909450754073103210216370623281763173103210216370623281763171a421633281a7317310321071a484632163706264517631a75075407310321073a471a45061603140317590a750754065a843a691839083a86381632163638132815061a541a03180314031321065a8a18681632163435186316531603163103210)) = box252_gram140_run0 := by decide +kernel

private def box252_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram140_run0.bind (run (encodedSigns sides) 32 0x4097a574216370623281a731763175909450754073103210216370623281763173103210216370623281763171a421633281a7317310321071a484632163706264517631a75075407310321073a4))).map Grid.toRows)
private def box252_gram140_run32 : Option (Grid 12) := box252_gram140_run32Rows.map Grid.ofRows
private theorem box252_gram140_run32_eq : (box252_gram140_run0.bind (run (encodedSigns sides) 32 0x4097a574216370623281a731763175909450754073103210216370623281763173103210216370623281763171a421633281a7317310321071a484632163706264517631a75075407310321073a4)) = box252_gram140_run32 := by decide +kernel

private def box252_gram140_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram140_run32.bind (run (encodedSigns sides) 7 0x4097a574216370623281a7317631))).map Grid.toRows)
private def box252_gram140_run64 : Option (Grid 12) := box252_gram140_run64Rows.map Grid.ofRows
private theorem box252_gram140_run64_eq : (box252_gram140_run32.bind (run (encodedSigns sides) 7 0x4097a574216370623281a7317631)) = box252_gram140_run64 := by decide +kernel

private theorem box252_gram140_run : box252_gram139_left.bind (run (encodedSigns sides) 71 0x4097a574216370623281a731763175909450754073103210216370623281763173103210216370623281763171a421633281a7317310321071a484632163706264517631a75075407310321073a471a45061603140317590a750754065a843a691839083a86381632163638132815061a541a03180314031321065a8a18681632163435186316531603163103210) = box252_gram140_run64 :=
  run_from_eq (encodedSigns sides) 32 39 0x4097a574216370623281a731763175909450754073103210216370623281763173103210216370623281763171a421633281a7317310321071a484632163706264517631a75075407310321073a471a45061603140317590a750754065a843a691839083a86381632163638132815061a541a03180314031321065a8a18681632163435186316531603163103210 box252_gram140_run0_eq (run_from_eq (encodedSigns sides) 32 7 0x4097a574216370623281a731763175909450754073103210216370623281763173103210216370623281763171a421633281a7317310321071a484632163706264517631a75075407310321073a4 box252_gram140_run32_eq (box252_gram140_run64_eq))

private def box252_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram140_run64 0 0 3 5 (-91251689142817) false).map Grid.toRows)
private def box252_gram140_left : Option (Grid 12) := box252_gram140_leftRows.map Grid.ofRows
private theorem box252_gram140_left_eq : splitChild? (encodedSigns sides) box252_gram140_run64 0 0 3 5 (-91251689142817) false = box252_gram140_left := by decide +kernel

private def box252_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram140_run64 0 0 3 5 (-91251689142817) true).map Grid.toRows)
private def box252_gram140_right : Option (Grid 12) := box252_gram140_rightRows.map Grid.ofRows
private theorem box252_gram140_right_eq : splitChild? (encodedSigns sides) box252_gram140_run64 0 0 3 5 (-91251689142817) true = box252_gram140_right := by decide +kernel

private def box252_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram140_left.bind (run (encodedSigns sides) 32 0x908398538053809290429271534150414231403121304310429740979785948571a487939283908384639853a15391538053706232817651645143516531872121303210))).map Grid.toRows)
private def box252_gram141_run0 : Option (Grid 12) := box252_gram141_run0Rows.map Grid.ofRows
private theorem box252_gram141_run0_eq : (box252_gram140_left.bind (run (encodedSigns sides) 32 0x908398538053809290429271534150414231403121304310429740979785948571a487939283908384639853a15391538053706232817651645143516531872121303210)) = box252_gram141_run0 := by decide +kernel

private def box252_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram141_run0.bind (run (encodedSigns sides) 2 0x90839853))).map Grid.toRows)
private def box252_gram141_run32 : Option (Grid 12) := box252_gram141_run32Rows.map Grid.ofRows
private theorem box252_gram141_run32_eq : (box252_gram141_run0.bind (run (encodedSigns sides) 2 0x90839853)) = box252_gram141_run32 := by decide +kernel

private theorem box252_gram141_run : box252_gram140_left.bind (run (encodedSigns sides) 34 0x908398538053809290429271534150414231403121304310429740979785948571a487939283908384639853a15391538053706232817651645143516531872121303210) = box252_gram141_run32 :=
  run_from_eq (encodedSigns sides) 32 2 0x908398538053809290429271534150414231403121304310429740979785948571a487939283908384639853a15391538053706232817651645143516531872121303210 box252_gram141_run0_eq (box252_gram141_run32_eq)

def box252_gram141 : Tree 12 := .close 34 0x908398538053809290429271534150414231403121304310429740979785948571a487939283908384639853a15391538053706232817651645143516531872121303210
private theorem box252_gram141_checked : box252_gram141.checkToFrom (encodedSigns sides) (finish box252Bounds) box252_gram140_left = true :=
  Tree.checkToFrom_close_eq box252_gram141_run (by decide +kernel)

private def box252_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram140_right.bind (run (encodedSigns sides) 32 0x731073bab3a9a9b7b386715497a3a793a9537082b891b87187217590917075402130731087ba4097b18673a5a5747154a893a7939083a95380537062b8913281b87150617631872175909170975094507540213073104097b19673a5948571a4a574a7939683658390832163a9539853915380537062b89132817631759091709750754073103210))).map Grid.toRows)
private def box252_gram142_run0 : Option (Grid 12) := box252_gram142_run0Rows.map Grid.ofRows
private theorem box252_gram142_run0_eq : (box252_gram140_right.bind (run (encodedSigns sides) 32 0x731073bab3a9a9b7b386715497a3a793a9537082b891b87187217590917075402130731087ba4097b18673a5a5747154a893a7939083a95380537062b8913281b87150617631872175909170975094507540213073104097b19673a5948571a4a574a7939683658390832163a9539853915380537062b89132817631759091709750754073103210)) = box252_gram142_run0 := by decide +kernel

private def box252_gram142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram142_run0.bind (run (encodedSigns sides) 32 0x731073bab3a9a9b7b386715497a3a793a9537082b891b87187217590917075402130731087ba4097b18673a5a5747154a893a7939083a95380537062b8913281b871506176318721))).map Grid.toRows)
private def box252_gram142_run32 : Option (Grid 12) := box252_gram142_run32Rows.map Grid.ofRows
private theorem box252_gram142_run32_eq : (box252_gram142_run0.bind (run (encodedSigns sides) 32 0x731073bab3a9a9b7b386715497a3a793a9537082b891b87187217590917075402130731087ba4097b18673a5a5747154a893a7939083a95380537062b8913281b871506176318721)) = box252_gram142_run32 := by decide +kernel

private def box252_gram142_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram142_run32.bind (run (encodedSigns sides) 4 0x731073bab3a9a9b7))).map Grid.toRows)
private def box252_gram142_run64 : Option (Grid 12) := box252_gram142_run64Rows.map Grid.ofRows
private theorem box252_gram142_run64_eq : (box252_gram142_run32.bind (run (encodedSigns sides) 4 0x731073bab3a9a9b7)) = box252_gram142_run64 := by decide +kernel

private theorem box252_gram142_run : box252_gram140_right.bind (run (encodedSigns sides) 68 0x731073bab3a9a9b7b386715497a3a793a9537082b891b87187217590917075402130731087ba4097b18673a5a5747154a893a7939083a95380537062b8913281b87150617631872175909170975094507540213073104097b19673a5948571a4a574a7939683658390832163a9539853915380537062b89132817631759091709750754073103210) = box252_gram142_run64 :=
  run_from_eq (encodedSigns sides) 32 36 0x731073bab3a9a9b7b386715497a3a793a9537082b891b87187217590917075402130731087ba4097b18673a5a5747154a893a7939083a95380537062b8913281b87150617631872175909170975094507540213073104097b19673a5948571a4a574a7939683658390832163a9539853915380537062b89132817631759091709750754073103210 box252_gram142_run0_eq (run_from_eq (encodedSigns sides) 32 4 0x731073bab3a9a9b7b386715497a3a793a9537082b891b87187217590917075402130731087ba4097b18673a5a5747154a893a7939083a95380537062b8913281b871506176318721 box252_gram142_run32_eq (box252_gram142_run64_eq))

def box252_gram142 : Tree 12 := .close 68 0x731073bab3a9a9b7b386715497a3a793a9537082b891b87187217590917075402130731087ba4097b18673a5a5747154a893a7939083a95380537062b8913281b87150617631872175909170975094507540213073104097b19673a5948571a4a574a7939683658390832163a9539853915380537062b89132817631759091709750754073103210
private theorem box252_gram142_checked : box252_gram142.checkToFrom (encodedSigns sides) (finish box252Bounds) box252_gram140_right = true :=
  Tree.checkToFrom_close_eq box252_gram142_run (by decide +kernel)

def box252_gram140 : Tree 12 := .split 71 0x4097a574216370623281a731763175909450754073103210216370623281763173103210216370623281763171a421633281a7317310321071a484632163706264517631a75075407310321073a471a45061603140317590a750754065a843a691839083a86381632163638132815061a541a03180314031321065a8a18681632163435186316531603163103210 3 5 (-91251689142817) box252_gram141 box252_gram142
private theorem box252_gram140_checked : box252_gram140.checkToFrom (encodedSigns sides) (finish box252Bounds) box252_gram139_left = true :=
  Tree.checkToFrom_split_eq box252_gram140_run box252_gram140_left_eq box252_gram140_right_eq box252_gram141_checked box252_gram142_checked

private def box252_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram139_right.bind (run (encodedSigns sides) 6 0x638263813261863121306310))).map Grid.toRows)
private def box252_gram143_run0 : Option (Grid 12) := box252_gram143_run0Rows.map Grid.ofRows
private theorem box252_gram143_run0_eq : (box252_gram139_right.bind (run (encodedSigns sides) 6 0x638263813261863121306310)) = box252_gram143_run0 := by decide +kernel

private theorem box252_gram143_run : box252_gram139_right.bind (run (encodedSigns sides) 6 0x638263813261863121306310) = box252_gram143_run0 :=
  box252_gram143_run0_eq

def box252_gram143 : Tree 12 := .close 6 0x638263813261863121306310
private theorem box252_gram143_checked : box252_gram143.checkToFrom (encodedSigns sides) (finish box252Bounds) box252_gram139_right = true :=
  Tree.checkToFrom_close_eq box252_gram143_run (by decide +kernel)

def box252_gram139 : Tree 12 := .split 12 0x3281216332813210216332813210216332812163a1533281 1 3 (102866457713183) box252_gram140 box252_gram143
private theorem box252_gram139_checked : box252_gram139.checkToFrom (encodedSigns sides) (finish box252Bounds) box252_gram138_left = true :=
  Tree.checkToFrom_split_eq box252_gram139_run box252_gram139_left_eq box252_gram139_right_eq box252_gram140_checked box252_gram143_checked

private def box252_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram138_right.bind (run (encodedSigns sides) 14 0x328121633281321021633281321021633281216343a6328164516583))).map Grid.toRows)
private def box252_gram144_run0 : Option (Grid 12) := box252_gram144_run0Rows.map Grid.ofRows
private theorem box252_gram144_run0_eq : (box252_gram138_right.bind (run (encodedSigns sides) 14 0x328121633281321021633281321021633281216343a6328164516583)) = box252_gram144_run0 := by decide +kernel

private theorem box252_gram144_run : box252_gram138_right.bind (run (encodedSigns sides) 14 0x328121633281321021633281321021633281216343a6328164516583) = box252_gram144_run0 :=
  box252_gram144_run0_eq

private def box252_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram144_run0 0 0 1 3 (102866457713183) false).map Grid.toRows)
private def box252_gram144_left : Option (Grid 12) := box252_gram144_leftRows.map Grid.ofRows
private theorem box252_gram144_left_eq : splitChild? (encodedSigns sides) box252_gram144_run0 0 0 1 3 (102866457713183) false = box252_gram144_left := by decide +kernel

private def box252_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram144_run0 0 0 1 3 (102866457713183) true).map Grid.toRows)
private def box252_gram144_right : Option (Grid 12) := box252_gram144_rightRows.map Grid.ofRows
private theorem box252_gram144_right_eq : splitChild? (encodedSigns sides) box252_gram144_run0 0 0 1 3 (102866457713183) true = box252_gram144_right := by decide +kernel

private def box252_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram144_left.bind (run (encodedSigns sides) 32 0x31a4a174a17371307310715470627541a731763175907540a1307130731073a4a07471547643a1437062763175907540731071547643706275907540731043a673a471a476437062a731763164314031731043a673a471a4a143706276316431a750754043a673a4a1637643a04370627631643140317590731043a673a4a5646583908370626381a73176316431a031803143a673a4a1638163435165316431603150316310))).map Grid.toRows)
private def box252_gram145_run0 : Option (Grid 12) := box252_gram145_run0Rows.map Grid.ofRows
private theorem box252_gram145_run0_eq : (box252_gram144_left.bind (run (encodedSigns sides) 32 0x31a4a174a17371307310715470627541a731763175907540a1307130731073a4a07471547643a1437062763175907540731071547643706275907540731043a673a471a476437062a731763164314031731043a673a471a4a143706276316431a750754043a673a4a1637643a04370627631643140317590731043a673a4a5646583908370626381a73176316431a031803143a673a4a1638163435165316431603150316310)) = box252_gram145_run0 := by decide +kernel

private def box252_gram145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram145_run0.bind (run (encodedSigns sides) 32 0x31a4a174a17371307310715470627541a731763175907540a1307130731073a4a07471547643a1437062763175907540731071547643706275907540731043a673a471a476437062a731763164314031731043a673a471a4a143706276316431a750754043a6))).map Grid.toRows)
private def box252_gram145_run32 : Option (Grid 12) := box252_gram145_run32Rows.map Grid.ofRows
private theorem box252_gram145_run32_eq : (box252_gram145_run0.bind (run (encodedSigns sides) 32 0x31a4a174a17371307310715470627541a731763175907540a1307130731073a4a07471547643a1437062763175907540731071547643706275907540731043a673a471a476437062a731763164314031731043a673a471a4a143706276316431a750754043a6)) = box252_gram145_run32 := by decide +kernel

private def box252_gram145_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram145_run32.bind (run (encodedSigns sides) 19 0x31a4a174a17371307310715470627541a731763175907540a1307130731073a4a07471547643))).map Grid.toRows)
private def box252_gram145_run64 : Option (Grid 12) := box252_gram145_run64Rows.map Grid.ofRows
private theorem box252_gram145_run64_eq : (box252_gram145_run32.bind (run (encodedSigns sides) 19 0x31a4a174a17371307310715470627541a731763175907540a1307130731073a4a07471547643)) = box252_gram145_run64 := by decide +kernel

private theorem box252_gram145_run : box252_gram144_left.bind (run (encodedSigns sides) 83 0x31a4a174a17371307310715470627541a731763175907540a1307130731073a4a07471547643a1437062763175907540731071547643706275907540731043a673a471a476437062a731763164314031731043a673a471a4a143706276316431a750754043a673a4a1637643a04370627631643140317590731043a673a4a5646583908370626381a73176316431a031803143a673a4a1638163435165316431603150316310) = box252_gram145_run64 :=
  run_from_eq (encodedSigns sides) 32 51 0x31a4a174a17371307310715470627541a731763175907540a1307130731073a4a07471547643a1437062763175907540731071547643706275907540731043a673a471a476437062a731763164314031731043a673a471a4a143706276316431a750754043a673a4a1637643a04370627631643140317590731043a673a4a5646583908370626381a73176316431a031803143a673a4a1638163435165316431603150316310 box252_gram145_run0_eq (run_from_eq (encodedSigns sides) 32 19 0x31a4a174a17371307310715470627541a731763175907540a1307130731073a4a07471547643a1437062763175907540731071547643706275907540731043a673a471a476437062a731763164314031731043a673a471a4a143706276316431a750754043a6 box252_gram145_run32_eq (box252_gram145_run64_eq))

def box252_gram145 : Tree 12 := .close 83 0x31a4a174a17371307310715470627541a731763175907540a1307130731073a4a07471547643a1437062763175907540731071547643706275907540731043a673a471a476437062a731763164314031731043a673a471a4a143706276316431a750754043a673a4a1637643a04370627631643140317590731043a673a4a5646583908370626381a73176316431a031803143a673a4a1638163435165316431603150316310
private theorem box252_gram145_checked : box252_gram145.checkToFrom (encodedSigns sides) (finish box252Bounds) box252_gram144_left = true :=
  Tree.checkToFrom_close_eq box252_gram145_run (by decide +kernel)

private def box252_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram144_right.bind (run (encodedSigns sides) 6 0x638263813261863121306310))).map Grid.toRows)
private def box252_gram146_run0 : Option (Grid 12) := box252_gram146_run0Rows.map Grid.ofRows
private theorem box252_gram146_run0_eq : (box252_gram144_right.bind (run (encodedSigns sides) 6 0x638263813261863121306310)) = box252_gram146_run0 := by decide +kernel

private theorem box252_gram146_run : box252_gram144_right.bind (run (encodedSigns sides) 6 0x638263813261863121306310) = box252_gram146_run0 :=
  box252_gram146_run0_eq

def box252_gram146 : Tree 12 := .close 6 0x638263813261863121306310
private theorem box252_gram146_checked : box252_gram146.checkToFrom (encodedSigns sides) (finish box252Bounds) box252_gram144_right = true :=
  Tree.checkToFrom_close_eq box252_gram146_run (by decide +kernel)

def box252_gram144 : Tree 12 := .split 14 0x328121633281321021633281321021633281216343a6328164516583 1 3 (102866457713183) box252_gram145 box252_gram146
private theorem box252_gram144_checked : box252_gram144.checkToFrom (encodedSigns sides) (finish box252Bounds) box252_gram138_right = true :=
  Tree.checkToFrom_split_eq box252_gram144_run box252_gram144_left_eq box252_gram144_right_eq box252_gram145_checked box252_gram146_checked

def box252_gram138 : Tree 12 := .split 12 0x63818061a73165316310a985a86381636021213073106310 3 5 (-82545135379608) box252_gram139 box252_gram144
theorem box252_gram138_checked : box252_gram138.checkToFrom (encodedSigns sides) (finish box252Bounds) box252_gram118_right = true :=
  Tree.checkToFrom_split_eq box252_gram138_run box252_gram138_left_eq box252_gram138_right_eq box252_gram139_checked box252_gram144_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
