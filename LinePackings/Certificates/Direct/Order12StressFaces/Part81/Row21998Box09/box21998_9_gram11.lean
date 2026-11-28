module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box09.Bounds

/-! # Gram checks for row 21998 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21998_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram3_right.bind (run row21998Orientation.signs 3 0x712082308410))).map Grid.toRows)
private def box21998_9_gram11_run0 : Option (Grid 12) := box21998_9_gram11_run0Rows.map Grid.ofRows
private theorem box21998_9_gram11_run0_eq : (box21998_9_gram3_right.bind (run row21998Orientation.signs 3 0x712082308410)) = box21998_9_gram11_run0 := by decide +kernel

private theorem box21998_9_gram11_run : box21998_9_gram3_right.bind (run row21998Orientation.signs 3 0x712082308410) = box21998_9_gram11_run0 :=
  box21998_9_gram11_run0_eq

private def box21998_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_9_gram11_run0 0 0 2 8 (71835484213204) false).map Grid.toRows)
private def box21998_9_gram11_left : Option (Grid 12) := box21998_9_gram11_leftRows.map Grid.ofRows
private theorem box21998_9_gram11_left_eq : splitChild? row21998Orientation.signs box21998_9_gram11_run0 0 0 2 8 (71835484213204) false = box21998_9_gram11_left := by decide +kernel

private def box21998_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_9_gram11_run0 0 0 2 8 (71835484213204) true).map Grid.toRows)
private def box21998_9_gram11_right : Option (Grid 12) := box21998_9_gram11_rightRows.map Grid.ofRows
private theorem box21998_9_gram11_right_eq : splitChild? row21998Orientation.signs box21998_9_gram11_run0 0 0 2 8 (71835484213204) true = box21998_9_gram11_right := by decide +kernel

private def box21998_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram11_left.bind (run row21998Orientation.signs 12 0x739897837398978373989783739897839180908373828032))).map Grid.toRows)
private def box21998_9_gram12_run0 : Option (Grid 12) := box21998_9_gram12_run0Rows.map Grid.ofRows
private theorem box21998_9_gram12_run0_eq : (box21998_9_gram11_left.bind (run row21998Orientation.signs 12 0x739897837398978373989783739897839180908373828032)) = box21998_9_gram12_run0 := by decide +kernel

private theorem box21998_9_gram12_run : box21998_9_gram11_left.bind (run row21998Orientation.signs 12 0x739897837398978373989783739897839180908373828032) = box21998_9_gram12_run0 :=
  box21998_9_gram12_run0_eq

private def box21998_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_9_gram12_run0 0 0 2 8 (51377964990093) false).map Grid.toRows)
private def box21998_9_gram12_left : Option (Grid 12) := box21998_9_gram12_leftRows.map Grid.ofRows
private theorem box21998_9_gram12_left_eq : splitChild? row21998Orientation.signs box21998_9_gram12_run0 0 0 2 8 (51377964990093) false = box21998_9_gram12_left := by decide +kernel

private def box21998_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_9_gram12_run0 0 0 2 8 (51377964990093) true).map Grid.toRows)
private def box21998_9_gram12_right : Option (Grid 12) := box21998_9_gram12_rightRows.map Grid.ofRows
private theorem box21998_9_gram12_right_eq : splitChild? row21998Orientation.signs box21998_9_gram12_run0 0 0 2 8 (51377964990093) true = box21998_9_gram12_right := by decide +kernel

private def box21998_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram12_left.bind (run row21998Orientation.signs 32 0x42b994b7b4a74296b286b7a492b3b2939283b25386b2b682b482b3825382b832b732849174919781947142b0b4a0b690b490719094609130813084ba74ba85b932b9b3987398b4a7a0874296b286b065b793b093928390839573b25365b26582b482b3827382538250826072b832b7328032849174914091978142b0b4a0b6907690b4907490719094609130813085b9b398739884a7a897b0973287a0874296b793b09390839573b253b3826072b832b73280327491409197819281957153717690749071903280218094609130813021307398a89732879083b2537382803240919781719032809460913081307398978390837682738270828032))).map Grid.toRows)
private def box21998_9_gram13_run0 : Option (Grid 12) := box21998_9_gram13_run0Rows.map Grid.ofRows
private theorem box21998_9_gram13_run0_eq : (box21998_9_gram12_left.bind (run row21998Orientation.signs 32 0x42b994b7b4a74296b286b7a492b3b2939283b25386b2b682b482b3825382b832b732849174919781947142b0b4a0b690b490719094609130813084ba74ba85b932b9b3987398b4a7a0874296b286b065b793b093928390839573b25365b26582b482b3827382538250826072b832b7328032849174914091978142b0b4a0b6907690b4907490719094609130813085b9b398739884a7a897b0973287a0874296b793b09390839573b253b3826072b832b73280327491409197819281957153717690749071903280218094609130813021307398a89732879083b2537382803240919781719032809460913081307398978390837682738270828032)) = box21998_9_gram13_run0 := by decide +kernel

private def box21998_9_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram13_run0.bind (run row21998Orientation.signs 32 0x42b994b7b4a74296b286b7a492b3b2939283b25386b2b682b482b3825382b832b732849174919781947142b0b4a0b690b490719094609130813084ba74ba85b932b9b3987398b4a7a0874296b286b065b793b093928390839573b25365b26582b482b3827382538250826072b832b7328032849174914091978142b0b4a0b6907690b4907490719094609130813085b9b398739884a7a897b0973287a0874296b793b09390839573b253b3826072b832b73280327491409197819281))).map Grid.toRows)
private def box21998_9_gram13_run32 : Option (Grid 12) := box21998_9_gram13_run32Rows.map Grid.ofRows
private theorem box21998_9_gram13_run32_eq : (box21998_9_gram13_run0.bind (run row21998Orientation.signs 32 0x42b994b7b4a74296b286b7a492b3b2939283b25386b2b682b482b3825382b832b732849174919781947142b0b4a0b690b490719094609130813084ba74ba85b932b9b3987398b4a7a0874296b286b065b793b093928390839573b25365b26582b482b3827382538250826072b832b7328032849174914091978142b0b4a0b6907690b4907490719094609130813085b9b398739884a7a897b0973287a0874296b793b09390839573b253b3826072b832b73280327491409197819281)) = box21998_9_gram13_run32 := by decide +kernel

private def box21998_9_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram13_run32.bind (run row21998Orientation.signs 32 0x42b994b7b4a74296b286b7a492b3b2939283b25386b2b682b482b3825382b832b732849174919781947142b0b4a0b690b490719094609130813084ba74ba85b932b9b3987398b4a7a0874296b286b065b793b093928390839573b25365b26582b482b3827382538250826072b832b7328032849174914091978142b0))).map Grid.toRows)
private def box21998_9_gram13_run64 : Option (Grid 12) := box21998_9_gram13_run64Rows.map Grid.ofRows
private theorem box21998_9_gram13_run64_eq : (box21998_9_gram13_run32.bind (run row21998Orientation.signs 32 0x42b994b7b4a74296b286b7a492b3b2939283b25386b2b682b482b3825382b832b732849174919781947142b0b4a0b690b490719094609130813084ba74ba85b932b9b3987398b4a7a0874296b286b065b793b093928390839573b25365b26582b482b3827382538250826072b832b7328032849174914091978142b0)) = box21998_9_gram13_run64 := by decide +kernel

private def box21998_9_gram13_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram13_run64.bind (run row21998Orientation.signs 30 0x42b994b7b4a74296b286b7a492b3b2939283b25386b2b682b482b3825382b832b732849174919781947142b0b4a0b690b490719094609130813084ba))).map Grid.toRows)
private def box21998_9_gram13_run96 : Option (Grid 12) := box21998_9_gram13_run96Rows.map Grid.ofRows
private theorem box21998_9_gram13_run96_eq : (box21998_9_gram13_run64.bind (run row21998Orientation.signs 30 0x42b994b7b4a74296b286b7a492b3b2939283b25386b2b682b482b3825382b832b732849174919781947142b0b4a0b690b490719094609130813084ba)) = box21998_9_gram13_run96 := by decide +kernel

private theorem box21998_9_gram13_run : box21998_9_gram12_left.bind (run row21998Orientation.signs 126 0x42b994b7b4a74296b286b7a492b3b2939283b25386b2b682b482b3825382b832b732849174919781947142b0b4a0b690b490719094609130813084ba74ba85b932b9b3987398b4a7a0874296b286b065b793b093928390839573b25365b26582b482b3827382538250826072b832b7328032849174914091978142b0b4a0b6907690b4907490719094609130813085b9b398739884a7a897b0973287a0874296b793b09390839573b253b3826072b832b73280327491409197819281957153717690749071903280218094609130813021307398a89732879083b2537382803240919781719032809460913081307398978390837682738270828032) = box21998_9_gram13_run96 :=
  run_from_eq row21998Orientation.signs 32 94 0x42b994b7b4a74296b286b7a492b3b2939283b25386b2b682b482b3825382b832b732849174919781947142b0b4a0b690b490719094609130813084ba74ba85b932b9b3987398b4a7a0874296b286b065b793b093928390839573b25365b26582b482b3827382538250826072b832b7328032849174914091978142b0b4a0b6907690b4907490719094609130813085b9b398739884a7a897b0973287a0874296b793b09390839573b253b3826072b832b73280327491409197819281957153717690749071903280218094609130813021307398a89732879083b2537382803240919781719032809460913081307398978390837682738270828032 box21998_9_gram13_run0_eq (run_from_eq row21998Orientation.signs 32 62 0x42b994b7b4a74296b286b7a492b3b2939283b25386b2b682b482b3825382b832b732849174919781947142b0b4a0b690b490719094609130813084ba74ba85b932b9b3987398b4a7a0874296b286b065b793b093928390839573b25365b26582b482b3827382538250826072b832b7328032849174914091978142b0b4a0b6907690b4907490719094609130813085b9b398739884a7a897b0973287a0874296b793b09390839573b253b3826072b832b73280327491409197819281 box21998_9_gram13_run32_eq (run_from_eq row21998Orientation.signs 32 30 0x42b994b7b4a74296b286b7a492b3b2939283b25386b2b682b482b3825382b832b732849174919781947142b0b4a0b690b490719094609130813084ba74ba85b932b9b3987398b4a7a0874296b286b065b793b093928390839573b25365b26582b482b3827382538250826072b832b7328032849174914091978142b0 box21998_9_gram13_run64_eq (box21998_9_gram13_run96_eq)))

def box21998_9_gram13 : Tree 12 := .close 126 0x42b994b7b4a74296b286b7a492b3b2939283b25386b2b682b482b3825382b832b732849174919781947142b0b4a0b690b490719094609130813084ba74ba85b932b9b3987398b4a7a0874296b286b065b793b093928390839573b25365b26582b482b3827382538250826072b832b7328032849174914091978142b0b4a0b6907690b4907490719094609130813085b9b398739884a7a897b0973287a0874296b793b09390839573b253b3826072b832b73280327491409197819281957153717690749071903280218094609130813021307398a89732879083b2537382803240919781719032809460913081307398978390837682738270828032
private theorem box21998_9_gram13_checked : box21998_9_gram13.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box21998_9_gram13_run (by decide +kernel)

private def box21998_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram12_right.bind (run row21998Orientation.signs 8 0x71909781719091309180908370828032))).map Grid.toRows)
private def box21998_9_gram14_run0 : Option (Grid 12) := box21998_9_gram14_run0Rows.map Grid.ofRows
private theorem box21998_9_gram14_run0_eq : (box21998_9_gram12_right.bind (run row21998Orientation.signs 8 0x71909781719091309180908370828032)) = box21998_9_gram14_run0 := by decide +kernel

private theorem box21998_9_gram14_run : box21998_9_gram12_right.bind (run row21998Orientation.signs 8 0x71909781719091309180908370828032) = box21998_9_gram14_run0 :=
  box21998_9_gram14_run0_eq

private def box21998_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_9_gram14_run0 0 0 0 8 (181485678626684) false).map Grid.toRows)
private def box21998_9_gram14_left : Option (Grid 12) := box21998_9_gram14_leftRows.map Grid.ofRows
private theorem box21998_9_gram14_left_eq : splitChild? row21998Orientation.signs box21998_9_gram14_run0 0 0 0 8 (181485678626684) false = box21998_9_gram14_left := by decide +kernel

private def box21998_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_9_gram14_run0 0 0 0 8 (181485678626684) true).map Grid.toRows)
private def box21998_9_gram14_right : Option (Grid 12) := box21998_9_gram14_rightRows.map Grid.ofRows
private theorem box21998_9_gram14_right_eq : splitChild? row21998Orientation.signs box21998_9_gram14_run0 0 0 0 8 (181485678626684) true = box21998_9_gram14_right := by decide +kernel

private def box21998_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram14_left.bind (run row21998Orientation.signs 24 0x4091978171909460739840917690946040919781b05171909460b198b832409194609130b0939083b253978132808130))).map Grid.toRows)
private def box21998_9_gram15_run0 : Option (Grid 12) := box21998_9_gram15_run0Rows.map Grid.ofRows
private theorem box21998_9_gram15_run0_eq : (box21998_9_gram14_left.bind (run row21998Orientation.signs 24 0x4091978171909460739840917690946040919781b05171909460b198b832409194609130b0939083b253978132808130)) = box21998_9_gram15_run0 := by decide +kernel

private theorem box21998_9_gram15_run : box21998_9_gram14_left.bind (run row21998Orientation.signs 24 0x4091978171909460739840917690946040919781b05171909460b198b832409194609130b0939083b253978132808130) = box21998_9_gram15_run0 :=
  box21998_9_gram15_run0_eq

private def box21998_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_9_gram15_run0 0 0 2 8 (61606724601648) false).map Grid.toRows)
private def box21998_9_gram15_left : Option (Grid 12) := box21998_9_gram15_leftRows.map Grid.ofRows
private theorem box21998_9_gram15_left_eq : splitChild? row21998Orientation.signs box21998_9_gram15_run0 0 0 2 8 (61606724601648) false = box21998_9_gram15_left := by decide +kernel

private def box21998_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_9_gram15_run0 0 0 2 8 (61606724601648) true).map Grid.toRows)
private def box21998_9_gram15_right : Option (Grid 12) := box21998_9_gram15_rightRows.map Grid.ofRows
private theorem box21998_9_gram15_right_eq : splitChild? row21998Orientation.signs box21998_9_gram15_run0 0 0 2 8 (61606724601648) true = box21998_9_gram15_right := by decide +kernel

private def box21998_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram15_left.bind (run row21998Orientation.signs 32 0x73b5b7a4749197817190b460946074bab4a7b793b392b092b682b4826072b7328491749140919781b6907190946074ba42969283b2537682738270826082b732b49032809460))).map Grid.toRows)
private def box21998_9_gram16_run0 : Option (Grid 12) := box21998_9_gram16_run0Rows.map Grid.ofRows
private theorem box21998_9_gram16_run0_eq : (box21998_9_gram15_left.bind (run row21998Orientation.signs 32 0x73b5b7a4749197817190b460946074bab4a7b793b392b092b682b4826072b7328491749140919781b6907190946074ba42969283b2537682738270826082b732b49032809460)) = box21998_9_gram16_run0 := by decide +kernel

private def box21998_9_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram16_run0.bind (run row21998Orientation.signs 3 0x73b5b7a47491))).map Grid.toRows)
private def box21998_9_gram16_run32 : Option (Grid 12) := box21998_9_gram16_run32Rows.map Grid.ofRows
private theorem box21998_9_gram16_run32_eq : (box21998_9_gram16_run0.bind (run row21998Orientation.signs 3 0x73b5b7a47491)) = box21998_9_gram16_run32 := by decide +kernel

private theorem box21998_9_gram16_run : box21998_9_gram15_left.bind (run row21998Orientation.signs 35 0x73b5b7a4749197817190b460946074bab4a7b793b392b092b682b4826072b7328491749140919781b6907190946074ba42969283b2537682738270826082b732b49032809460) = box21998_9_gram16_run32 :=
  run_from_eq row21998Orientation.signs 32 3 0x73b5b7a4749197817190b460946074bab4a7b793b392b092b682b4826072b7328491749140919781b6907190946074ba42969283b2537682738270826082b732b49032809460 box21998_9_gram16_run0_eq (box21998_9_gram16_run32_eq)

def box21998_9_gram16 : Tree 12 := .close 35 0x73b5b7a4749197817190b460946074bab4a7b793b392b092b682b4826072b7328491749140919781b6907190946074ba42969283b2537682738270826082b732b49032809460
private theorem box21998_9_gram16_checked : box21998_9_gram16.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram15_left = true :=
  Tree.checkToFrom_close_eq box21998_9_gram16_run (by decide +kernel)

private def box21998_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram15_right.bind (run row21998Orientation.signs 32 0x80747064768284728491409142b086907490946074bab4a74296b0926072b73240919781b790b49074907190946074ba9283b2537682738270826082b7324091b49032809460))).map Grid.toRows)
private def box21998_9_gram17_run0 : Option (Grid 12) := box21998_9_gram17_run0Rows.map Grid.ofRows
private theorem box21998_9_gram17_run0_eq : (box21998_9_gram15_right.bind (run row21998Orientation.signs 32 0x80747064768284728491409142b086907490946074bab4a74296b0926072b73240919781b790b49074907190946074ba9283b2537682738270826082b7324091b49032809460)) = box21998_9_gram17_run0 := by decide +kernel

private def box21998_9_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram17_run0.bind (run row21998Orientation.signs 3 0x807470647682))).map Grid.toRows)
private def box21998_9_gram17_run32 : Option (Grid 12) := box21998_9_gram17_run32Rows.map Grid.ofRows
private theorem box21998_9_gram17_run32_eq : (box21998_9_gram17_run0.bind (run row21998Orientation.signs 3 0x807470647682)) = box21998_9_gram17_run32 := by decide +kernel

private theorem box21998_9_gram17_run : box21998_9_gram15_right.bind (run row21998Orientation.signs 35 0x80747064768284728491409142b086907490946074bab4a74296b0926072b73240919781b790b49074907190946074ba9283b2537682738270826082b7324091b49032809460) = box21998_9_gram17_run32 :=
  run_from_eq row21998Orientation.signs 32 3 0x80747064768284728491409142b086907490946074bab4a74296b0926072b73240919781b790b49074907190946074ba9283b2537682738270826082b7324091b49032809460 box21998_9_gram17_run0_eq (box21998_9_gram17_run32_eq)

def box21998_9_gram17 : Tree 12 := .close 35 0x80747064768284728491409142b086907490946074bab4a74296b0926072b73240919781b790b49074907190946074ba9283b2537682738270826082b7324091b49032809460
private theorem box21998_9_gram17_checked : box21998_9_gram17.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram15_right = true :=
  Tree.checkToFrom_close_eq box21998_9_gram17_run (by decide +kernel)

def box21998_9_gram15 : Tree 12 := .split 24 0x4091978171909460739840917690946040919781b05171909460b198b832409194609130b0939083b253978132808130 2 8 (61606724601648) box21998_9_gram16 box21998_9_gram17
private theorem box21998_9_gram15_checked : box21998_9_gram15.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram14_left = true :=
  Tree.checkToFrom_split_eq box21998_9_gram15_run box21998_9_gram15_left_eq box21998_9_gram15_right_eq box21998_9_gram16_checked box21998_9_gram17_checked

private def box21998_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram14_right.bind (run row21998Orientation.signs 32 0x90646072764240914281947184718490749071909470946097408130213074ba9083b732803240919781b49071909460913081303210b09321839083b253b392b092738260728032409197815371719094609130813021303210928321839083b2537682738260728032769197817190619091308130213032102183908376826182708280329781328082308130))).map Grid.toRows)
private def box21998_9_gram18_run0 : Option (Grid 12) := box21998_9_gram18_run0Rows.map Grid.ofRows
private theorem box21998_9_gram18_run0_eq : (box21998_9_gram14_right.bind (run row21998Orientation.signs 32 0x90646072764240914281947184718490749071909470946097408130213074ba9083b732803240919781b49071909460913081303210b09321839083b253b392b092738260728032409197815371719094609130813021303210928321839083b2537682738260728032769197817190619091308130213032102183908376826182708280329781328082308130)) = box21998_9_gram18_run0 := by decide +kernel

private def box21998_9_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram18_run0.bind (run row21998Orientation.signs 32 0x90646072764240914281947184718490749071909470946097408130213074ba9083b732803240919781b49071909460913081303210b09321839083b253b392b092738260728032409197815371))).map Grid.toRows)
private def box21998_9_gram18_run32 : Option (Grid 12) := box21998_9_gram18_run32Rows.map Grid.ofRows
private theorem box21998_9_gram18_run32_eq : (box21998_9_gram18_run0.bind (run row21998Orientation.signs 32 0x90646072764240914281947184718490749071909470946097408130213074ba9083b732803240919781b49071909460913081303210b09321839083b253b392b092738260728032409197815371)) = box21998_9_gram18_run32 := by decide +kernel

private def box21998_9_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram18_run32.bind (run row21998Orientation.signs 7 0x9064607276424091428194718471))).map Grid.toRows)
private def box21998_9_gram18_run64 : Option (Grid 12) := box21998_9_gram18_run64Rows.map Grid.ofRows
private theorem box21998_9_gram18_run64_eq : (box21998_9_gram18_run32.bind (run row21998Orientation.signs 7 0x9064607276424091428194718471)) = box21998_9_gram18_run64 := by decide +kernel

private theorem box21998_9_gram18_run : box21998_9_gram14_right.bind (run row21998Orientation.signs 71 0x90646072764240914281947184718490749071909470946097408130213074ba9083b732803240919781b49071909460913081303210b09321839083b253b392b092738260728032409197815371719094609130813021303210928321839083b2537682738260728032769197817190619091308130213032102183908376826182708280329781328082308130) = box21998_9_gram18_run64 :=
  run_from_eq row21998Orientation.signs 32 39 0x90646072764240914281947184718490749071909470946097408130213074ba9083b732803240919781b49071909460913081303210b09321839083b253b392b092738260728032409197815371719094609130813021303210928321839083b2537682738260728032769197817190619091308130213032102183908376826182708280329781328082308130 box21998_9_gram18_run0_eq (run_from_eq row21998Orientation.signs 32 7 0x90646072764240914281947184718490749071909470946097408130213074ba9083b732803240919781b49071909460913081303210b09321839083b253b392b092738260728032409197815371 box21998_9_gram18_run32_eq (box21998_9_gram18_run64_eq))

def box21998_9_gram18 : Tree 12 := .close 71 0x90646072764240914281947184718490749071909470946097408130213074ba9083b732803240919781b49071909460913081303210b09321839083b253b392b092738260728032409197815371719094609130813021303210928321839083b2537682738260728032769197817190619091308130213032102183908376826182708280329781328082308130
private theorem box21998_9_gram18_checked : box21998_9_gram18.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box21998_9_gram18_run (by decide +kernel)

def box21998_9_gram14 : Tree 12 := .split 8 0x71909781719091309180908370828032 0 8 (181485678626684) box21998_9_gram15 box21998_9_gram18
private theorem box21998_9_gram14_checked : box21998_9_gram14.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram12_right = true :=
  Tree.checkToFrom_split_eq box21998_9_gram14_run box21998_9_gram14_left_eq box21998_9_gram14_right_eq box21998_9_gram15_checked box21998_9_gram18_checked

def box21998_9_gram12 : Tree 12 := .split 12 0x739897837398978373989783739897839180908373828032 2 8 (51377964990093) box21998_9_gram13 box21998_9_gram14
private theorem box21998_9_gram12_checked : box21998_9_gram12.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram11_left = true :=
  Tree.checkToFrom_split_eq box21998_9_gram12_run box21998_9_gram12_left_eq box21998_9_gram12_right_eq box21998_9_gram13_checked box21998_9_gram14_checked

private def box21998_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram11_right.bind (run row21998Orientation.signs 2 0x97837382))).map Grid.toRows)
private def box21998_9_gram19_run0 : Option (Grid 12) := box21998_9_gram19_run0Rows.map Grid.ofRows
private theorem box21998_9_gram19_run0_eq : (box21998_9_gram11_right.bind (run row21998Orientation.signs 2 0x97837382)) = box21998_9_gram19_run0 := by decide +kernel

private theorem box21998_9_gram19_run : box21998_9_gram11_right.bind (run row21998Orientation.signs 2 0x97837382) = box21998_9_gram19_run0 :=
  box21998_9_gram19_run0_eq

private def box21998_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_9_gram19_run0 0 0 0 8 (184993823925872) false).map Grid.toRows)
private def box21998_9_gram19_left : Option (Grid 12) := box21998_9_gram19_leftRows.map Grid.ofRows
private theorem box21998_9_gram19_left_eq : splitChild? row21998Orientation.signs box21998_9_gram19_run0 0 0 0 8 (184993823925872) false = box21998_9_gram19_left := by decide +kernel

private def box21998_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_9_gram19_run0 0 0 0 8 (184993823925872) true).map Grid.toRows)
private def box21998_9_gram19_right : Option (Grid 12) := box21998_9_gram19_rightRows.map Grid.ofRows
private theorem box21998_9_gram19_right_eq : splitChild? row21998Orientation.signs box21998_9_gram19_run0 0 0 0 8 (184993823925872) true = box21998_9_gram19_right := by decide +kernel

private def box21998_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram19_left.bind (run row21998Orientation.signs 4 0x9130b09390839180))).map Grid.toRows)
private def box21998_9_gram20_run0 : Option (Grid 12) := box21998_9_gram20_run0Rows.map Grid.ofRows
private theorem box21998_9_gram20_run0_eq : (box21998_9_gram19_left.bind (run row21998Orientation.signs 4 0x9130b09390839180)) = box21998_9_gram20_run0 := by decide +kernel

private theorem box21998_9_gram20_run : box21998_9_gram19_left.bind (run row21998Orientation.signs 4 0x9130b09390839180) = box21998_9_gram20_run0 :=
  box21998_9_gram20_run0_eq

private def box21998_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_9_gram20_run0 0 0 2 8 (92293003436315) false).map Grid.toRows)
private def box21998_9_gram20_left : Option (Grid 12) := box21998_9_gram20_leftRows.map Grid.ofRows
private theorem box21998_9_gram20_left_eq : splitChild? row21998Orientation.signs box21998_9_gram20_run0 0 0 2 8 (92293003436315) false = box21998_9_gram20_left := by decide +kernel

private def box21998_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_9_gram20_run0 0 0 2 8 (92293003436315) true).map Grid.toRows)
private def box21998_9_gram20_right : Option (Grid 12) := box21998_9_gram20_rightRows.map Grid.ofRows
private theorem box21998_9_gram20_right_eq : splitChild? row21998Orientation.signs box21998_9_gram20_run0 0 0 2 8 (92293003436315) true = box21998_9_gram20_right := by decide +kernel

private def box21998_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram20_left.bind (run row21998Orientation.signs 11 0x40917190946040919781719094604091768270829460))).map Grid.toRows)
private def box21998_9_gram21_run0 : Option (Grid 12) := box21998_9_gram21_run0Rows.map Grid.ofRows
private theorem box21998_9_gram21_run0_eq : (box21998_9_gram20_left.bind (run row21998Orientation.signs 11 0x40917190946040919781719094604091768270829460)) = box21998_9_gram21_run0 := by decide +kernel

private theorem box21998_9_gram21_run : box21998_9_gram20_left.bind (run row21998Orientation.signs 11 0x40917190946040919781719094604091768270829460) = box21998_9_gram21_run0 :=
  box21998_9_gram21_run0_eq

private def box21998_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_9_gram21_run0 0 0 0 8 (173749614784888) false).map Grid.toRows)
private def box21998_9_gram21_left : Option (Grid 12) := box21998_9_gram21_leftRows.map Grid.ofRows
private theorem box21998_9_gram21_left_eq : splitChild? row21998Orientation.signs box21998_9_gram21_run0 0 0 0 8 (173749614784888) false = box21998_9_gram21_left := by decide +kernel

private def box21998_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_9_gram21_run0 0 0 0 8 (173749614784888) true).map Grid.toRows)
private def box21998_9_gram21_right : Option (Grid 12) := box21998_9_gram21_rightRows.map Grid.ofRows
private theorem box21998_9_gram21_right_eq : splitChild? row21998Orientation.signs box21998_9_gram21_run0 0 0 0 8 (173749614784888) true = box21998_9_gram21_right := by decide +kernel

private def box21998_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram21_left.bind (run row21998Orientation.signs 19 0x74bab732b4907490946040919781b0519130b198b0939083b253738270826082b83232808130))).map Grid.toRows)
private def box21998_9_gram22_run0 : Option (Grid 12) := box21998_9_gram22_run0Rows.map Grid.ofRows
private theorem box21998_9_gram22_run0_eq : (box21998_9_gram21_left.bind (run row21998Orientation.signs 19 0x74bab732b4907490946040919781b0519130b198b0939083b253738270826082b83232808130)) = box21998_9_gram22_run0 := by decide +kernel

private theorem box21998_9_gram22_run : box21998_9_gram21_left.bind (run row21998Orientation.signs 19 0x74bab732b4907490946040919781b0519130b198b0939083b253738270826082b83232808130) = box21998_9_gram22_run0 :=
  box21998_9_gram22_run0_eq

def box21998_9_gram22 : Tree 12 := .close 19 0x74bab732b4907490946040919781b0519130b198b0939083b253738270826082b83232808130
private theorem box21998_9_gram22_checked : box21998_9_gram22.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram21_left = true :=
  Tree.checkToFrom_close_eq box21998_9_gram22_run (by decide +kernel)

private def box21998_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram21_right.bind (run row21998Orientation.signs 31 0x9741946074ba607240919781b4907190946076826072b732769140919781b0517190619094609130b19891839083b253738270826082b832978132808130))).map Grid.toRows)
private def box21998_9_gram23_run0 : Option (Grid 12) := box21998_9_gram23_run0Rows.map Grid.ofRows
private theorem box21998_9_gram23_run0_eq : (box21998_9_gram21_right.bind (run row21998Orientation.signs 31 0x9741946074ba607240919781b4907190946076826072b732769140919781b0517190619094609130b19891839083b253738270826082b832978132808130)) = box21998_9_gram23_run0 := by decide +kernel

private theorem box21998_9_gram23_run : box21998_9_gram21_right.bind (run row21998Orientation.signs 31 0x9741946074ba607240919781b4907190946076826072b732769140919781b0517190619094609130b19891839083b253738270826082b832978132808130) = box21998_9_gram23_run0 :=
  box21998_9_gram23_run0_eq

def box21998_9_gram23 : Tree 12 := .close 31 0x9741946074ba607240919781b4907190946076826072b732769140919781b0517190619094609130b19891839083b253738270826082b832978132808130
private theorem box21998_9_gram23_checked : box21998_9_gram23.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram21_right = true :=
  Tree.checkToFrom_close_eq box21998_9_gram23_run (by decide +kernel)

def box21998_9_gram21 : Tree 12 := .split 11 0x40917190946040919781719094604091768270829460 0 8 (173749614784888) box21998_9_gram22 box21998_9_gram23
private theorem box21998_9_gram21_checked : box21998_9_gram21.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram20_left = true :=
  Tree.checkToFrom_split_eq box21998_9_gram21_run box21998_9_gram21_left_eq box21998_9_gram21_right_eq box21998_9_gram22_checked box21998_9_gram23_checked

private def box21998_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram20_right.bind (run row21998Orientation.signs 15 0x40919460b253215340919460409194604091946040919460409132809460))).map Grid.toRows)
private def box21998_9_gram24_run0 : Option (Grid 12) := box21998_9_gram24_run0Rows.map Grid.ofRows
private theorem box21998_9_gram24_run0_eq : (box21998_9_gram20_right.bind (run row21998Orientation.signs 15 0x40919460b253215340919460409194604091946040919460409132809460)) = box21998_9_gram24_run0 := by decide +kernel

private theorem box21998_9_gram24_run : box21998_9_gram20_right.bind (run row21998Orientation.signs 15 0x40919460b253215340919460409194604091946040919460409132809460) = box21998_9_gram24_run0 :=
  box21998_9_gram24_run0_eq

private def box21998_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_9_gram24_run0 0 0 0 8 (173749614784888) false).map Grid.toRows)
private def box21998_9_gram24_left : Option (Grid 12) := box21998_9_gram24_leftRows.map Grid.ofRows
private theorem box21998_9_gram24_left_eq : splitChild? row21998Orientation.signs box21998_9_gram24_run0 0 0 0 8 (173749614784888) false = box21998_9_gram24_left := by decide +kernel

private def box21998_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_9_gram24_run0 0 0 0 8 (173749614784888) true).map Grid.toRows)
private def box21998_9_gram24_right : Option (Grid 12) := box21998_9_gram24_rightRows.map Grid.ofRows
private theorem box21998_9_gram24_right_eq : splitChild? row21998Orientation.signs box21998_9_gram24_run0 0 0 0 8 (173749614784888) true = box21998_9_gram24_right := by decide +kernel

private def box21998_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram24_left.bind (run row21998Orientation.signs 20 0x74bab732b49074909460321040919781b05194609130b19890837153738271827082b83221808130))).map Grid.toRows)
private def box21998_9_gram25_run0 : Option (Grid 12) := box21998_9_gram25_run0Rows.map Grid.ofRows
private theorem box21998_9_gram25_run0_eq : (box21998_9_gram24_left.bind (run row21998Orientation.signs 20 0x74bab732b49074909460321040919781b05194609130b19890837153738271827082b83221808130)) = box21998_9_gram25_run0 := by decide +kernel

private theorem box21998_9_gram25_run : box21998_9_gram24_left.bind (run row21998Orientation.signs 20 0x74bab732b49074909460321040919781b05194609130b19890837153738271827082b83221808130) = box21998_9_gram25_run0 :=
  box21998_9_gram25_run0_eq

def box21998_9_gram25 : Tree 12 := .close 20 0x74bab732b49074909460321040919781b05194609130b19890837153738271827082b83221808130
private theorem box21998_9_gram25_checked : box21998_9_gram25.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram24_left = true :=
  Tree.checkToFrom_close_eq box21998_9_gram25_run (by decide +kernel)

private def box21998_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram24_right.bind (run row21998Orientation.signs 32 0x8174716476828472869176918491429194719741423174904390719061909470946074ba7194617421536072b73240919781b49074907190946074bab2537682b73240919781b05153217690b49071909460b19873857185b2532153b832753240919781b05185215321619094609130b1987185928391839083b2532153738271827082b832852153213280218081308520))).map Grid.toRows)
private def box21998_9_gram26_run0 : Option (Grid 12) := box21998_9_gram26_run0Rows.map Grid.ofRows
private theorem box21998_9_gram26_run0_eq : (box21998_9_gram24_right.bind (run row21998Orientation.signs 32 0x8174716476828472869176918491429194719741423174904390719061909470946074ba7194617421536072b73240919781b49074907190946074bab2537682b73240919781b05153217690b49071909460b19873857185b2532153b832753240919781b05185215321619094609130b1987185928391839083b2532153738271827082b832852153213280218081308520)) = box21998_9_gram26_run0 := by decide +kernel

private def box21998_9_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram26_run0.bind (run row21998Orientation.signs 32 0x8174716476828472869176918491429194719741423174904390719061909470946074ba7194617421536072b73240919781b49074907190946074bab2537682b73240919781b05153217690b49071909460))).map Grid.toRows)
private def box21998_9_gram26_run32 : Option (Grid 12) := box21998_9_gram26_run32Rows.map Grid.ofRows
private theorem box21998_9_gram26_run32_eq : (box21998_9_gram26_run0.bind (run row21998Orientation.signs 32 0x8174716476828472869176918491429194719741423174904390719061909470946074ba7194617421536072b73240919781b49074907190946074bab2537682b73240919781b05153217690b49071909460)) = box21998_9_gram26_run32 := by decide +kernel

private def box21998_9_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram26_run32.bind (run row21998Orientation.signs 9 0x817471647682847286917691849142919471))).map Grid.toRows)
private def box21998_9_gram26_run64 : Option (Grid 12) := box21998_9_gram26_run64Rows.map Grid.ofRows
private theorem box21998_9_gram26_run64_eq : (box21998_9_gram26_run32.bind (run row21998Orientation.signs 9 0x817471647682847286917691849142919471)) = box21998_9_gram26_run64 := by decide +kernel

private theorem box21998_9_gram26_run : box21998_9_gram24_right.bind (run row21998Orientation.signs 73 0x8174716476828472869176918491429194719741423174904390719061909470946074ba7194617421536072b73240919781b49074907190946074bab2537682b73240919781b05153217690b49071909460b19873857185b2532153b832753240919781b05185215321619094609130b1987185928391839083b2532153738271827082b832852153213280218081308520) = box21998_9_gram26_run64 :=
  run_from_eq row21998Orientation.signs 32 41 0x8174716476828472869176918491429194719741423174904390719061909470946074ba7194617421536072b73240919781b49074907190946074bab2537682b73240919781b05153217690b49071909460b19873857185b2532153b832753240919781b05185215321619094609130b1987185928391839083b2532153738271827082b832852153213280218081308520 box21998_9_gram26_run0_eq (run_from_eq row21998Orientation.signs 32 9 0x8174716476828472869176918491429194719741423174904390719061909470946074ba7194617421536072b73240919781b49074907190946074bab2537682b73240919781b05153217690b49071909460 box21998_9_gram26_run32_eq (box21998_9_gram26_run64_eq))

def box21998_9_gram26 : Tree 12 := .close 73 0x8174716476828472869176918491429194719741423174904390719061909470946074ba7194617421536072b73240919781b49074907190946074bab2537682b73240919781b05153217690b49071909460b19873857185b2532153b832753240919781b05185215321619094609130b1987185928391839083b2532153738271827082b832852153213280218081308520
private theorem box21998_9_gram26_checked : box21998_9_gram26.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram24_right = true :=
  Tree.checkToFrom_close_eq box21998_9_gram26_run (by decide +kernel)

def box21998_9_gram24 : Tree 12 := .split 15 0x40919460b253215340919460409194604091946040919460409132809460 0 8 (173749614784888) box21998_9_gram25 box21998_9_gram26
private theorem box21998_9_gram24_checked : box21998_9_gram24.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram20_right = true :=
  Tree.checkToFrom_split_eq box21998_9_gram24_run box21998_9_gram24_left_eq box21998_9_gram24_right_eq box21998_9_gram25_checked box21998_9_gram26_checked

def box21998_9_gram20 : Tree 12 := .split 4 0x9130b09390839180 2 8 (92293003436315) box21998_9_gram21 box21998_9_gram24
private theorem box21998_9_gram20_checked : box21998_9_gram20.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram19_left = true :=
  Tree.checkToFrom_split_eq box21998_9_gram20_run box21998_9_gram20_left_eq box21998_9_gram20_right_eq box21998_9_gram21_checked box21998_9_gram24_checked

private def box21998_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram19_right.bind (run row21998Orientation.signs 3 0x913090839180))).map Grid.toRows)
private def box21998_9_gram27_run0 : Option (Grid 12) := box21998_9_gram27_run0Rows.map Grid.ofRows
private theorem box21998_9_gram27_run0_eq : (box21998_9_gram19_right.bind (run row21998Orientation.signs 3 0x913090839180)) = box21998_9_gram27_run0 := by decide +kernel

private theorem box21998_9_gram27_run : box21998_9_gram19_right.bind (run row21998Orientation.signs 3 0x913090839180) = box21998_9_gram27_run0 :=
  box21998_9_gram27_run0_eq

private def box21998_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_9_gram27_run0 0 0 2 8 (92293003436315) false).map Grid.toRows)
private def box21998_9_gram27_left : Option (Grid 12) := box21998_9_gram27_leftRows.map Grid.ofRows
private theorem box21998_9_gram27_left_eq : splitChild? row21998Orientation.signs box21998_9_gram27_run0 0 0 2 8 (92293003436315) false = box21998_9_gram27_left := by decide +kernel

private def box21998_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_9_gram27_run0 0 0 2 8 (92293003436315) true).map Grid.toRows)
private def box21998_9_gram27_right : Option (Grid 12) := box21998_9_gram27_rightRows.map Grid.ofRows
private theorem box21998_9_gram27_right_eq : splitChild? row21998Orientation.signs box21998_9_gram27_run0 0 0 2 8 (92293003436315) true = box21998_9_gram27_right := by decide +kernel

private def box21998_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram27_left.bind (run row21998Orientation.signs 5 0x71909781719076827082))).map Grid.toRows)
private def box21998_9_gram28_run0 : Option (Grid 12) := box21998_9_gram28_run0Rows.map Grid.ofRows
private theorem box21998_9_gram28_run0_eq : (box21998_9_gram27_left.bind (run row21998Orientation.signs 5 0x71909781719076827082)) = box21998_9_gram28_run0 := by decide +kernel

private theorem box21998_9_gram28_run : box21998_9_gram27_left.bind (run row21998Orientation.signs 5 0x71909781719076827082) = box21998_9_gram28_run0 :=
  box21998_9_gram28_run0_eq

private def box21998_9_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_9_gram28_run0 0 0 0 8 (196238033066856) false).map Grid.toRows)
private def box21998_9_gram28_left : Option (Grid 12) := box21998_9_gram28_leftRows.map Grid.ofRows
private theorem box21998_9_gram28_left_eq : splitChild? row21998Orientation.signs box21998_9_gram28_run0 0 0 0 8 (196238033066856) false = box21998_9_gram28_left := by decide +kernel

private def box21998_9_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_9_gram28_run0 0 0 0 8 (196238033066856) true).map Grid.toRows)
private def box21998_9_gram28_right : Option (Grid 12) := box21998_9_gram28_rightRows.map Grid.ofRows
private theorem box21998_9_gram28_right_eq : splitChild? row21998Orientation.signs box21998_9_gram28_run0 0 0 0 8 (196238033066856) true = box21998_9_gram28_right := by decide +kernel

private def box21998_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram28_left.bind (run row21998Orientation.signs 32 0xb175b7a47194749197819471b42074bab4a74287b7a47194849140914231b4907490946074ba60724091b4909460768286914091978171906190946060724091b0519460b19876826072b832b732753276919781719061909130b0939083b253738270829781328021808130))).map Grid.toRows)
private def box21998_9_gram29_run0 : Option (Grid 12) := box21998_9_gram29_run0Rows.map Grid.ofRows
private theorem box21998_9_gram29_run0_eq : (box21998_9_gram28_left.bind (run row21998Orientation.signs 32 0xb175b7a47194749197819471b42074bab4a74287b7a47194849140914231b4907490946074ba60724091b4909460768286914091978171906190946060724091b0519460b19876826072b832b732753276919781719061909130b0939083b253738270829781328021808130)) = box21998_9_gram29_run0 := by decide +kernel

private def box21998_9_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram29_run0.bind (run row21998Orientation.signs 22 0xb175b7a47194749197819471b42074bab4a74287b7a47194849140914231b4907490946074ba60724091b490))).map Grid.toRows)
private def box21998_9_gram29_run32 : Option (Grid 12) := box21998_9_gram29_run32Rows.map Grid.ofRows
private theorem box21998_9_gram29_run32_eq : (box21998_9_gram29_run0.bind (run row21998Orientation.signs 22 0xb175b7a47194749197819471b42074bab4a74287b7a47194849140914231b4907490946074ba60724091b490)) = box21998_9_gram29_run32 := by decide +kernel

private theorem box21998_9_gram29_run : box21998_9_gram28_left.bind (run row21998Orientation.signs 54 0xb175b7a47194749197819471b42074bab4a74287b7a47194849140914231b4907490946074ba60724091b4909460768286914091978171906190946060724091b0519460b19876826072b832b732753276919781719061909130b0939083b253738270829781328021808130) = box21998_9_gram29_run32 :=
  run_from_eq row21998Orientation.signs 32 22 0xb175b7a47194749197819471b42074bab4a74287b7a47194849140914231b4907490946074ba60724091b4909460768286914091978171906190946060724091b0519460b19876826072b832b732753276919781719061909130b0939083b253738270829781328021808130 box21998_9_gram29_run0_eq (box21998_9_gram29_run32_eq)

def box21998_9_gram29 : Tree 12 := .close 54 0xb175b7a47194749197819471b42074bab4a74287b7a47194849140914231b4907490946074ba60724091b4909460768286914091978171906190946060724091b0519460b19876826072b832b732753276919781719061909130b0939083b253738270829781328021808130
private theorem box21998_9_gram29_checked : box21998_9_gram29.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram28_left = true :=
  Tree.checkToFrom_close_eq box21998_9_gram29_run (by decide +kernel)

private def box21998_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram28_right.bind (run row21998Orientation.signs 32 0x97609740764074bab7327032749140919781b49071909460b09276827382718260727032869140916190946032109283b253768273826072869176919781719061909130213032102183908376827082978182308130))).map Grid.toRows)
private def box21998_9_gram30_run0 : Option (Grid 12) := box21998_9_gram30_run0Rows.map Grid.ofRows
private theorem box21998_9_gram30_run0_eq : (box21998_9_gram28_right.bind (run row21998Orientation.signs 32 0x97609740764074bab7327032749140919781b49071909460b09276827382718260727032869140916190946032109283b253768273826072869176919781719061909130213032102183908376827082978182308130)) = box21998_9_gram30_run0 := by decide +kernel

private def box21998_9_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram30_run0.bind (run row21998Orientation.signs 11 0x97609740764074bab7327032749140919781b4907190))).map Grid.toRows)
private def box21998_9_gram30_run32 : Option (Grid 12) := box21998_9_gram30_run32Rows.map Grid.ofRows
private theorem box21998_9_gram30_run32_eq : (box21998_9_gram30_run0.bind (run row21998Orientation.signs 11 0x97609740764074bab7327032749140919781b4907190)) = box21998_9_gram30_run32 := by decide +kernel

private theorem box21998_9_gram30_run : box21998_9_gram28_right.bind (run row21998Orientation.signs 43 0x97609740764074bab7327032749140919781b49071909460b09276827382718260727032869140916190946032109283b253768273826072869176919781719061909130213032102183908376827082978182308130) = box21998_9_gram30_run32 :=
  run_from_eq row21998Orientation.signs 32 11 0x97609740764074bab7327032749140919781b49071909460b09276827382718260727032869140916190946032109283b253768273826072869176919781719061909130213032102183908376827082978182308130 box21998_9_gram30_run0_eq (box21998_9_gram30_run32_eq)

def box21998_9_gram30 : Tree 12 := .close 43 0x97609740764074bab7327032749140919781b49071909460b09276827382718260727032869140916190946032109283b253768273826072869176919781719061909130213032102183908376827082978182308130
private theorem box21998_9_gram30_checked : box21998_9_gram30.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram28_right = true :=
  Tree.checkToFrom_close_eq box21998_9_gram30_run (by decide +kernel)

def box21998_9_gram28 : Tree 12 := .split 5 0x71909781719076827082 0 8 (196238033066856) box21998_9_gram29 box21998_9_gram30
private theorem box21998_9_gram28_checked : box21998_9_gram28.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram27_left = true :=
  Tree.checkToFrom_split_eq box21998_9_gram28_run box21998_9_gram28_left_eq box21998_9_gram28_right_eq box21998_9_gram29_checked box21998_9_gram30_checked

private def box21998_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram27_right.bind (run row21998Orientation.signs 4 0x7190978171907082))).map Grid.toRows)
private def box21998_9_gram31_run0 : Option (Grid 12) := box21998_9_gram31_run0Rows.map Grid.ofRows
private theorem box21998_9_gram31_run0_eq : (box21998_9_gram27_right.bind (run row21998Orientation.signs 4 0x7190978171907082)) = box21998_9_gram31_run0 := by decide +kernel

private theorem box21998_9_gram31_run : box21998_9_gram27_right.bind (run row21998Orientation.signs 4 0x7190978171907082) = box21998_9_gram31_run0 :=
  box21998_9_gram31_run0_eq

private def box21998_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_9_gram31_run0 0 0 0 8 (196238033066856) false).map Grid.toRows)
private def box21998_9_gram31_left : Option (Grid 12) := box21998_9_gram31_leftRows.map Grid.ofRows
private theorem box21998_9_gram31_left_eq : splitChild? row21998Orientation.signs box21998_9_gram31_run0 0 0 0 8 (196238033066856) false = box21998_9_gram31_left := by decide +kernel

private def box21998_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_9_gram31_run0 0 0 0 8 (196238033066856) true).map Grid.toRows)
private def box21998_9_gram31_right : Option (Grid 12) := box21998_9_gram31_rightRows.map Grid.ofRows
private theorem box21998_9_gram31_right_eq : splitChild? row21998Orientation.signs box21998_9_gram31_run0 0 0 0 8 (196238033066856) true = box21998_9_gram31_right := by decide +kernel

private def box21998_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram31_left.bind (run row21998Orientation.signs 10 0x76919781719061909130b0939083708297818130))).map Grid.toRows)
private def box21998_9_gram32_run0 : Option (Grid 12) := box21998_9_gram32_run0Rows.map Grid.ofRows
private theorem box21998_9_gram32_run0_eq : (box21998_9_gram31_left.bind (run row21998Orientation.signs 10 0x76919781719061909130b0939083708297818130)) = box21998_9_gram32_run0 := by decide +kernel

private theorem box21998_9_gram32_run : box21998_9_gram31_left.bind (run row21998Orientation.signs 10 0x76919781719061909130b0939083708297818130) = box21998_9_gram32_run0 :=
  box21998_9_gram32_run0_eq

private def box21998_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_9_gram32_run0 0 0 2 8 (102521763047870) false).map Grid.toRows)
private def box21998_9_gram32_left : Option (Grid 12) := box21998_9_gram32_leftRows.map Grid.ofRows
private theorem box21998_9_gram32_left_eq : splitChild? row21998Orientation.signs box21998_9_gram32_run0 0 0 2 8 (102521763047870) false = box21998_9_gram32_left := by decide +kernel

private def box21998_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_9_gram32_run0 0 0 2 8 (102521763047870) true).map Grid.toRows)
private def box21998_9_gram32_right : Option (Grid 12) := box21998_9_gram32_rightRows.map Grid.ofRows
private theorem box21998_9_gram32_right_eq : splitChild? row21998Orientation.signs box21998_9_gram32_run0 0 0 2 8 (102521763047870) true = box21998_9_gram32_right := by decide +kernel

private def box21998_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram32_left.bind (run row21998Orientation.signs 18 0x74bab7327491b49071909460607240919781b05171909460b1987682738270826082b832))).map Grid.toRows)
private def box21998_9_gram33_run0 : Option (Grid 12) := box21998_9_gram33_run0Rows.map Grid.ofRows
private theorem box21998_9_gram33_run0_eq : (box21998_9_gram32_left.bind (run row21998Orientation.signs 18 0x74bab7327491b49071909460607240919781b05171909460b1987682738270826082b832)) = box21998_9_gram33_run0 := by decide +kernel

private theorem box21998_9_gram33_run : box21998_9_gram32_left.bind (run row21998Orientation.signs 18 0x74bab7327491b49071909460607240919781b05171909460b1987682738270826082b832) = box21998_9_gram33_run0 :=
  box21998_9_gram33_run0_eq

def box21998_9_gram33 : Tree 12 := .close 18 0x74bab7327491b49071909460607240919781b05171909460b1987682738270826082b832
private theorem box21998_9_gram33_checked : box21998_9_gram33.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram32_left = true :=
  Tree.checkToFrom_close_eq box21998_9_gram33_run (by decide +kernel)

private def box21998_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram32_right.bind (run row21998Orientation.signs 19 0x74bab73274919781b49071909460b25360724091b0519460b1987682738270826082b8323280))).map Grid.toRows)
private def box21998_9_gram34_run0 : Option (Grid 12) := box21998_9_gram34_run0Rows.map Grid.ofRows
private theorem box21998_9_gram34_run0_eq : (box21998_9_gram32_right.bind (run row21998Orientation.signs 19 0x74bab73274919781b49071909460b25360724091b0519460b1987682738270826082b8323280)) = box21998_9_gram34_run0 := by decide +kernel

private theorem box21998_9_gram34_run : box21998_9_gram32_right.bind (run row21998Orientation.signs 19 0x74bab73274919781b49071909460b25360724091b0519460b1987682738270826082b8323280) = box21998_9_gram34_run0 :=
  box21998_9_gram34_run0_eq

def box21998_9_gram34 : Tree 12 := .close 19 0x74bab73274919781b49071909460b25360724091b0519460b1987682738270826082b8323280
private theorem box21998_9_gram34_checked : box21998_9_gram34.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram32_right = true :=
  Tree.checkToFrom_close_eq box21998_9_gram34_run (by decide +kernel)

def box21998_9_gram32 : Tree 12 := .split 10 0x76919781719061909130b0939083708297818130 2 8 (102521763047870) box21998_9_gram33 box21998_9_gram34
private theorem box21998_9_gram32_checked : box21998_9_gram32.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram31_left = true :=
  Tree.checkToFrom_split_eq box21998_9_gram32_run box21998_9_gram32_left_eq box21998_9_gram32_right_eq box21998_9_gram33_checked box21998_9_gram34_checked

private def box21998_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram31_right.bind (run row21998Orientation.signs 32 0x2187718484724231439021308420321074ba428721877194849174914391409197814231b490946074ba71944091b490946074ba607240919781b49071909460768286914091619094606072b051b1987682b832b73286917691978171906190913021309083b25373827082978132808130))).map Grid.toRows)
private def box21998_9_gram35_run0 : Option (Grid 12) := box21998_9_gram35_run0Rows.map Grid.ofRows
private theorem box21998_9_gram35_run0_eq : (box21998_9_gram31_right.bind (run row21998Orientation.signs 32 0x2187718484724231439021308420321074ba428721877194849174914391409197814231b490946074ba71944091b490946074ba607240919781b49071909460768286914091619094606072b051b1987682b832b73286917691978171906190913021309083b25373827082978132808130)) = box21998_9_gram35_run0 := by decide +kernel

private def box21998_9_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram35_run0.bind (run row21998Orientation.signs 25 0x2187718484724231439021308420321074ba428721877194849174914391409197814231b490946074ba71944091b4909460))).map Grid.toRows)
private def box21998_9_gram35_run32 : Option (Grid 12) := box21998_9_gram35_run32Rows.map Grid.ofRows
private theorem box21998_9_gram35_run32_eq : (box21998_9_gram35_run0.bind (run row21998Orientation.signs 25 0x2187718484724231439021308420321074ba428721877194849174914391409197814231b490946074ba71944091b4909460)) = box21998_9_gram35_run32 := by decide +kernel

private theorem box21998_9_gram35_run : box21998_9_gram31_right.bind (run row21998Orientation.signs 57 0x2187718484724231439021308420321074ba428721877194849174914391409197814231b490946074ba71944091b490946074ba607240919781b49071909460768286914091619094606072b051b1987682b832b73286917691978171906190913021309083b25373827082978132808130) = box21998_9_gram35_run32 :=
  run_from_eq row21998Orientation.signs 32 25 0x2187718484724231439021308420321074ba428721877194849174914391409197814231b490946074ba71944091b490946074ba607240919781b49071909460768286914091619094606072b051b1987682b832b73286917691978171906190913021309083b25373827082978132808130 box21998_9_gram35_run0_eq (box21998_9_gram35_run32_eq)

def box21998_9_gram35 : Tree 12 := .close 57 0x2187718484724231439021308420321074ba428721877194849174914391409197814231b490946074ba71944091b490946074ba607240919781b49071909460768286914091619094606072b051b1987682b832b73286917691978171906190913021309083b25373827082978132808130
private theorem box21998_9_gram35_checked : box21998_9_gram35.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram31_right = true :=
  Tree.checkToFrom_close_eq box21998_9_gram35_run (by decide +kernel)

def box21998_9_gram31 : Tree 12 := .split 4 0x7190978171907082 0 8 (196238033066856) box21998_9_gram32 box21998_9_gram35
private theorem box21998_9_gram31_checked : box21998_9_gram31.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram27_right = true :=
  Tree.checkToFrom_split_eq box21998_9_gram31_run box21998_9_gram31_left_eq box21998_9_gram31_right_eq box21998_9_gram32_checked box21998_9_gram35_checked

def box21998_9_gram27 : Tree 12 := .split 3 0x913090839180 2 8 (92293003436315) box21998_9_gram28 box21998_9_gram31
private theorem box21998_9_gram27_checked : box21998_9_gram27.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram19_right = true :=
  Tree.checkToFrom_split_eq box21998_9_gram27_run box21998_9_gram27_left_eq box21998_9_gram27_right_eq box21998_9_gram28_checked box21998_9_gram31_checked

def box21998_9_gram19 : Tree 12 := .split 2 0x97837382 0 8 (184993823925872) box21998_9_gram20 box21998_9_gram27
private theorem box21998_9_gram19_checked : box21998_9_gram19.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram11_right = true :=
  Tree.checkToFrom_split_eq box21998_9_gram19_run box21998_9_gram19_left_eq box21998_9_gram19_right_eq box21998_9_gram20_checked box21998_9_gram27_checked

def box21998_9_gram11 : Tree 12 := .split 3 0x712082308410 2 8 (71835484213204) box21998_9_gram12 box21998_9_gram19
theorem box21998_9_gram11_checked : box21998_9_gram11.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box21998_9_gram11_run box21998_9_gram11_left_eq box21998_9_gram11_right_eq box21998_9_gram12_checked box21998_9_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
