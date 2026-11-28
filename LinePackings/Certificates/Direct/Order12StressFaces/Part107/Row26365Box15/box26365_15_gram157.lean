module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box15.Bounds

/-! # Gram checks for row 26365 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26365_15_gram157_run : box26365_15_gram1_right.bind (run row26365Orientation.signs 0 0x0) = box26365_15_gram1_right :=
  run_from_zero row26365Orientation.signs 0 box26365_15_gram1_right

private def box26365_15_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram1_right 0 0 2 9 (-164743236225480) false).map Grid.toRows)
private def box26365_15_gram157_left : Option (Grid 12) := box26365_15_gram157_leftRows.map Grid.ofRows
private theorem box26365_15_gram157_left_eq : splitChild? row26365Orientation.signs box26365_15_gram1_right 0 0 2 9 (-164743236225480) false = box26365_15_gram157_left := by decide +kernel

private def box26365_15_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram1_right 0 0 2 9 (-164743236225480) true).map Grid.toRows)
private def box26365_15_gram157_right : Option (Grid 12) := box26365_15_gram157_rightRows.map Grid.ofRows
private theorem box26365_15_gram157_right_eq : splitChild? row26365Orientation.signs box26365_15_gram1_right 0 0 2 9 (-164743236225480) true = box26365_15_gram157_right := by decide +kernel

private theorem box26365_15_gram158_run : box26365_15_gram157_left.bind (run row26365Orientation.signs 0 0x0) = box26365_15_gram157_left :=
  run_from_zero row26365Orientation.signs 0 box26365_15_gram157_left

private def box26365_15_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram157_left 0 0 2 4 (-69996720669698) false).map Grid.toRows)
private def box26365_15_gram158_left : Option (Grid 12) := box26365_15_gram158_leftRows.map Grid.ofRows
private theorem box26365_15_gram158_left_eq : splitChild? row26365Orientation.signs box26365_15_gram157_left 0 0 2 4 (-69996720669698) false = box26365_15_gram158_left := by decide +kernel

private def box26365_15_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram157_left 0 0 2 4 (-69996720669698) true).map Grid.toRows)
private def box26365_15_gram158_right : Option (Grid 12) := box26365_15_gram158_rightRows.map Grid.ofRows
private theorem box26365_15_gram158_right_eq : splitChild? row26365Orientation.signs box26365_15_gram157_left 0 0 2 4 (-69996720669698) true = box26365_15_gram158_right := by decide +kernel

private theorem box26365_15_gram159_run : box26365_15_gram158_left.bind (run row26365Orientation.signs 0 0x0) = box26365_15_gram158_left :=
  run_from_zero row26365Orientation.signs 0 box26365_15_gram158_left

private def box26365_15_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram158_left 0 0 2 9 (-187221046937460) false).map Grid.toRows)
private def box26365_15_gram159_left : Option (Grid 12) := box26365_15_gram159_leftRows.map Grid.ofRows
private theorem box26365_15_gram159_left_eq : splitChild? row26365Orientation.signs box26365_15_gram158_left 0 0 2 9 (-187221046937460) false = box26365_15_gram159_left := by decide +kernel

private def box26365_15_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram158_left 0 0 2 9 (-187221046937460) true).map Grid.toRows)
private def box26365_15_gram159_right : Option (Grid 12) := box26365_15_gram159_rightRows.map Grid.ofRows
private theorem box26365_15_gram159_right_eq : splitChild? row26365Orientation.signs box26365_15_gram158_left 0 0 2 9 (-187221046937460) true = box26365_15_gram159_right := by decide +kernel

private def box26365_15_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram159_left.bind (run row26365Orientation.signs 1 0xa294))).map Grid.toRows)
private def box26365_15_gram160_run0 : Option (Grid 12) := box26365_15_gram160_run0Rows.map Grid.ofRows
private theorem box26365_15_gram160_run0_eq : (box26365_15_gram159_left.bind (run row26365Orientation.signs 1 0xa294)) = box26365_15_gram160_run0 := by decide +kernel

private theorem box26365_15_gram160_run : box26365_15_gram159_left.bind (run row26365Orientation.signs 1 0xa294) = box26365_15_gram160_run0 :=
  box26365_15_gram160_run0_eq

private def box26365_15_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram160_run0 0 0 2 4 (-88118139216101) false).map Grid.toRows)
private def box26365_15_gram160_left : Option (Grid 12) := box26365_15_gram160_leftRows.map Grid.ofRows
private theorem box26365_15_gram160_left_eq : splitChild? row26365Orientation.signs box26365_15_gram160_run0 0 0 2 4 (-88118139216101) false = box26365_15_gram160_left := by decide +kernel

private def box26365_15_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram160_run0 0 0 2 4 (-88118139216101) true).map Grid.toRows)
private def box26365_15_gram160_right : Option (Grid 12) := box26365_15_gram160_rightRows.map Grid.ofRows
private theorem box26365_15_gram160_right_eq : splitChild? row26365Orientation.signs box26365_15_gram160_run0 0 0 2 4 (-88118139216101) true = box26365_15_gram160_right := by decide +kernel

private def box26365_15_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram160_left.bind (run row26365Orientation.signs 1 0x3240))).map Grid.toRows)
private def box26365_15_gram161_run0 : Option (Grid 12) := box26365_15_gram161_run0Rows.map Grid.ofRows
private theorem box26365_15_gram161_run0_eq : (box26365_15_gram160_left.bind (run row26365Orientation.signs 1 0x3240)) = box26365_15_gram161_run0 := by decide +kernel

private theorem box26365_15_gram161_run : box26365_15_gram160_left.bind (run row26365Orientation.signs 1 0x3240) = box26365_15_gram161_run0 :=
  box26365_15_gram161_run0_eq

private def box26365_15_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram161_run0 0 0 2 9 (-198459952293450) false).map Grid.toRows)
private def box26365_15_gram161_left : Option (Grid 12) := box26365_15_gram161_leftRows.map Grid.ofRows
private theorem box26365_15_gram161_left_eq : splitChild? row26365Orientation.signs box26365_15_gram161_run0 0 0 2 9 (-198459952293450) false = box26365_15_gram161_left := by decide +kernel

private def box26365_15_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram161_run0 0 0 2 9 (-198459952293450) true).map Grid.toRows)
private def box26365_15_gram161_right : Option (Grid 12) := box26365_15_gram161_rightRows.map Grid.ofRows
private theorem box26365_15_gram161_right_eq : splitChild? row26365Orientation.signs box26365_15_gram161_run0 0 0 2 9 (-198459952293450) true = box26365_15_gram161_right := by decide +kernel

private def box26365_15_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram161_left.bind (run row26365Orientation.signs 32 0xb084b074b483b382b082b472b372b28184217340824021307320b287b1a5a1656593b5a28742804270428432813270326381a26182618721532132403210b287a1868764529381438043635287427142614282613241a821842153212140a1657194219476429165a2946593529374929642))).map Grid.toRows)
private def box26365_15_gram162_run0 : Option (Grid 12) := box26365_15_gram162_run0Rows.map Grid.ofRows
private theorem box26365_15_gram162_run0_eq : (box26365_15_gram161_left.bind (run row26365Orientation.signs 32 0xb084b074b483b382b082b472b372b28184217340824021307320b287b1a5a1656593b5a28742804270428432813270326381a26182618721532132403210b287a1868764529381438043635287427142614282613241a821842153212140a1657194219476429165a2946593529374929642)) = box26365_15_gram162_run0 := by decide +kernel

private def box26365_15_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram162_run0.bind (run row26365Orientation.signs 25 0xb084b074b483b382b082b472b372b28184217340824021307320b287b1a5a1656593b5a28742804270428432813270326381))).map Grid.toRows)
private def box26365_15_gram162_run32 : Option (Grid 12) := box26365_15_gram162_run32Rows.map Grid.ofRows
private theorem box26365_15_gram162_run32_eq : (box26365_15_gram162_run0.bind (run row26365Orientation.signs 25 0xb084b074b483b382b082b472b372b28184217340824021307320b287b1a5a1656593b5a28742804270428432813270326381)) = box26365_15_gram162_run32 := by decide +kernel

private theorem box26365_15_gram162_run : box26365_15_gram161_left.bind (run row26365Orientation.signs 57 0xb084b074b483b382b082b472b372b28184217340824021307320b287b1a5a1656593b5a28742804270428432813270326381a26182618721532132403210b287a1868764529381438043635287427142614282613241a821842153212140a1657194219476429165a2946593529374929642) = box26365_15_gram162_run32 :=
  run_from_eq row26365Orientation.signs 32 25 0xb084b074b483b382b082b472b372b28184217340824021307320b287b1a5a1656593b5a28742804270428432813270326381a26182618721532132403210b287a1868764529381438043635287427142614282613241a821842153212140a1657194219476429165a2946593529374929642 box26365_15_gram162_run0_eq (box26365_15_gram162_run32_eq)

def box26365_15_gram162 : Tree 12 := .close 57 0xb084b074b483b382b082b472b372b28184217340824021307320b287b1a5a1656593b5a28742804270428432813270326381a26182618721532132403210b287a1868764529381438043635287427142614282613241a821842153212140a1657194219476429165a2946593529374929642
private theorem box26365_15_gram162_checked : box26365_15_gram162.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram161_left = true :=
  Tree.checkToFrom_close_eq box26365_15_gram162_run (by decide +kernel)

private def box26365_15_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram161_right.bind (run row26365Orientation.signs 5 0x90419165659374929642))).map Grid.toRows)
private def box26365_15_gram163_run0 : Option (Grid 12) := box26365_15_gram163_run0Rows.map Grid.ofRows
private theorem box26365_15_gram163_run0_eq : (box26365_15_gram161_right.bind (run row26365Orientation.signs 5 0x90419165659374929642)) = box26365_15_gram163_run0 := by decide +kernel

private theorem box26365_15_gram163_run : box26365_15_gram161_right.bind (run row26365Orientation.signs 5 0x90419165659374929642) = box26365_15_gram163_run0 :=
  box26365_15_gram163_run0_eq

private def box26365_15_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram163_run0 0 0 2 4 (-97178848489302) false).map Grid.toRows)
private def box26365_15_gram163_left : Option (Grid 12) := box26365_15_gram163_leftRows.map Grid.ofRows
private theorem box26365_15_gram163_left_eq : splitChild? row26365Orientation.signs box26365_15_gram163_run0 0 0 2 4 (-97178848489302) false = box26365_15_gram163_left := by decide +kernel

private def box26365_15_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram163_run0 0 0 2 4 (-97178848489302) true).map Grid.toRows)
private def box26365_15_gram163_right : Option (Grid 12) := box26365_15_gram163_rightRows.map Grid.ofRows
private theorem box26365_15_gram163_right_eq : splitChild? row26365Orientation.signs box26365_15_gram163_run0 0 0 2 4 (-97178848489302) true = box26365_15_gram163_right := by decide +kernel

private def box26365_15_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram163_left.bind (run row26365Orientation.signs 32 0xb084b074b482b472b072b2818261b4808420b297b1a5a16561946593b082b97291428042b532813252a1a26182615261806132415321b9808160984021406310b287a186a165b0a4619421949864a064806465935293b483a8429042604263818761526184606340914071407120619474929072607296427642714290427042604232402140))).map Grid.toRows)
private def box26365_15_gram164_run0 : Option (Grid 12) := box26365_15_gram164_run0Rows.map Grid.ofRows
private theorem box26365_15_gram164_run0_eq : (box26365_15_gram163_left.bind (run row26365Orientation.signs 32 0xb084b074b482b472b072b2818261b4808420b297b1a5a16561946593b082b97291428042b532813252a1a26182615261806132415321b9808160984021406310b287a186a165b0a4619421949864a064806465935293b483a8429042604263818761526184606340914071407120619474929072607296427642714290427042604232402140)) = box26365_15_gram164_run0 := by decide +kernel

private def box26365_15_gram164_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram164_run0.bind (run row26365Orientation.signs 32 0xb084b074b482b472b072b2818261b4808420b297b1a5a16561946593b082b97291428042b532813252a1a26182615261806132415321b9808160984021406310b287a186a165))).map Grid.toRows)
private def box26365_15_gram164_run32 : Option (Grid 12) := box26365_15_gram164_run32Rows.map Grid.ofRows
private theorem box26365_15_gram164_run32_eq : (box26365_15_gram164_run0.bind (run row26365Orientation.signs 32 0xb084b074b482b472b072b2818261b4808420b297b1a5a16561946593b082b97291428042b532813252a1a26182615261806132415321b9808160984021406310b287a186a165)) = box26365_15_gram164_run32 := by decide +kernel

private def box26365_15_gram164_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram164_run32.bind (run row26365Orientation.signs 3 0xb084b074b482))).map Grid.toRows)
private def box26365_15_gram164_run64 : Option (Grid 12) := box26365_15_gram164_run64Rows.map Grid.ofRows
private theorem box26365_15_gram164_run64_eq : (box26365_15_gram164_run32.bind (run row26365Orientation.signs 3 0xb084b074b482)) = box26365_15_gram164_run64 := by decide +kernel

private theorem box26365_15_gram164_run : box26365_15_gram163_left.bind (run row26365Orientation.signs 67 0xb084b074b482b472b072b2818261b4808420b297b1a5a16561946593b082b97291428042b532813252a1a26182615261806132415321b9808160984021406310b287a186a165b0a4619421949864a064806465935293b483a8429042604263818761526184606340914071407120619474929072607296427642714290427042604232402140) = box26365_15_gram164_run64 :=
  run_from_eq row26365Orientation.signs 32 35 0xb084b074b482b472b072b2818261b4808420b297b1a5a16561946593b082b97291428042b532813252a1a26182615261806132415321b9808160984021406310b287a186a165b0a4619421949864a064806465935293b483a8429042604263818761526184606340914071407120619474929072607296427642714290427042604232402140 box26365_15_gram164_run0_eq (run_from_eq row26365Orientation.signs 32 3 0xb084b074b482b472b072b2818261b4808420b297b1a5a16561946593b082b97291428042b532813252a1a26182615261806132415321b9808160984021406310b287a186a165 box26365_15_gram164_run32_eq (box26365_15_gram164_run64_eq))

def box26365_15_gram164 : Tree 12 := .close 67 0xb084b074b482b472b072b2818261b4808420b297b1a5a16561946593b082b97291428042b532813252a1a26182615261806132415321b9808160984021406310b287a186a165b0a4619421949864a064806465935293b483a8429042604263818761526184606340914071407120619474929072607296427642714290427042604232402140
private theorem box26365_15_gram164_checked : box26365_15_gram164.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram163_left = true :=
  Tree.checkToFrom_close_eq box26365_15_gram164_run (by decide +kernel)

private def box26365_15_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram163_right.bind (run row26365Orientation.signs 6 0x804280618460609496429042))).map Grid.toRows)
private def box26365_15_gram165_run0 : Option (Grid 12) := box26365_15_gram165_run0Rows.map Grid.ofRows
private theorem box26365_15_gram165_run0_eq : (box26365_15_gram163_right.bind (run row26365Orientation.signs 6 0x804280618460609496429042)) = box26365_15_gram165_run0 := by decide +kernel

private theorem box26365_15_gram165_run : box26365_15_gram163_right.bind (run row26365Orientation.signs 6 0x804280618460609496429042) = box26365_15_gram165_run0 :=
  box26365_15_gram165_run0_eq

def box26365_15_gram165 : Tree 12 := .close 6 0x804280618460609496429042
private theorem box26365_15_gram165_checked : box26365_15_gram165.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram163_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram165_run (by decide +kernel)

def box26365_15_gram163 : Tree 12 := .split 5 0x90419165659374929642 2 4 (-97178848489302) box26365_15_gram164 box26365_15_gram165
private theorem box26365_15_gram163_checked : box26365_15_gram163.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram161_right = true :=
  Tree.checkToFrom_split_eq box26365_15_gram163_run box26365_15_gram163_left_eq box26365_15_gram163_right_eq box26365_15_gram164_checked box26365_15_gram165_checked

def box26365_15_gram161 : Tree 12 := .split 1 0x3240 2 9 (-198459952293450) box26365_15_gram162 box26365_15_gram163
private theorem box26365_15_gram161_checked : box26365_15_gram161.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram160_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram161_run box26365_15_gram161_left_eq box26365_15_gram161_right_eq box26365_15_gram162_checked box26365_15_gram163_checked

private def box26365_15_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram160_right.bind (run row26365Orientation.signs 9 0x804380428421214021989165986484629642))).map Grid.toRows)
private def box26365_15_gram166_run0 : Option (Grid 12) := box26365_15_gram166_run0Rows.map Grid.ofRows
private theorem box26365_15_gram166_run0_eq : (box26365_15_gram160_right.bind (run row26365Orientation.signs 9 0x804380428421214021989165986484629642)) = box26365_15_gram166_run0 := by decide +kernel

private theorem box26365_15_gram166_run : box26365_15_gram160_right.bind (run row26365Orientation.signs 9 0x804380428421214021989165986484629642) = box26365_15_gram166_run0 :=
  box26365_15_gram166_run0_eq

def box26365_15_gram166 : Tree 12 := .close 9 0x804380428421214021989165986484629642
private theorem box26365_15_gram166_checked : box26365_15_gram166.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram160_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram166_run (by decide +kernel)

def box26365_15_gram160 : Tree 12 := .split 1 0xa294 2 4 (-88118139216101) box26365_15_gram161 box26365_15_gram166
private theorem box26365_15_gram160_checked : box26365_15_gram160.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram159_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram160_run box26365_15_gram160_left_eq box26365_15_gram160_right_eq box26365_15_gram161_checked box26365_15_gram166_checked

private theorem box26365_15_gram167_run : box26365_15_gram159_right.bind (run row26365Orientation.signs 0 0x0) = box26365_15_gram159_right :=
  run_from_zero row26365Orientation.signs 0 box26365_15_gram159_right

private def box26365_15_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram159_right 0 0 2 4 (-88118139216101) false).map Grid.toRows)
private def box26365_15_gram167_left : Option (Grid 12) := box26365_15_gram167_leftRows.map Grid.ofRows
private theorem box26365_15_gram167_left_eq : splitChild? row26365Orientation.signs box26365_15_gram159_right 0 0 2 4 (-88118139216101) false = box26365_15_gram167_left := by decide +kernel

private def box26365_15_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram159_right 0 0 2 4 (-88118139216101) true).map Grid.toRows)
private def box26365_15_gram167_right : Option (Grid 12) := box26365_15_gram167_rightRows.map Grid.ofRows
private theorem box26365_15_gram167_right_eq : splitChild? row26365Orientation.signs box26365_15_gram159_right 0 0 2 4 (-88118139216101) true = box26365_15_gram167_right := by decide +kernel

private theorem box26365_15_gram168_run : box26365_15_gram167_left.bind (run row26365Orientation.signs 0 0x0) = box26365_15_gram167_left :=
  run_from_zero row26365Orientation.signs 0 box26365_15_gram167_left

private def box26365_15_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram167_left 0 0 2 9 (-175982141581470) false).map Grid.toRows)
private def box26365_15_gram168_left : Option (Grid 12) := box26365_15_gram168_leftRows.map Grid.ofRows
private theorem box26365_15_gram168_left_eq : splitChild? row26365Orientation.signs box26365_15_gram167_left 0 0 2 9 (-175982141581470) false = box26365_15_gram168_left := by decide +kernel

private def box26365_15_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram167_left 0 0 2 9 (-175982141581470) true).map Grid.toRows)
private def box26365_15_gram168_right : Option (Grid 12) := box26365_15_gram168_rightRows.map Grid.ofRows
private theorem box26365_15_gram168_right_eq : splitChild? row26365Orientation.signs box26365_15_gram167_left 0 0 2 9 (-175982141581470) true = box26365_15_gram168_right := by decide +kernel

private def box26365_15_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram168_left.bind (run row26365Orientation.signs 7 0xa297916565939072704274929642))).map Grid.toRows)
private def box26365_15_gram169_run0 : Option (Grid 12) := box26365_15_gram169_run0Rows.map Grid.ofRows
private theorem box26365_15_gram169_run0_eq : (box26365_15_gram168_left.bind (run row26365Orientation.signs 7 0xa297916565939072704274929642)) = box26365_15_gram169_run0 := by decide +kernel

private theorem box26365_15_gram169_run : box26365_15_gram168_left.bind (run row26365Orientation.signs 7 0xa297916565939072704274929642) = box26365_15_gram169_run0 :=
  box26365_15_gram169_run0_eq

private def box26365_15_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram169_run0 0 0 2 4 (-97178848489302) false).map Grid.toRows)
private def box26365_15_gram169_left : Option (Grid 12) := box26365_15_gram169_leftRows.map Grid.ofRows
private theorem box26365_15_gram169_left_eq : splitChild? row26365Orientation.signs box26365_15_gram169_run0 0 0 2 4 (-97178848489302) false = box26365_15_gram169_left := by decide +kernel

private def box26365_15_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram169_run0 0 0 2 4 (-97178848489302) true).map Grid.toRows)
private def box26365_15_gram169_right : Option (Grid 12) := box26365_15_gram169_rightRows.map Grid.ofRows
private theorem box26365_15_gram169_right_eq : splitChild? row26365Orientation.signs box26365_15_gram169_run0 0 0 2 4 (-97178848489302) true = box26365_15_gram169_right := by decide +kernel

private def box26365_15_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram169_left.bind (run row26365Orientation.signs 32 0xb1959185b964986485b2b582b482b182b972b472b681b281b471b27185218240842085bab1a5a165b5a2b18271428042813265a152a1a861a2618261526180613241a8212140b287b1a6a186a1656194219465938143b692a84263818761a2617621846093406340914071407130a297b287a18661946094736474929072a842a74296427642714290427042))).map Grid.toRows)
private def box26365_15_gram170_run0 : Option (Grid 12) := box26365_15_gram170_run0Rows.map Grid.ofRows
private theorem box26365_15_gram170_run0_eq : (box26365_15_gram169_left.bind (run row26365Orientation.signs 32 0xb1959185b964986485b2b582b482b182b972b472b681b281b471b27185218240842085bab1a5a165b5a2b18271428042813265a152a1a861a2618261526180613241a8212140b287b1a6a186a1656194219465938143b692a84263818761a2617621846093406340914071407130a297b287a18661946094736474929072a842a74296427642714290427042)) = box26365_15_gram170_run0 := by decide +kernel

private def box26365_15_gram170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram170_run0.bind (run row26365Orientation.signs 32 0xb1959185b964986485b2b582b482b182b972b472b681b281b471b27185218240842085bab1a5a165b5a2b18271428042813265a152a1a861a2618261526180613241a8212140b287b1a6a186))).map Grid.toRows)
private def box26365_15_gram170_run32 : Option (Grid 12) := box26365_15_gram170_run32Rows.map Grid.ofRows
private theorem box26365_15_gram170_run32_eq : (box26365_15_gram170_run0.bind (run row26365Orientation.signs 32 0xb1959185b964986485b2b582b482b182b972b472b681b281b471b27185218240842085bab1a5a165b5a2b18271428042813265a152a1a861a2618261526180613241a8212140b287b1a6a186)) = box26365_15_gram170_run32 := by decide +kernel

private def box26365_15_gram170_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram170_run32.bind (run row26365Orientation.signs 6 0xb1959185b964986485b2b582))).map Grid.toRows)
private def box26365_15_gram170_run64 : Option (Grid 12) := box26365_15_gram170_run64Rows.map Grid.ofRows
private theorem box26365_15_gram170_run64_eq : (box26365_15_gram170_run32.bind (run row26365Orientation.signs 6 0xb1959185b964986485b2b582)) = box26365_15_gram170_run64 := by decide +kernel

private theorem box26365_15_gram170_run : box26365_15_gram169_left.bind (run row26365Orientation.signs 70 0xb1959185b964986485b2b582b482b182b972b472b681b281b471b27185218240842085bab1a5a165b5a2b18271428042813265a152a1a861a2618261526180613241a8212140b287b1a6a186a1656194219465938143b692a84263818761a2617621846093406340914071407130a297b287a18661946094736474929072a842a74296427642714290427042) = box26365_15_gram170_run64 :=
  run_from_eq row26365Orientation.signs 32 38 0xb1959185b964986485b2b582b482b182b972b472b681b281b471b27185218240842085bab1a5a165b5a2b18271428042813265a152a1a861a2618261526180613241a8212140b287b1a6a186a1656194219465938143b692a84263818761a2617621846093406340914071407130a297b287a18661946094736474929072a842a74296427642714290427042 box26365_15_gram170_run0_eq (run_from_eq row26365Orientation.signs 32 6 0xb1959185b964986485b2b582b482b182b972b472b681b281b471b27185218240842085bab1a5a165b5a2b18271428042813265a152a1a861a2618261526180613241a8212140b287b1a6a186 box26365_15_gram170_run32_eq (box26365_15_gram170_run64_eq))

def box26365_15_gram170 : Tree 12 := .close 70 0xb1959185b964986485b2b582b482b182b972b472b681b281b471b27185218240842085bab1a5a165b5a2b18271428042813265a152a1a861a2618261526180613241a8212140b287b1a6a186a1656194219465938143b692a84263818761a2617621846093406340914071407130a297b287a18661946094736474929072a842a74296427642714290427042
private theorem box26365_15_gram170_checked : box26365_15_gram170.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram169_left = true :=
  Tree.checkToFrom_close_eq box26365_15_gram170_run (by decide +kernel)

private def box26365_15_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram169_right.bind (run row26365Orientation.signs 6 0x804280618460609496429042))).map Grid.toRows)
private def box26365_15_gram171_run0 : Option (Grid 12) := box26365_15_gram171_run0Rows.map Grid.ofRows
private theorem box26365_15_gram171_run0_eq : (box26365_15_gram169_right.bind (run row26365Orientation.signs 6 0x804280618460609496429042)) = box26365_15_gram171_run0 := by decide +kernel

private theorem box26365_15_gram171_run : box26365_15_gram169_right.bind (run row26365Orientation.signs 6 0x804280618460609496429042) = box26365_15_gram171_run0 :=
  box26365_15_gram171_run0_eq

def box26365_15_gram171 : Tree 12 := .close 6 0x804280618460609496429042
private theorem box26365_15_gram171_checked : box26365_15_gram171.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram169_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram171_run (by decide +kernel)

def box26365_15_gram169 : Tree 12 := .split 7 0xa297916565939072704274929642 2 4 (-97178848489302) box26365_15_gram170 box26365_15_gram171
private theorem box26365_15_gram169_checked : box26365_15_gram169.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram168_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram169_run box26365_15_gram169_left_eq box26365_15_gram169_right_eq box26365_15_gram170_checked box26365_15_gram171_checked

private def box26365_15_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram168_right.bind (run row26365Orientation.signs 3 0x907270427492))).map Grid.toRows)
private def box26365_15_gram172_run0 : Option (Grid 12) := box26365_15_gram172_run0Rows.map Grid.ofRows
private theorem box26365_15_gram172_run0_eq : (box26365_15_gram168_right.bind (run row26365Orientation.signs 3 0x907270427492)) = box26365_15_gram172_run0 := by decide +kernel

private theorem box26365_15_gram172_run : box26365_15_gram168_right.bind (run row26365Orientation.signs 3 0x907270427492) = box26365_15_gram172_run0 :=
  box26365_15_gram172_run0_eq

private def box26365_15_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram172_run0 0 0 2 4 (-97178848489302) false).map Grid.toRows)
private def box26365_15_gram172_left : Option (Grid 12) := box26365_15_gram172_leftRows.map Grid.ofRows
private theorem box26365_15_gram172_left_eq : splitChild? row26365Orientation.signs box26365_15_gram172_run0 0 0 2 4 (-97178848489302) false = box26365_15_gram172_left := by decide +kernel

private def box26365_15_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram172_run0 0 0 2 4 (-97178848489302) true).map Grid.toRows)
private def box26365_15_gram172_right : Option (Grid 12) := box26365_15_gram172_rightRows.map Grid.ofRows
private theorem box26365_15_gram172_right_eq : splitChild? row26365Orientation.signs box26365_15_gram172_run0 0 0 2 4 (-97178848489302) true = box26365_15_gram172_right := by decide +kernel

private def box26365_15_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram172_left.bind (run row26365Orientation.signs 32 0xb182b172b281b2718261b1a5a1658143b5a2b1827142813265a152a1a261826152613241846081602140b287b1a6a186a165619421946593b692a84260428761934063409140714091307120a297b2876394609474929072a74296427642714270422140))).map Grid.toRows)
private def box26365_15_gram173_run0 : Option (Grid 12) := box26365_15_gram173_run0Rows.map Grid.ofRows
private theorem box26365_15_gram173_run0_eq : (box26365_15_gram172_left.bind (run row26365Orientation.signs 32 0xb182b172b281b2718261b1a5a1658143b5a2b1827142813265a152a1a261826152613241846081602140b287b1a6a186a165619421946593b692a84260428761934063409140714091307120a297b2876394609474929072a74296427642714270422140)) = box26365_15_gram173_run0 := by decide +kernel

private def box26365_15_gram173_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram173_run0.bind (run row26365Orientation.signs 18 0xb182b172b281b2718261b1a5a1658143b5a2b1827142813265a152a1a261826152613241))).map Grid.toRows)
private def box26365_15_gram173_run32 : Option (Grid 12) := box26365_15_gram173_run32Rows.map Grid.ofRows
private theorem box26365_15_gram173_run32_eq : (box26365_15_gram173_run0.bind (run row26365Orientation.signs 18 0xb182b172b281b2718261b1a5a1658143b5a2b1827142813265a152a1a261826152613241)) = box26365_15_gram173_run32 := by decide +kernel

private theorem box26365_15_gram173_run : box26365_15_gram172_left.bind (run row26365Orientation.signs 50 0xb182b172b281b2718261b1a5a1658143b5a2b1827142813265a152a1a261826152613241846081602140b287b1a6a186a165619421946593b692a84260428761934063409140714091307120a297b2876394609474929072a74296427642714270422140) = box26365_15_gram173_run32 :=
  run_from_eq row26365Orientation.signs 32 18 0xb182b172b281b2718261b1a5a1658143b5a2b1827142813265a152a1a261826152613241846081602140b287b1a6a186a165619421946593b692a84260428761934063409140714091307120a297b2876394609474929072a74296427642714270422140 box26365_15_gram173_run0_eq (box26365_15_gram173_run32_eq)

def box26365_15_gram173 : Tree 12 := .close 50 0xb182b172b281b2718261b1a5a1658143b5a2b1827142813265a152a1a261826152613241846081602140b287b1a6a186a165619421946593b692a84260428761934063409140714091307120a297b2876394609474929072a74296427642714270422140
private theorem box26365_15_gram173_checked : box26365_15_gram173.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram172_left = true :=
  Tree.checkToFrom_close_eq box26365_15_gram173_run (by decide +kernel)

private def box26365_15_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram172_right.bind (run row26365Orientation.signs 6 0x804280618460609496429042))).map Grid.toRows)
private def box26365_15_gram174_run0 : Option (Grid 12) := box26365_15_gram174_run0Rows.map Grid.ofRows
private theorem box26365_15_gram174_run0_eq : (box26365_15_gram172_right.bind (run row26365Orientation.signs 6 0x804280618460609496429042)) = box26365_15_gram174_run0 := by decide +kernel

private theorem box26365_15_gram174_run : box26365_15_gram172_right.bind (run row26365Orientation.signs 6 0x804280618460609496429042) = box26365_15_gram174_run0 :=
  box26365_15_gram174_run0_eq

def box26365_15_gram174 : Tree 12 := .close 6 0x804280618460609496429042
private theorem box26365_15_gram174_checked : box26365_15_gram174.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram172_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram174_run (by decide +kernel)

def box26365_15_gram172 : Tree 12 := .split 3 0x907270427492 2 4 (-97178848489302) box26365_15_gram173 box26365_15_gram174
private theorem box26365_15_gram172_checked : box26365_15_gram172.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram168_right = true :=
  Tree.checkToFrom_split_eq box26365_15_gram172_run box26365_15_gram172_left_eq box26365_15_gram172_right_eq box26365_15_gram173_checked box26365_15_gram174_checked

def box26365_15_gram168 : Tree 12 := .split 0 0x0 2 9 (-175982141581470) box26365_15_gram169 box26365_15_gram172
private theorem box26365_15_gram168_checked : box26365_15_gram168.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram167_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram168_run box26365_15_gram168_left_eq box26365_15_gram168_right_eq box26365_15_gram169_checked box26365_15_gram172_checked

private def box26365_15_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram167_right.bind (run row26365Orientation.signs 12 0x807280428460874084306072764280427042804374928462))).map Grid.toRows)
private def box26365_15_gram175_run0 : Option (Grid 12) := box26365_15_gram175_run0Rows.map Grid.ofRows
private theorem box26365_15_gram175_run0_eq : (box26365_15_gram167_right.bind (run row26365Orientation.signs 12 0x807280428460874084306072764280427042804374928462)) = box26365_15_gram175_run0 := by decide +kernel

private theorem box26365_15_gram175_run : box26365_15_gram167_right.bind (run row26365Orientation.signs 12 0x807280428460874084306072764280427042804374928462) = box26365_15_gram175_run0 :=
  box26365_15_gram175_run0_eq

def box26365_15_gram175 : Tree 12 := .close 12 0x807280428460874084306072764280427042804374928462
private theorem box26365_15_gram175_checked : box26365_15_gram175.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram167_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram175_run (by decide +kernel)

def box26365_15_gram167 : Tree 12 := .split 0 0x0 2 4 (-88118139216101) box26365_15_gram168 box26365_15_gram175
private theorem box26365_15_gram167_checked : box26365_15_gram167.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram159_right = true :=
  Tree.checkToFrom_split_eq box26365_15_gram167_run box26365_15_gram167_left_eq box26365_15_gram167_right_eq box26365_15_gram168_checked box26365_15_gram175_checked

def box26365_15_gram159 : Tree 12 := .split 0 0x0 2 9 (-187221046937460) box26365_15_gram160 box26365_15_gram167
private theorem box26365_15_gram159_checked : box26365_15_gram159.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram158_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram159_run box26365_15_gram159_left_eq box26365_15_gram159_right_eq box26365_15_gram160_checked box26365_15_gram167_checked

private def box26365_15_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram158_right.bind (run row26365Orientation.signs 10 0x8240842082a6a896a2949864a264804384629642))).map Grid.toRows)
private def box26365_15_gram176_run0 : Option (Grid 12) := box26365_15_gram176_run0Rows.map Grid.ofRows
private theorem box26365_15_gram176_run0_eq : (box26365_15_gram158_right.bind (run row26365Orientation.signs 10 0x8240842082a6a896a2949864a264804384629642)) = box26365_15_gram176_run0 := by decide +kernel

private theorem box26365_15_gram176_run : box26365_15_gram158_right.bind (run row26365Orientation.signs 10 0x8240842082a6a896a2949864a264804384629642) = box26365_15_gram176_run0 :=
  box26365_15_gram176_run0_eq

def box26365_15_gram176 : Tree 12 := .close 10 0x8240842082a6a896a2949864a264804384629642
private theorem box26365_15_gram176_checked : box26365_15_gram176.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram158_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram176_run (by decide +kernel)

def box26365_15_gram158 : Tree 12 := .split 0 0x0 2 4 (-69996720669698) box26365_15_gram159 box26365_15_gram176
private theorem box26365_15_gram158_checked : box26365_15_gram158.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram157_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram158_run box26365_15_gram158_left_eq box26365_15_gram158_right_eq box26365_15_gram159_checked box26365_15_gram176_checked

private theorem box26365_15_gram177_run : box26365_15_gram157_right.bind (run row26365Orientation.signs 0 0x0) = box26365_15_gram157_right :=
  run_from_zero row26365Orientation.signs 0 box26365_15_gram157_right

private def box26365_15_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram157_right 0 0 2 4 (-69996720669698) false).map Grid.toRows)
private def box26365_15_gram177_left : Option (Grid 12) := box26365_15_gram177_leftRows.map Grid.ofRows
private theorem box26365_15_gram177_left_eq : splitChild? row26365Orientation.signs box26365_15_gram157_right 0 0 2 4 (-69996720669698) false = box26365_15_gram177_left := by decide +kernel

private def box26365_15_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram157_right 0 0 2 4 (-69996720669698) true).map Grid.toRows)
private def box26365_15_gram177_right : Option (Grid 12) := box26365_15_gram177_rightRows.map Grid.ofRows
private theorem box26365_15_gram177_right_eq : splitChild? row26365Orientation.signs box26365_15_gram157_right 0 0 2 4 (-69996720669698) true = box26365_15_gram177_right := by decide +kernel

private theorem box26365_15_gram178_run : box26365_15_gram177_left.bind (run row26365Orientation.signs 0 0x0) = box26365_15_gram177_left :=
  run_from_zero row26365Orientation.signs 0 box26365_15_gram177_left

private def box26365_15_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram177_left 0 0 2 9 (-142265425513501) false).map Grid.toRows)
private def box26365_15_gram178_left : Option (Grid 12) := box26365_15_gram178_leftRows.map Grid.ofRows
private theorem box26365_15_gram178_left_eq : splitChild? row26365Orientation.signs box26365_15_gram177_left 0 0 2 9 (-142265425513501) false = box26365_15_gram178_left := by decide +kernel

private def box26365_15_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram177_left 0 0 2 9 (-142265425513501) true).map Grid.toRows)
private def box26365_15_gram178_right : Option (Grid 12) := box26365_15_gram178_rightRows.map Grid.ofRows
private theorem box26365_15_gram178_right_eq : splitChild? row26365Orientation.signs box26365_15_gram177_left 0 0 2 9 (-142265425513501) true = box26365_15_gram178_right := by decide +kernel

private theorem box26365_15_gram179_run : box26365_15_gram178_left.bind (run row26365Orientation.signs 0 0x0) = box26365_15_gram178_left :=
  run_from_zero row26365Orientation.signs 0 box26365_15_gram178_left

private def box26365_15_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram178_left 0 0 2 4 (-88118139216101) false).map Grid.toRows)
private def box26365_15_gram179_left : Option (Grid 12) := box26365_15_gram179_leftRows.map Grid.ofRows
private theorem box26365_15_gram179_left_eq : splitChild? row26365Orientation.signs box26365_15_gram178_left 0 0 2 4 (-88118139216101) false = box26365_15_gram179_left := by decide +kernel

private def box26365_15_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram178_left 0 0 2 4 (-88118139216101) true).map Grid.toRows)
private def box26365_15_gram179_right : Option (Grid 12) := box26365_15_gram179_rightRows.map Grid.ofRows
private theorem box26365_15_gram179_right_eq : splitChild? row26365Orientation.signs box26365_15_gram178_left 0 0 2 4 (-88118139216101) true = box26365_15_gram179_right := by decide +kernel

private theorem box26365_15_gram180_run : box26365_15_gram179_left.bind (run row26365Orientation.signs 0 0x0) = box26365_15_gram179_left :=
  run_from_zero row26365Orientation.signs 0 box26365_15_gram179_left

private def box26365_15_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram179_left 0 0 2 9 (-153504330869491) false).map Grid.toRows)
private def box26365_15_gram180_left : Option (Grid 12) := box26365_15_gram180_leftRows.map Grid.ofRows
private theorem box26365_15_gram180_left_eq : splitChild? row26365Orientation.signs box26365_15_gram179_left 0 0 2 9 (-153504330869491) false = box26365_15_gram180_left := by decide +kernel

private def box26365_15_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram179_left 0 0 2 9 (-153504330869491) true).map Grid.toRows)
private def box26365_15_gram180_right : Option (Grid 12) := box26365_15_gram180_rightRows.map Grid.ofRows
private theorem box26365_15_gram180_right_eq : splitChild? row26365Orientation.signs box26365_15_gram179_left 0 0 2 9 (-153504330869491) true = box26365_15_gram180_right := by decide +kernel

private def box26365_15_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram180_left.bind (run row26365Orientation.signs 3 0x907270427492))).map Grid.toRows)
private def box26365_15_gram181_run0 : Option (Grid 12) := box26365_15_gram181_run0Rows.map Grid.ofRows
private theorem box26365_15_gram181_run0_eq : (box26365_15_gram180_left.bind (run row26365Orientation.signs 3 0x907270427492)) = box26365_15_gram181_run0 := by decide +kernel

private theorem box26365_15_gram181_run : box26365_15_gram180_left.bind (run row26365Orientation.signs 3 0x907270427492) = box26365_15_gram181_run0 :=
  box26365_15_gram181_run0_eq

private def box26365_15_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram181_run0 0 0 2 4 (-97178848489302) false).map Grid.toRows)
private def box26365_15_gram181_left : Option (Grid 12) := box26365_15_gram181_leftRows.map Grid.ofRows
private theorem box26365_15_gram181_left_eq : splitChild? row26365Orientation.signs box26365_15_gram181_run0 0 0 2 4 (-97178848489302) false = box26365_15_gram181_left := by decide +kernel

private def box26365_15_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram181_run0 0 0 2 4 (-97178848489302) true).map Grid.toRows)
private def box26365_15_gram181_right : Option (Grid 12) := box26365_15_gram181_rightRows.map Grid.ofRows
private theorem box26365_15_gram181_right_eq : splitChild? row26365Orientation.signs box26365_15_gram181_run0 0 0 2 4 (-97178848489302) true = box26365_15_gram181_right := by decide +kernel

private def box26365_15_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram181_left.bind (run row26365Orientation.signs 32 0xb084b074b482b472b072b28182618420b297b1a5a1658143b5a2804265a152a1a2618261a251b980986084602140a186a165b0a4619421949864a064806465935293b483a8429042604284609340634091409130a297b2876394609490728742964270423240))).map Grid.toRows)
private def box26365_15_gram182_run0 : Option (Grid 12) := box26365_15_gram182_run0Rows.map Grid.ofRows
private theorem box26365_15_gram182_run0_eq : (box26365_15_gram181_left.bind (run row26365Orientation.signs 32 0xb084b074b482b472b072b28182618420b297b1a5a1658143b5a2804265a152a1a2618261a251b980986084602140a186a165b0a4619421949864a064806465935293b483a8429042604284609340634091409130a297b2876394609490728742964270423240)) = box26365_15_gram182_run0 := by decide +kernel

private def box26365_15_gram182_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram182_run0.bind (run row26365Orientation.signs 19 0xb084b074b482b472b072b28182618420b297b1a5a1658143b5a2804265a152a1a2618261a251))).map Grid.toRows)
private def box26365_15_gram182_run32 : Option (Grid 12) := box26365_15_gram182_run32Rows.map Grid.ofRows
private theorem box26365_15_gram182_run32_eq : (box26365_15_gram182_run0.bind (run row26365Orientation.signs 19 0xb084b074b482b472b072b28182618420b297b1a5a1658143b5a2804265a152a1a2618261a251)) = box26365_15_gram182_run32 := by decide +kernel

private theorem box26365_15_gram182_run : box26365_15_gram181_left.bind (run row26365Orientation.signs 51 0xb084b074b482b472b072b28182618420b297b1a5a1658143b5a2804265a152a1a2618261a251b980986084602140a186a165b0a4619421949864a064806465935293b483a8429042604284609340634091409130a297b2876394609490728742964270423240) = box26365_15_gram182_run32 :=
  run_from_eq row26365Orientation.signs 32 19 0xb084b074b482b472b072b28182618420b297b1a5a1658143b5a2804265a152a1a2618261a251b980986084602140a186a165b0a4619421949864a064806465935293b483a8429042604284609340634091409130a297b2876394609490728742964270423240 box26365_15_gram182_run0_eq (box26365_15_gram182_run32_eq)

def box26365_15_gram182 : Tree 12 := .close 51 0xb084b074b482b472b072b28182618420b297b1a5a1658143b5a2804265a152a1a2618261a251b980986084602140a186a165b0a4619421949864a064806465935293b483a8429042604284609340634091409130a297b2876394609490728742964270423240
private theorem box26365_15_gram182_checked : box26365_15_gram182.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram181_left = true :=
  Tree.checkToFrom_close_eq box26365_15_gram182_run (by decide +kernel)

private def box26365_15_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram181_right.bind (run row26365Orientation.signs 6 0x804280618460609496429042))).map Grid.toRows)
private def box26365_15_gram183_run0 : Option (Grid 12) := box26365_15_gram183_run0Rows.map Grid.ofRows
private theorem box26365_15_gram183_run0_eq : (box26365_15_gram181_right.bind (run row26365Orientation.signs 6 0x804280618460609496429042)) = box26365_15_gram183_run0 := by decide +kernel

private theorem box26365_15_gram183_run : box26365_15_gram181_right.bind (run row26365Orientation.signs 6 0x804280618460609496429042) = box26365_15_gram183_run0 :=
  box26365_15_gram183_run0_eq

def box26365_15_gram183 : Tree 12 := .close 6 0x804280618460609496429042
private theorem box26365_15_gram183_checked : box26365_15_gram183.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram181_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram183_run (by decide +kernel)

def box26365_15_gram181 : Tree 12 := .split 3 0x907270427492 2 4 (-97178848489302) box26365_15_gram182 box26365_15_gram183
private theorem box26365_15_gram181_checked : box26365_15_gram181.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram180_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram181_run box26365_15_gram181_left_eq box26365_15_gram181_right_eq box26365_15_gram182_checked box26365_15_gram183_checked

private def box26365_15_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram180_right.bind (run row26365Orientation.signs 1 0x7492))).map Grid.toRows)
private def box26365_15_gram184_run0 : Option (Grid 12) := box26365_15_gram184_run0Rows.map Grid.ofRows
private theorem box26365_15_gram184_run0_eq : (box26365_15_gram180_right.bind (run row26365Orientation.signs 1 0x7492)) = box26365_15_gram184_run0 := by decide +kernel

private theorem box26365_15_gram184_run : box26365_15_gram180_right.bind (run row26365Orientation.signs 1 0x7492) = box26365_15_gram184_run0 :=
  box26365_15_gram184_run0_eq

private def box26365_15_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram184_run0 0 0 2 4 (-97178848489302) false).map Grid.toRows)
private def box26365_15_gram184_left : Option (Grid 12) := box26365_15_gram184_leftRows.map Grid.ofRows
private theorem box26365_15_gram184_left_eq : splitChild? row26365Orientation.signs box26365_15_gram184_run0 0 0 2 4 (-97178848489302) false = box26365_15_gram184_left := by decide +kernel

private def box26365_15_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram184_run0 0 0 2 4 (-97178848489302) true).map Grid.toRows)
private def box26365_15_gram184_right : Option (Grid 12) := box26365_15_gram184_rightRows.map Grid.ofRows
private theorem box26365_15_gram184_right_eq : splitChild? row26365Orientation.signs box26365_15_gram184_run0 0 0 2 4 (-97178848489302) true = box26365_15_gram184_right := by decide +kernel

private def box26365_15_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram184_left.bind (run row26365Orientation.signs 4 0x9072704274923240))).map Grid.toRows)
private def box26365_15_gram185_run0 : Option (Grid 12) := box26365_15_gram185_run0Rows.map Grid.ofRows
private theorem box26365_15_gram185_run0_eq : (box26365_15_gram184_left.bind (run row26365Orientation.signs 4 0x9072704274923240)) = box26365_15_gram185_run0 := by decide +kernel

private theorem box26365_15_gram185_run : box26365_15_gram184_left.bind (run row26365Orientation.signs 4 0x9072704274923240) = box26365_15_gram185_run0 :=
  box26365_15_gram185_run0_eq

private def box26365_15_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram185_run0 0 0 2 9 (-147884878191496) false).map Grid.toRows)
private def box26365_15_gram185_left : Option (Grid 12) := box26365_15_gram185_leftRows.map Grid.ofRows
private theorem box26365_15_gram185_left_eq : splitChild? row26365Orientation.signs box26365_15_gram185_run0 0 0 2 9 (-147884878191496) false = box26365_15_gram185_left := by decide +kernel

private def box26365_15_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram185_run0 0 0 2 9 (-147884878191496) true).map Grid.toRows)
private def box26365_15_gram185_right : Option (Grid 12) := box26365_15_gram185_rightRows.map Grid.ofRows
private theorem box26365_15_gram185_right_eq : splitChild? row26365Orientation.signs box26365_15_gram185_run0 0 0 2 9 (-147884878191496) true = box26365_15_gram185_right := by decide +kernel

private def box26365_15_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram185_left.bind (run row26365Orientation.signs 22 0xa165a16265a1a25165212140a186a165619465935293a82132902190934091409130a297a165659396429042))).map Grid.toRows)
private def box26365_15_gram186_run0 : Option (Grid 12) := box26365_15_gram186_run0Rows.map Grid.ofRows
private theorem box26365_15_gram186_run0_eq : (box26365_15_gram185_left.bind (run row26365Orientation.signs 22 0xa165a16265a1a25165212140a186a165619465935293a82132902190934091409130a297a165659396429042)) = box26365_15_gram186_run0 := by decide +kernel

private theorem box26365_15_gram186_run : box26365_15_gram185_left.bind (run row26365Orientation.signs 22 0xa165a16265a1a25165212140a186a165619465935293a82132902190934091409130a297a165659396429042) = box26365_15_gram186_run0 :=
  box26365_15_gram186_run0_eq

def box26365_15_gram186 : Tree 12 := .close 22 0xa165a16265a1a25165212140a186a165619465935293a82132902190934091409130a297a165659396429042
private theorem box26365_15_gram186_checked : box26365_15_gram186.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram185_left = true :=
  Tree.checkToFrom_close_eq box26365_15_gram186_run (by decide +kernel)

private def box26365_15_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram185_right.bind (run row26365Orientation.signs 3 0x942090429072))).map Grid.toRows)
private def box26365_15_gram187_run0 : Option (Grid 12) := box26365_15_gram187_run0Rows.map Grid.ofRows
private theorem box26365_15_gram187_run0_eq : (box26365_15_gram185_right.bind (run row26365Orientation.signs 3 0x942090429072)) = box26365_15_gram187_run0 := by decide +kernel

private theorem box26365_15_gram187_run : box26365_15_gram185_right.bind (run row26365Orientation.signs 3 0x942090429072) = box26365_15_gram187_run0 :=
  box26365_15_gram187_run0_eq

def box26365_15_gram187 : Tree 12 := .close 3 0x942090429072
private theorem box26365_15_gram187_checked : box26365_15_gram187.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram185_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram187_run (by decide +kernel)

def box26365_15_gram185 : Tree 12 := .split 4 0x9072704274923240 2 9 (-147884878191496) box26365_15_gram186 box26365_15_gram187
private theorem box26365_15_gram185_checked : box26365_15_gram185.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram184_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram185_run box26365_15_gram185_left_eq box26365_15_gram185_right_eq box26365_15_gram186_checked box26365_15_gram187_checked

private def box26365_15_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram184_right.bind (run row26365Orientation.signs 7 0x8043804284606094907296427042))).map Grid.toRows)
private def box26365_15_gram188_run0 : Option (Grid 12) := box26365_15_gram188_run0Rows.map Grid.ofRows
private theorem box26365_15_gram188_run0_eq : (box26365_15_gram184_right.bind (run row26365Orientation.signs 7 0x8043804284606094907296427042)) = box26365_15_gram188_run0 := by decide +kernel

private theorem box26365_15_gram188_run : box26365_15_gram184_right.bind (run row26365Orientation.signs 7 0x8043804284606094907296427042) = box26365_15_gram188_run0 :=
  box26365_15_gram188_run0_eq

def box26365_15_gram188 : Tree 12 := .close 7 0x8043804284606094907296427042
private theorem box26365_15_gram188_checked : box26365_15_gram188.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram184_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram188_run (by decide +kernel)

def box26365_15_gram184 : Tree 12 := .split 1 0x7492 2 4 (-97178848489302) box26365_15_gram185 box26365_15_gram188
private theorem box26365_15_gram184_checked : box26365_15_gram184.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram180_right = true :=
  Tree.checkToFrom_split_eq box26365_15_gram184_run box26365_15_gram184_left_eq box26365_15_gram184_right_eq box26365_15_gram185_checked box26365_15_gram188_checked

def box26365_15_gram180 : Tree 12 := .split 0 0x0 2 9 (-153504330869491) box26365_15_gram181 box26365_15_gram184
private theorem box26365_15_gram180_checked : box26365_15_gram180.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram179_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram180_run box26365_15_gram180_left_eq box26365_15_gram180_right_eq box26365_15_gram181_checked box26365_15_gram184_checked

private def box26365_15_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram179_right.bind (run row26365Orientation.signs 11 0x80728042847087408430872080427042804374928462))).map Grid.toRows)
private def box26365_15_gram189_run0 : Option (Grid 12) := box26365_15_gram189_run0Rows.map Grid.ofRows
private theorem box26365_15_gram189_run0_eq : (box26365_15_gram179_right.bind (run row26365Orientation.signs 11 0x80728042847087408430872080427042804374928462)) = box26365_15_gram189_run0 := by decide +kernel

private theorem box26365_15_gram189_run : box26365_15_gram179_right.bind (run row26365Orientation.signs 11 0x80728042847087408430872080427042804374928462) = box26365_15_gram189_run0 :=
  box26365_15_gram189_run0_eq

def box26365_15_gram189 : Tree 12 := .close 11 0x80728042847087408430872080427042804374928462
private theorem box26365_15_gram189_checked : box26365_15_gram189.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram179_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram189_run (by decide +kernel)

def box26365_15_gram179 : Tree 12 := .split 0 0x0 2 4 (-88118139216101) box26365_15_gram180 box26365_15_gram189
private theorem box26365_15_gram179_checked : box26365_15_gram179.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram178_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram179_run box26365_15_gram179_left_eq box26365_15_gram179_right_eq box26365_15_gram180_checked box26365_15_gram189_checked

private theorem box26365_15_gram190_run : box26365_15_gram178_right.bind (run row26365Orientation.signs 0 0x0) = box26365_15_gram178_right :=
  run_from_zero row26365Orientation.signs 0 box26365_15_gram178_right

private def box26365_15_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram178_right 0 0 2 4 (-88118139216101) false).map Grid.toRows)
private def box26365_15_gram190_left : Option (Grid 12) := box26365_15_gram190_leftRows.map Grid.ofRows
private theorem box26365_15_gram190_left_eq : splitChild? row26365Orientation.signs box26365_15_gram178_right 0 0 2 4 (-88118139216101) false = box26365_15_gram190_left := by decide +kernel

private def box26365_15_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram178_right 0 0 2 4 (-88118139216101) true).map Grid.toRows)
private def box26365_15_gram190_right : Option (Grid 12) := box26365_15_gram190_rightRows.map Grid.ofRows
private theorem box26365_15_gram190_right_eq : splitChild? row26365Orientation.signs box26365_15_gram178_right 0 0 2 4 (-88118139216101) true = box26365_15_gram190_right := by decide +kernel

private def box26365_15_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram190_left.bind (run row26365Orientation.signs 5 0x7042a264804374928432))).map Grid.toRows)
private def box26365_15_gram191_run0 : Option (Grid 12) := box26365_15_gram191_run0Rows.map Grid.ofRows
private theorem box26365_15_gram191_run0_eq : (box26365_15_gram190_left.bind (run row26365Orientation.signs 5 0x7042a264804374928432)) = box26365_15_gram191_run0 := by decide +kernel

private theorem box26365_15_gram191_run : box26365_15_gram190_left.bind (run row26365Orientation.signs 5 0x7042a264804374928432) = box26365_15_gram191_run0 :=
  box26365_15_gram191_run0_eq

private def box26365_15_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram191_run0 0 0 2 9 (-131026520157511) false).map Grid.toRows)
private def box26365_15_gram191_left : Option (Grid 12) := box26365_15_gram191_leftRows.map Grid.ofRows
private theorem box26365_15_gram191_left_eq : splitChild? row26365Orientation.signs box26365_15_gram191_run0 0 0 2 9 (-131026520157511) false = box26365_15_gram191_left := by decide +kernel

private def box26365_15_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram191_run0 0 0 2 9 (-131026520157511) true).map Grid.toRows)
private def box26365_15_gram191_right : Option (Grid 12) := box26365_15_gram191_rightRows.map Grid.ofRows
private theorem box26365_15_gram191_right_eq : splitChild? row26365Orientation.signs box26365_15_gram191_run0 0 0 2 9 (-131026520157511) true = box26365_15_gram191_right := by decide +kernel

private def box26365_15_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram191_left.bind (run row26365Orientation.signs 1 0x7492))).map Grid.toRows)
private def box26365_15_gram192_run0 : Option (Grid 12) := box26365_15_gram192_run0Rows.map Grid.ofRows
private theorem box26365_15_gram192_run0_eq : (box26365_15_gram191_left.bind (run row26365Orientation.signs 1 0x7492)) = box26365_15_gram192_run0 := by decide +kernel

private theorem box26365_15_gram192_run : box26365_15_gram191_left.bind (run row26365Orientation.signs 1 0x7492) = box26365_15_gram192_run0 :=
  box26365_15_gram192_run0_eq

private def box26365_15_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram192_run0 0 0 2 4 (-97178848489302) false).map Grid.toRows)
private def box26365_15_gram192_left : Option (Grid 12) := box26365_15_gram192_leftRows.map Grid.ofRows
private theorem box26365_15_gram192_left_eq : splitChild? row26365Orientation.signs box26365_15_gram192_run0 0 0 2 4 (-97178848489302) false = box26365_15_gram192_left := by decide +kernel

private def box26365_15_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram192_run0 0 0 2 4 (-97178848489302) true).map Grid.toRows)
private def box26365_15_gram192_right : Option (Grid 12) := box26365_15_gram192_rightRows.map Grid.ofRows
private theorem box26365_15_gram192_right_eq : splitChild? row26365Orientation.signs box26365_15_gram192_run0 0 0 2 4 (-97178848489302) true = box26365_15_gram192_right := by decide +kernel

private def box26365_15_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram192_left.bind (run row26365Orientation.signs 2 0x70627642))).map Grid.toRows)
private def box26365_15_gram193_run0 : Option (Grid 12) := box26365_15_gram193_run0Rows.map Grid.ofRows
private theorem box26365_15_gram193_run0_eq : (box26365_15_gram192_left.bind (run row26365Orientation.signs 2 0x70627642)) = box26365_15_gram193_run0 := by decide +kernel

private theorem box26365_15_gram193_run : box26365_15_gram192_left.bind (run row26365Orientation.signs 2 0x70627642) = box26365_15_gram193_run0 :=
  box26365_15_gram193_run0_eq

private def box26365_15_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram193_run0 0 0 2 9 (-136645972835506) false).map Grid.toRows)
private def box26365_15_gram193_left : Option (Grid 12) := box26365_15_gram193_leftRows.map Grid.ofRows
private theorem box26365_15_gram193_left_eq : splitChild? row26365Orientation.signs box26365_15_gram193_run0 0 0 2 9 (-136645972835506) false = box26365_15_gram193_left := by decide +kernel

private def box26365_15_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram193_run0 0 0 2 9 (-136645972835506) true).map Grid.toRows)
private def box26365_15_gram193_right : Option (Grid 12) := box26365_15_gram193_rightRows.map Grid.ofRows
private theorem box26365_15_gram193_right_eq : splitChild? row26365Orientation.signs box26365_15_gram193_run0 0 0 2 9 (-136645972835506) true = box26365_15_gram193_right := by decide +kernel

private def box26365_15_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram193_left.bind (run row26365Orientation.signs 4 0x7092907270427492))).map Grid.toRows)
private def box26365_15_gram194_run0 : Option (Grid 12) := box26365_15_gram194_run0Rows.map Grid.ofRows
private theorem box26365_15_gram194_run0_eq : (box26365_15_gram193_left.bind (run row26365Orientation.signs 4 0x7092907270427492)) = box26365_15_gram194_run0 := by decide +kernel

private theorem box26365_15_gram194_run : box26365_15_gram193_left.bind (run row26365Orientation.signs 4 0x7092907270427492) = box26365_15_gram194_run0 :=
  box26365_15_gram194_run0_eq

def box26365_15_gram194 : Tree 12 := .close 4 0x7092907270427492
private theorem box26365_15_gram194_checked : box26365_15_gram194.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram193_left = true :=
  Tree.checkToFrom_close_eq box26365_15_gram194_run (by decide +kernel)

private def box26365_15_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram193_right.bind (run row26365Orientation.signs 3 0x209770929042))).map Grid.toRows)
private def box26365_15_gram195_run0 : Option (Grid 12) := box26365_15_gram195_run0Rows.map Grid.ofRows
private theorem box26365_15_gram195_run0_eq : (box26365_15_gram193_right.bind (run row26365Orientation.signs 3 0x209770929042)) = box26365_15_gram195_run0 := by decide +kernel

private theorem box26365_15_gram195_run : box26365_15_gram193_right.bind (run row26365Orientation.signs 3 0x209770929042) = box26365_15_gram195_run0 :=
  box26365_15_gram195_run0_eq

def box26365_15_gram195 : Tree 12 := .close 3 0x209770929042
private theorem box26365_15_gram195_checked : box26365_15_gram195.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram193_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram195_run (by decide +kernel)

def box26365_15_gram193 : Tree 12 := .split 2 0x70627642 2 9 (-136645972835506) box26365_15_gram194 box26365_15_gram195
private theorem box26365_15_gram193_checked : box26365_15_gram193.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram192_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram193_run box26365_15_gram193_left_eq box26365_15_gram193_right_eq box26365_15_gram194_checked box26365_15_gram195_checked

private def box26365_15_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram192_right.bind (run row26365Orientation.signs 3 0x907290427042))).map Grid.toRows)
private def box26365_15_gram196_run0 : Option (Grid 12) := box26365_15_gram196_run0Rows.map Grid.ofRows
private theorem box26365_15_gram196_run0_eq : (box26365_15_gram192_right.bind (run row26365Orientation.signs 3 0x907290427042)) = box26365_15_gram196_run0 := by decide +kernel

private theorem box26365_15_gram196_run : box26365_15_gram192_right.bind (run row26365Orientation.signs 3 0x907290427042) = box26365_15_gram196_run0 :=
  box26365_15_gram196_run0_eq

def box26365_15_gram196 : Tree 12 := .close 3 0x907290427042
private theorem box26365_15_gram196_checked : box26365_15_gram196.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram192_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram196_run (by decide +kernel)

def box26365_15_gram192 : Tree 12 := .split 1 0x7492 2 4 (-97178848489302) box26365_15_gram193 box26365_15_gram196
private theorem box26365_15_gram192_checked : box26365_15_gram192.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram191_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram192_run box26365_15_gram192_left_eq box26365_15_gram192_right_eq box26365_15_gram193_checked box26365_15_gram196_checked

private def box26365_15_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram191_right.bind (run row26365Orientation.signs 32 0xa274a293a9537492a342a432a321532193409240324021404297a386a1652194a27452939072a8428460326093406340914074206310a297916470647692749260929072a96296429042))).map Grid.toRows)
private def box26365_15_gram197_run0 : Option (Grid 12) := box26365_15_gram197_run0Rows.map Grid.ofRows
private theorem box26365_15_gram197_run0_eq : (box26365_15_gram191_right.bind (run row26365Orientation.signs 32 0xa274a293a9537492a342a432a321532193409240324021404297a386a1652194a27452939072a8428460326093406340914074206310a297916470647692749260929072a96296429042)) = box26365_15_gram197_run0 := by decide +kernel

private def box26365_15_gram197_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram197_run0.bind (run row26365Orientation.signs 5 0xa274a293a9537492a342))).map Grid.toRows)
private def box26365_15_gram197_run32 : Option (Grid 12) := box26365_15_gram197_run32Rows.map Grid.ofRows
private theorem box26365_15_gram197_run32_eq : (box26365_15_gram197_run0.bind (run row26365Orientation.signs 5 0xa274a293a9537492a342)) = box26365_15_gram197_run32 := by decide +kernel

private theorem box26365_15_gram197_run : box26365_15_gram191_right.bind (run row26365Orientation.signs 37 0xa274a293a9537492a342a432a321532193409240324021404297a386a1652194a27452939072a8428460326093406340914074206310a297916470647692749260929072a96296429042) = box26365_15_gram197_run32 :=
  run_from_eq row26365Orientation.signs 32 5 0xa274a293a9537492a342a432a321532193409240324021404297a386a1652194a27452939072a8428460326093406340914074206310a297916470647692749260929072a96296429042 box26365_15_gram197_run0_eq (box26365_15_gram197_run32_eq)

def box26365_15_gram197 : Tree 12 := .close 37 0xa274a293a9537492a342a432a321532193409240324021404297a386a1652194a27452939072a8428460326093406340914074206310a297916470647692749260929072a96296429042
private theorem box26365_15_gram197_checked : box26365_15_gram197.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram191_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram197_run (by decide +kernel)

def box26365_15_gram191 : Tree 12 := .split 5 0x7042a264804374928432 2 9 (-131026520157511) box26365_15_gram192 box26365_15_gram197
private theorem box26365_15_gram191_checked : box26365_15_gram191.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram190_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram191_run box26365_15_gram191_left_eq box26365_15_gram191_right_eq box26365_15_gram192_checked box26365_15_gram197_checked

private def box26365_15_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram190_right.bind (run row26365Orientation.signs 14 0x74207064604260818143804284308042843076428042804374928462))).map Grid.toRows)
private def box26365_15_gram198_run0 : Option (Grid 12) := box26365_15_gram198_run0Rows.map Grid.ofRows
private theorem box26365_15_gram198_run0_eq : (box26365_15_gram190_right.bind (run row26365Orientation.signs 14 0x74207064604260818143804284308042843076428042804374928462)) = box26365_15_gram198_run0 := by decide +kernel

private theorem box26365_15_gram198_run : box26365_15_gram190_right.bind (run row26365Orientation.signs 14 0x74207064604260818143804284308042843076428042804374928462) = box26365_15_gram198_run0 :=
  box26365_15_gram198_run0_eq

def box26365_15_gram198 : Tree 12 := .close 14 0x74207064604260818143804284308042843076428042804374928462
private theorem box26365_15_gram198_checked : box26365_15_gram198.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram190_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram198_run (by decide +kernel)

def box26365_15_gram190 : Tree 12 := .split 0 0x0 2 4 (-88118139216101) box26365_15_gram191 box26365_15_gram198
private theorem box26365_15_gram190_checked : box26365_15_gram190.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram178_right = true :=
  Tree.checkToFrom_split_eq box26365_15_gram190_run box26365_15_gram190_left_eq box26365_15_gram190_right_eq box26365_15_gram191_checked box26365_15_gram198_checked

def box26365_15_gram178 : Tree 12 := .split 0 0x0 2 9 (-142265425513501) box26365_15_gram179 box26365_15_gram190
private theorem box26365_15_gram178_checked : box26365_15_gram178.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram177_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram178_run box26365_15_gram178_left_eq box26365_15_gram178_right_eq box26365_15_gram179_checked box26365_15_gram190_checked

private def box26365_15_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram177_right.bind (run row26365Orientation.signs 7 0x4082804282408420804384628042))).map Grid.toRows)
private def box26365_15_gram199_run0 : Option (Grid 12) := box26365_15_gram199_run0Rows.map Grid.ofRows
private theorem box26365_15_gram199_run0_eq : (box26365_15_gram177_right.bind (run row26365Orientation.signs 7 0x4082804282408420804384628042)) = box26365_15_gram199_run0 := by decide +kernel

private theorem box26365_15_gram199_run : box26365_15_gram177_right.bind (run row26365Orientation.signs 7 0x4082804282408420804384628042) = box26365_15_gram199_run0 :=
  box26365_15_gram199_run0_eq

def box26365_15_gram199 : Tree 12 := .close 7 0x4082804282408420804384628042
private theorem box26365_15_gram199_checked : box26365_15_gram199.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram177_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram199_run (by decide +kernel)

def box26365_15_gram177 : Tree 12 := .split 0 0x0 2 4 (-69996720669698) box26365_15_gram178 box26365_15_gram199
private theorem box26365_15_gram177_checked : box26365_15_gram177.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram157_right = true :=
  Tree.checkToFrom_split_eq box26365_15_gram177_run box26365_15_gram177_left_eq box26365_15_gram177_right_eq box26365_15_gram178_checked box26365_15_gram199_checked

def box26365_15_gram157 : Tree 12 := .split 0 0x0 2 9 (-164743236225480) box26365_15_gram158 box26365_15_gram177
theorem box26365_15_gram157_checked : box26365_15_gram157.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box26365_15_gram157_run box26365_15_gram157_left_eq box26365_15_gram157_right_eq box26365_15_gram158_checked box26365_15_gram177_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
