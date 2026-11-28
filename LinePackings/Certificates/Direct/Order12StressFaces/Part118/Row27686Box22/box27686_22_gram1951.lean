module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_22_gram1951_run : box27686_22_gram1950_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1950_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1950_left

private def box27686_22_gram1951_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1950_left 0 0 1 7 (-53969800961502) false).map Grid.toRows)
private def box27686_22_gram1951_left : Option (Grid 12) := box27686_22_gram1951_leftRows.map Grid.ofRows
private theorem box27686_22_gram1951_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1950_left 0 0 1 7 (-53969800961502) false = box27686_22_gram1951_left := by decide +kernel

private def box27686_22_gram1951_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1950_left 0 0 1 7 (-53969800961502) true).map Grid.toRows)
private def box27686_22_gram1951_right : Option (Grid 12) := box27686_22_gram1951_rightRows.map Grid.ofRows
private theorem box27686_22_gram1951_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1950_left 0 0 1 7 (-53969800961502) true = box27686_22_gram1951_right := by decide +kernel

private def box27686_22_gram1952_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1951_left.bind (run row27686Orientation.signs 3 0x71a881a78731))).map Grid.toRows)
private def box27686_22_gram1952_run0 : Option (Grid 12) := box27686_22_gram1952_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1952_run0_eq : (box27686_22_gram1951_left.bind (run row27686Orientation.signs 3 0x71a881a78731)) = box27686_22_gram1952_run0 := by decide +kernel

private theorem box27686_22_gram1952_run : box27686_22_gram1951_left.bind (run row27686Orientation.signs 3 0x71a881a78731) = box27686_22_gram1952_run0 :=
  box27686_22_gram1952_run0_eq

def box27686_22_gram1952 : Tree 12 := .close 3 0x71a881a78731
private theorem box27686_22_gram1952_checked : box27686_22_gram1952.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1951_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1952_run (by decide +kernel)

private def box27686_22_gram1953_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1951_right.bind (run row27686Orientation.signs 8 0xa387a287708382738073914387a14371))).map Grid.toRows)
private def box27686_22_gram1953_run0 : Option (Grid 12) := box27686_22_gram1953_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1953_run0_eq : (box27686_22_gram1951_right.bind (run row27686Orientation.signs 8 0xa387a287708382738073914387a14371)) = box27686_22_gram1953_run0 := by decide +kernel

private theorem box27686_22_gram1953_run : box27686_22_gram1951_right.bind (run row27686Orientation.signs 8 0xa387a287708382738073914387a14371) = box27686_22_gram1953_run0 :=
  box27686_22_gram1953_run0_eq

private def box27686_22_gram1953_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1953_run0 0 0 3 7 (136931314847400) false).map Grid.toRows)
private def box27686_22_gram1953_left : Option (Grid 12) := box27686_22_gram1953_leftRows.map Grid.ofRows
private theorem box27686_22_gram1953_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1953_run0 0 0 3 7 (136931314847400) false = box27686_22_gram1953_left := by decide +kernel

private def box27686_22_gram1953_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1953_run0 0 0 3 7 (136931314847400) true).map Grid.toRows)
private def box27686_22_gram1953_right : Option (Grid 12) := box27686_22_gram1953_rightRows.map Grid.ofRows
private theorem box27686_22_gram1953_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1953_run0 0 0 3 7 (136931314847400) true = box27686_22_gram1953_right := by decide +kernel

private def box27686_22_gram1954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1953_left.bind (run row27686Orientation.signs 18 0xb193b1837183817387a1b3987183b08387a19831b7839183718398308173a07380737031))).map Grid.toRows)
private def box27686_22_gram1954_run0 : Option (Grid 12) := box27686_22_gram1954_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1954_run0_eq : (box27686_22_gram1953_left.bind (run row27686Orientation.signs 18 0xb193b1837183817387a1b3987183b08387a19831b7839183718398308173a07380737031)) = box27686_22_gram1954_run0 := by decide +kernel

private theorem box27686_22_gram1954_run : box27686_22_gram1953_left.bind (run row27686Orientation.signs 18 0xb193b1837183817387a1b3987183b08387a19831b7839183718398308173a07380737031) = box27686_22_gram1954_run0 :=
  box27686_22_gram1954_run0_eq

private def box27686_22_gram1954_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1954_run0 0 0 1 10 (48313523612990) false).map Grid.toRows)
private def box27686_22_gram1954_left : Option (Grid 12) := box27686_22_gram1954_leftRows.map Grid.ofRows
private theorem box27686_22_gram1954_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1954_run0 0 0 1 10 (48313523612990) false = box27686_22_gram1954_left := by decide +kernel

private def box27686_22_gram1954_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1954_run0 0 0 1 10 (48313523612990) true).map Grid.toRows)
private def box27686_22_gram1954_right : Option (Grid 12) := box27686_22_gram1954_rightRows.map Grid.ofRows
private theorem box27686_22_gram1954_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1954_run0 0 0 1 10 (48313523612990) true = box27686_22_gram1954_right := by decide +kernel

private def box27686_22_gram1955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1954_left.bind (run row27686Orientation.signs 30 0xb072b2a1ba81b781a27121a0b198b098b197a187a087978391837183817387a1b7817381a081708198319731873190318031b19391837183817387a1))).map Grid.toRows)
private def box27686_22_gram1955_run0 : Option (Grid 12) := box27686_22_gram1955_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1955_run0_eq : (box27686_22_gram1954_left.bind (run row27686Orientation.signs 30 0xb072b2a1ba81b781a27121a0b198b098b197a187a087978391837183817387a1b7817381a081708198319731873190318031b19391837183817387a1)) = box27686_22_gram1955_run0 := by decide +kernel

private theorem box27686_22_gram1955_run : box27686_22_gram1954_left.bind (run row27686Orientation.signs 30 0xb072b2a1ba81b781a27121a0b198b098b197a187a087978391837183817387a1b7817381a081708198319731873190318031b19391837183817387a1) = box27686_22_gram1955_run0 :=
  box27686_22_gram1955_run0_eq

def box27686_22_gram1955 : Tree 12 := .close 30 0xb072b2a1ba81b781a27121a0b198b098b197a187a087978391837183817387a1b7817381a081708198319731873190318031b19391837183817387a1
private theorem box27686_22_gram1955_checked : box27686_22_gram1955.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1954_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1955_run (by decide +kernel)

private def box27686_22_gram1956_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1954_right.bind (run row27686Orientation.signs 18 0xb18387a1a0817081b39880739831873190317031a98091837183817387a17083817387a1))).map Grid.toRows)
private def box27686_22_gram1956_run0 : Option (Grid 12) := box27686_22_gram1956_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1956_run0_eq : (box27686_22_gram1954_right.bind (run row27686Orientation.signs 18 0xb18387a1a0817081b39880739831873190317031a98091837183817387a17083817387a1)) = box27686_22_gram1956_run0 := by decide +kernel

private theorem box27686_22_gram1956_run : box27686_22_gram1954_right.bind (run row27686Orientation.signs 18 0xb18387a1a0817081b39880739831873190317031a98091837183817387a17083817387a1) = box27686_22_gram1956_run0 :=
  box27686_22_gram1956_run0_eq

private def box27686_22_gram1956_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1956_run0 0 0 3 7 (125080467977260) false).map Grid.toRows)
private def box27686_22_gram1956_left : Option (Grid 12) := box27686_22_gram1956_leftRows.map Grid.ofRows
private theorem box27686_22_gram1956_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1956_run0 0 0 3 7 (125080467977260) false = box27686_22_gram1956_left := by decide +kernel

private def box27686_22_gram1956_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1956_run0 0 0 3 7 (125080467977260) true).map Grid.toRows)
private def box27686_22_gram1956_right : Option (Grid 12) := box27686_22_gram1956_rightRows.map Grid.ofRows
private theorem box27686_22_gram1956_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1956_run0 0 0 3 7 (125080467977260) true = box27686_22_gram1956_right := by decide +kernel

private def box27686_22_gram1957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1956_left.bind (run row27686Orientation.signs 24 0x92a0a980b180b098b197b0849783b781a081a971a27198319031b1939783918370838473817321738073703184903270))).map Grid.toRows)
private def box27686_22_gram1957_run0 : Option (Grid 12) := box27686_22_gram1957_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1957_run0_eq : (box27686_22_gram1956_left.bind (run row27686Orientation.signs 24 0x92a0a980b180b098b197b0849783b781a081a971a27198319031b1939783918370838473817321738073703184903270)) = box27686_22_gram1957_run0 := by decide +kernel

private theorem box27686_22_gram1957_run : box27686_22_gram1956_left.bind (run row27686Orientation.signs 24 0x92a0a980b180b098b197b0849783b781a081a971a27198319031b1939783918370838473817321738073703184903270) = box27686_22_gram1957_run0 :=
  box27686_22_gram1957_run0_eq

private def box27686_22_gram1957_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1957_run0 0 0 1 10 (59722300216936) false).map Grid.toRows)
private def box27686_22_gram1957_left : Option (Grid 12) := box27686_22_gram1957_leftRows.map Grid.ofRows
private theorem box27686_22_gram1957_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1957_run0 0 0 1 10 (59722300216936) false = box27686_22_gram1957_left := by decide +kernel

private def box27686_22_gram1957_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1957_run0 0 0 1 10 (59722300216936) true).map Grid.toRows)
private def box27686_22_gram1957_right : Option (Grid 12) := box27686_22_gram1957_rightRows.map Grid.ofRows
private theorem box27686_22_gram1957_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1957_run0 0 0 1 10 (59722300216936) true = box27686_22_gram1957_right := by decide +kernel

private def box27686_22_gram1958_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1957_left.bind (run row27686Orientation.signs 20 0x90b8b072b2a1ba81b7817081ba71a271703121a0b198b1979783918371838173807387a1b781a081))).map Grid.toRows)
private def box27686_22_gram1958_run0 : Option (Grid 12) := box27686_22_gram1958_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1958_run0_eq : (box27686_22_gram1957_left.bind (run row27686Orientation.signs 20 0x90b8b072b2a1ba81b7817081ba71a271703121a0b198b1979783918371838173807387a1b781a081)) = box27686_22_gram1958_run0 := by decide +kernel

private theorem box27686_22_gram1958_run : box27686_22_gram1957_left.bind (run row27686Orientation.signs 20 0x90b8b072b2a1ba81b7817081ba71a271703121a0b198b1979783918371838173807387a1b781a081) = box27686_22_gram1958_run0 :=
  box27686_22_gram1958_run0_eq

def box27686_22_gram1958 : Tree 12 := .close 20 0x90b8b072b2a1ba81b7817081ba71a271703121a0b198b1979783918371838173807387a1b781a081
private theorem box27686_22_gram1958_checked : box27686_22_gram1958.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1957_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1958_run (by decide +kernel)

private def box27686_22_gram1959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1957_right.bind (run row27686Orientation.signs 32 0x90b8b072b781b2a0b1a0ba80b072b781b281a0817081ba71b1978073b792b781b281703192a021a0a980b098b1979783918371838273817387a182a1b781a081a27198318731903121a03270b297b1979783918371838173807387a1b781a081a971a271))).map Grid.toRows)
private def box27686_22_gram1959_run0 : Option (Grid 12) := box27686_22_gram1959_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1959_run0_eq : (box27686_22_gram1957_right.bind (run row27686Orientation.signs 32 0x90b8b072b781b2a0b1a0ba80b072b781b281a0817081ba71b1978073b792b781b281703192a021a0a980b098b1979783918371838273817387a182a1b781a081a27198318731903121a03270b297b1979783918371838173807387a1b781a081a971a271)) = box27686_22_gram1959_run0 := by decide +kernel

private def box27686_22_gram1959_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1959_run0.bind (run row27686Orientation.signs 18 0x90b8b072b781b2a0b1a0ba80b072b781b281a0817081ba71b1978073b792b781b2817031))).map Grid.toRows)
private def box27686_22_gram1959_run32 : Option (Grid 12) := box27686_22_gram1959_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1959_run32_eq : (box27686_22_gram1959_run0.bind (run row27686Orientation.signs 18 0x90b8b072b781b2a0b1a0ba80b072b781b281a0817081ba71b1978073b792b781b2817031)) = box27686_22_gram1959_run32 := by decide +kernel

private theorem box27686_22_gram1959_run : box27686_22_gram1957_right.bind (run row27686Orientation.signs 50 0x90b8b072b781b2a0b1a0ba80b072b781b281a0817081ba71b1978073b792b781b281703192a021a0a980b098b1979783918371838273817387a182a1b781a081a27198318731903121a03270b297b1979783918371838173807387a1b781a081a971a271) = box27686_22_gram1959_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x90b8b072b781b2a0b1a0ba80b072b781b281a0817081ba71b1978073b792b781b281703192a021a0a980b098b1979783918371838273817387a182a1b781a081a27198318731903121a03270b297b1979783918371838173807387a1b781a081a971a271 box27686_22_gram1959_run0_eq (box27686_22_gram1959_run32_eq)

def box27686_22_gram1959 : Tree 12 := .close 50 0x90b8b072b781b2a0b1a0ba80b072b781b281a0817081ba71b1978073b792b781b281703192a021a0a980b098b1979783918371838273817387a182a1b781a081a27198318731903121a03270b297b1979783918371838173807387a1b781a081a971a271
private theorem box27686_22_gram1959_checked : box27686_22_gram1959.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1957_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1959_run (by decide +kernel)

def box27686_22_gram1957 : Tree 12 := .split 24 0x92a0a980b180b098b197b0849783b781a081a971a27198319031b1939783918370838473817321738073703184903270 1 10 (59722300216936) box27686_22_gram1958 box27686_22_gram1959
private theorem box27686_22_gram1957_checked : box27686_22_gram1957.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1956_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1957_run box27686_22_gram1957_left_eq box27686_22_gram1957_right_eq box27686_22_gram1958_checked box27686_22_gram1959_checked

private def box27686_22_gram1960_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1956_right.bind (run row27686Orientation.signs 26 0x97b2b781b28182719731873192a0a9802180a2708270983082a7b197a087978391837183708381738073b781a971973187317031))).map Grid.toRows)
private def box27686_22_gram1960_run0 : Option (Grid 12) := box27686_22_gram1960_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1960_run0_eq : (box27686_22_gram1956_right.bind (run row27686Orientation.signs 26 0x97b2b781b28182719731873192a0a9802180a2708270983082a7b197a087978391837183708381738073b781a971973187317031)) = box27686_22_gram1960_run0 := by decide +kernel

private theorem box27686_22_gram1960_run : box27686_22_gram1956_right.bind (run row27686Orientation.signs 26 0x97b2b781b28182719731873192a0a9802180a2708270983082a7b197a087978391837183708381738073b781a971973187317031) = box27686_22_gram1960_run0 :=
  box27686_22_gram1960_run0_eq

def box27686_22_gram1960 : Tree 12 := .close 26 0x97b2b781b28182719731873192a0a9802180a2708270983082a7b197a087978391837183708381738073b781a971973187317031
private theorem box27686_22_gram1960_checked : box27686_22_gram1960.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1956_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1960_run (by decide +kernel)

def box27686_22_gram1956 : Tree 12 := .split 18 0xb18387a1a0817081b39880739831873190317031a98091837183817387a17083817387a1 3 7 (125080467977260) box27686_22_gram1957 box27686_22_gram1960
private theorem box27686_22_gram1956_checked : box27686_22_gram1956.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1954_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1956_run box27686_22_gram1956_left_eq box27686_22_gram1956_right_eq box27686_22_gram1957_checked box27686_22_gram1960_checked

def box27686_22_gram1954 : Tree 12 := .split 18 0xb193b1837183817387a1b3987183b08387a19831b7839183718398308173a07380737031 1 10 (48313523612990) box27686_22_gram1955 box27686_22_gram1956
private theorem box27686_22_gram1954_checked : box27686_22_gram1954.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1953_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1954_run box27686_22_gram1954_left_eq box27686_22_gram1954_right_eq box27686_22_gram1955_checked box27686_22_gram1956_checked

private def box27686_22_gram1961_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1953_right.bind (run row27686Orientation.signs 1 0x8731))).map Grid.toRows)
private def box27686_22_gram1961_run0 : Option (Grid 12) := box27686_22_gram1961_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1961_run0_eq : (box27686_22_gram1953_right.bind (run row27686Orientation.signs 1 0x8731)) = box27686_22_gram1961_run0 := by decide +kernel

private theorem box27686_22_gram1961_run : box27686_22_gram1953_right.bind (run row27686Orientation.signs 1 0x8731) = box27686_22_gram1961_run0 :=
  box27686_22_gram1961_run0_eq

def box27686_22_gram1961 : Tree 12 := .close 1 0x8731
private theorem box27686_22_gram1961_checked : box27686_22_gram1961.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1953_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1961_run (by decide +kernel)

def box27686_22_gram1953 : Tree 12 := .split 8 0xa387a287708382738073914387a14371 3 7 (136931314847400) box27686_22_gram1954 box27686_22_gram1961
private theorem box27686_22_gram1953_checked : box27686_22_gram1953.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1951_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1953_run box27686_22_gram1953_left_eq box27686_22_gram1953_right_eq box27686_22_gram1954_checked box27686_22_gram1961_checked

def box27686_22_gram1951 : Tree 12 := .split 0 0x0 1 7 (-53969800961502) box27686_22_gram1952 box27686_22_gram1953
theorem box27686_22_gram1951_checked : box27686_22_gram1951.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1950_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1951_run box27686_22_gram1951_left_eq box27686_22_gram1951_right_eq box27686_22_gram1952_checked box27686_22_gram1953_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
