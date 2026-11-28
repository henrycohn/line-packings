module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_24_gram2159_run : box27686_24_gram2158_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram2158_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram2158_left

private def box27686_24_gram2159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2158_left 0 0 1 7 (-53676137353483) false).map Grid.toRows)
private def box27686_24_gram2159_left : Option (Grid 12) := box27686_24_gram2159_leftRows.map Grid.ofRows
private theorem box27686_24_gram2159_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2158_left 0 0 1 7 (-53676137353483) false = box27686_24_gram2159_left := by decide +kernel

private def box27686_24_gram2159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2158_left 0 0 1 7 (-53676137353483) true).map Grid.toRows)
private def box27686_24_gram2159_right : Option (Grid 12) := box27686_24_gram2159_rightRows.map Grid.ofRows
private theorem box27686_24_gram2159_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2158_left 0 0 1 7 (-53676137353483) true = box27686_24_gram2159_right := by decide +kernel

private def box27686_24_gram2160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2159_left.bind (run row27686Orientation.signs 3 0x71a881a78731))).map Grid.toRows)
private def box27686_24_gram2160_run0 : Option (Grid 12) := box27686_24_gram2160_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2160_run0_eq : (box27686_24_gram2159_left.bind (run row27686Orientation.signs 3 0x71a881a78731)) = box27686_24_gram2160_run0 := by decide +kernel

private theorem box27686_24_gram2160_run : box27686_24_gram2159_left.bind (run row27686Orientation.signs 3 0x71a881a78731) = box27686_24_gram2160_run0 :=
  box27686_24_gram2160_run0_eq

def box27686_24_gram2160 : Tree 12 := .close 3 0x71a881a78731
private theorem box27686_24_gram2160_checked : box27686_24_gram2160.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2159_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2160_run (by decide +kernel)

private def box27686_24_gram2161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2159_right.bind (run row27686Orientation.signs 6 0xa28771838273914387a14371))).map Grid.toRows)
private def box27686_24_gram2161_run0 : Option (Grid 12) := box27686_24_gram2161_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2161_run0_eq : (box27686_24_gram2159_right.bind (run row27686Orientation.signs 6 0xa28771838273914387a14371)) = box27686_24_gram2161_run0 := by decide +kernel

private theorem box27686_24_gram2161_run : box27686_24_gram2159_right.bind (run row27686Orientation.signs 6 0xa28771838273914387a14371) = box27686_24_gram2161_run0 :=
  box27686_24_gram2161_run0_eq

private def box27686_24_gram2161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2161_run0 0 0 3 7 (137477200015664) false).map Grid.toRows)
private def box27686_24_gram2161_left : Option (Grid 12) := box27686_24_gram2161_leftRows.map Grid.ofRows
private theorem box27686_24_gram2161_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2161_run0 0 0 3 7 (137477200015664) false = box27686_24_gram2161_left := by decide +kernel

private def box27686_24_gram2161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2161_run0 0 0 3 7 (137477200015664) true).map Grid.toRows)
private def box27686_24_gram2161_right : Option (Grid 12) := box27686_24_gram2161_rightRows.map Grid.ofRows
private theorem box27686_24_gram2161_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2161_run0 0 0 3 7 (137477200015664) true = box27686_24_gram2161_right := by decide +kernel

private def box27686_24_gram2162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2161_left.bind (run row27686Orientation.signs 12 0xb183b398b78398319183817387a19830b083817380737031))).map Grid.toRows)
private def box27686_24_gram2162_run0 : Option (Grid 12) := box27686_24_gram2162_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2162_run0_eq : (box27686_24_gram2161_left.bind (run row27686Orientation.signs 12 0xb183b398b78398319183817387a19830b083817380737031)) = box27686_24_gram2162_run0 := by decide +kernel

private theorem box27686_24_gram2162_run : box27686_24_gram2161_left.bind (run row27686Orientation.signs 12 0xb183b398b78398319183817387a19830b083817380737031) = box27686_24_gram2162_run0 :=
  box27686_24_gram2162_run0_eq

private def box27686_24_gram2162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2162_run0 0 0 1 10 (49315370295797) false).map Grid.toRows)
private def box27686_24_gram2162_left : Option (Grid 12) := box27686_24_gram2162_leftRows.map Grid.ofRows
private theorem box27686_24_gram2162_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2162_run0 0 0 1 10 (49315370295797) false = box27686_24_gram2162_left := by decide +kernel

private def box27686_24_gram2162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2162_run0 0 0 1 10 (49315370295797) true).map Grid.toRows)
private def box27686_24_gram2162_right : Option (Grid 12) := box27686_24_gram2162_rightRows.map Grid.ofRows
private theorem box27686_24_gram2162_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2162_run0 0 0 1 10 (49315370295797) true = box27686_24_gram2162_right := by decide +kernel

private def box27686_24_gram2163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2162_left.bind (run row27686Orientation.signs 28 0xb072b2a1ba81b781b081a271803170312130b198b098b19797839183817387a1b781738170819831973187319031b19391837183817387a1))).map Grid.toRows)
private def box27686_24_gram2163_run0 : Option (Grid 12) := box27686_24_gram2163_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2163_run0_eq : (box27686_24_gram2162_left.bind (run row27686Orientation.signs 28 0xb072b2a1ba81b781b081a271803170312130b198b098b19797839183817387a1b781738170819831973187319031b19391837183817387a1)) = box27686_24_gram2163_run0 := by decide +kernel

private theorem box27686_24_gram2163_run : box27686_24_gram2162_left.bind (run row27686Orientation.signs 28 0xb072b2a1ba81b781b081a271803170312130b198b098b19797839183817387a1b781738170819831973187319031b19391837183817387a1) = box27686_24_gram2163_run0 :=
  box27686_24_gram2163_run0_eq

def box27686_24_gram2163 : Tree 12 := .close 28 0xb072b2a1ba81b781b081a271803170312130b198b098b19797839183817387a1b781738170819831973187319031b19391837183817387a1
private theorem box27686_24_gram2163_checked : box27686_24_gram2163.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2162_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2163_run (by decide +kernel)

private def box27686_24_gram2164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2162_right.bind (run row27686Orientation.signs 23 0xb197b183b781b398b1839831b3989783918371837083807387a17083817387a198319731873191837183817387a1))).map Grid.toRows)
private def box27686_24_gram2164_run0 : Option (Grid 12) := box27686_24_gram2164_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2164_run0_eq : (box27686_24_gram2162_right.bind (run row27686Orientation.signs 23 0xb197b183b781b398b1839831b3989783918371837083807387a17083817387a198319731873191837183817387a1)) = box27686_24_gram2164_run0 := by decide +kernel

private theorem box27686_24_gram2164_run : box27686_24_gram2162_right.bind (run row27686Orientation.signs 23 0xb197b183b781b398b1839831b3989783918371837083807387a17083817387a198319731873191837183817387a1) = box27686_24_gram2164_run0 :=
  box27686_24_gram2164_run0_eq

private def box27686_24_gram2164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2164_run0 0 0 3 7 (125655761355746) false).map Grid.toRows)
private def box27686_24_gram2164_left : Option (Grid 12) := box27686_24_gram2164_leftRows.map Grid.ofRows
private theorem box27686_24_gram2164_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2164_run0 0 0 3 7 (125655761355746) false = box27686_24_gram2164_left := by decide +kernel

private def box27686_24_gram2164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2164_run0 0 0 3 7 (125655761355746) true).map Grid.toRows)
private def box27686_24_gram2164_right : Option (Grid 12) := box27686_24_gram2164_rightRows.map Grid.ofRows
private theorem box27686_24_gram2164_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2164_run0 0 0 3 7 (125655761355746) true = box27686_24_gram2164_right := by decide +kernel

private def box27686_24_gram2165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2164_left.bind (run row27686Orientation.signs 30 0x2130b297b183b781703192a0a9803270b398b19797839183718370838173807387a1b781a081a27198312130b197978391838173a073807370313270))).map Grid.toRows)
private def box27686_24_gram2165_run0 : Option (Grid 12) := box27686_24_gram2165_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2165_run0_eq : (box27686_24_gram2164_left.bind (run row27686Orientation.signs 30 0x2130b297b183b781703192a0a9803270b398b19797839183718370838173807387a1b781a081a27198312130b197978391838173a073807370313270)) = box27686_24_gram2165_run0 := by decide +kernel

private theorem box27686_24_gram2165_run : box27686_24_gram2164_left.bind (run row27686Orientation.signs 30 0x2130b297b183b781703192a0a9803270b398b19797839183718370838173807387a1b781a081a27198312130b197978391838173a073807370313270) = box27686_24_gram2165_run0 :=
  box27686_24_gram2165_run0_eq

private def box27686_24_gram2165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2165_run0 0 0 1 10 (60678974701466) false).map Grid.toRows)
private def box27686_24_gram2165_left : Option (Grid 12) := box27686_24_gram2165_leftRows.map Grid.ofRows
private theorem box27686_24_gram2165_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2165_run0 0 0 1 10 (60678974701466) false = box27686_24_gram2165_left := by decide +kernel

private def box27686_24_gram2165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2165_run0 0 0 1 10 (60678974701466) true).map Grid.toRows)
private def box27686_24_gram2165_right : Option (Grid 12) := box27686_24_gram2165_rightRows.map Grid.ofRows
private theorem box27686_24_gram2165_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2165_run0 0 0 1 10 (60678974701466) true = box27686_24_gram2165_right := by decide +kernel

private def box27686_24_gram2166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2165_left.bind (run row27686Orientation.signs 15 0x90b8b072b781b28170818271983187318031b197978391837183817387a1))).map Grid.toRows)
private def box27686_24_gram2166_run0 : Option (Grid 12) := box27686_24_gram2166_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2166_run0_eq : (box27686_24_gram2165_left.bind (run row27686Orientation.signs 15 0x90b8b072b781b28170818271983187318031b197978391837183817387a1)) = box27686_24_gram2166_run0 := by decide +kernel

private theorem box27686_24_gram2166_run : box27686_24_gram2165_left.bind (run row27686Orientation.signs 15 0x90b8b072b781b28170818271983187318031b197978391837183817387a1) = box27686_24_gram2166_run0 :=
  box27686_24_gram2166_run0_eq

def box27686_24_gram2166 : Tree 12 := .close 15 0x90b8b072b781b28170818271983187318031b197978391837183817387a1
private theorem box27686_24_gram2166_checked : box27686_24_gram2166.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2165_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2166_run (by decide +kernel)

private def box27686_24_gram2167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2165_right.bind (run row27686Orientation.signs 32 0x80b990b88073b072b781b1a0ba80b072b781b281a0819831b197978391837183708381738073b79287a1b781b281ba7198318731703192a021a0a980b098b19797839183718382738173807387a182a1b781a081a971a271983187319031703121a03270b19797839183718370838173807387a1b781a081a271))).map Grid.toRows)
private def box27686_24_gram2167_run0 : Option (Grid 12) := box27686_24_gram2167_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2167_run0_eq : (box27686_24_gram2165_right.bind (run row27686Orientation.signs 32 0x80b990b88073b072b781b1a0ba80b072b781b281a0819831b197978391837183708381738073b79287a1b781b281ba7198318731703192a021a0a980b098b19797839183718382738173807387a182a1b781a081a971a271983187319031703121a03270b19797839183718370838173807387a1b781a081a271)) = box27686_24_gram2167_run0 := by decide +kernel

private def box27686_24_gram2167_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2167_run0.bind (run row27686Orientation.signs 29 0x80b990b88073b072b781b1a0ba80b072b781b281a0819831b197978391837183708381738073b79287a1b781b281ba7198318731703192a021a0))).map Grid.toRows)
private def box27686_24_gram2167_run32 : Option (Grid 12) := box27686_24_gram2167_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2167_run32_eq : (box27686_24_gram2167_run0.bind (run row27686Orientation.signs 29 0x80b990b88073b072b781b1a0ba80b072b781b281a0819831b197978391837183708381738073b79287a1b781b281ba7198318731703192a021a0)) = box27686_24_gram2167_run32 := by decide +kernel

private theorem box27686_24_gram2167_run : box27686_24_gram2165_right.bind (run row27686Orientation.signs 61 0x80b990b88073b072b781b1a0ba80b072b781b281a0819831b197978391837183708381738073b79287a1b781b281ba7198318731703192a021a0a980b098b19797839183718382738173807387a182a1b781a081a971a271983187319031703121a03270b19797839183718370838173807387a1b781a081a271) = box27686_24_gram2167_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x80b990b88073b072b781b1a0ba80b072b781b281a0819831b197978391837183708381738073b79287a1b781b281ba7198318731703192a021a0a980b098b19797839183718382738173807387a182a1b781a081a971a271983187319031703121a03270b19797839183718370838173807387a1b781a081a271 box27686_24_gram2167_run0_eq (box27686_24_gram2167_run32_eq)

def box27686_24_gram2167 : Tree 12 := .close 61 0x80b990b88073b072b781b1a0ba80b072b781b281a0819831b197978391837183708381738073b79287a1b781b281ba7198318731703192a021a0a980b098b19797839183718382738173807387a182a1b781a081a971a271983187319031703121a03270b19797839183718370838173807387a1b781a081a271
private theorem box27686_24_gram2167_checked : box27686_24_gram2167.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2165_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2167_run (by decide +kernel)

def box27686_24_gram2165 : Tree 12 := .split 30 0x2130b297b183b781703192a0a9803270b398b19797839183718370838173807387a1b781a081a27198312130b197978391838173a073807370313270 1 10 (60678974701466) box27686_24_gram2166 box27686_24_gram2167
private theorem box27686_24_gram2165_checked : box27686_24_gram2165.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2164_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2165_run box27686_24_gram2165_left_eq box27686_24_gram2165_right_eq box27686_24_gram2166_checked box27686_24_gram2167_checked

private def box27686_24_gram2168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2164_right.bind (run row27686Orientation.signs 23 0x97b2b781b28192718271974197318731923121808270327082a7b197978391837183708381738073b78187317031))).map Grid.toRows)
private def box27686_24_gram2168_run0 : Option (Grid 12) := box27686_24_gram2168_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2168_run0_eq : (box27686_24_gram2164_right.bind (run row27686Orientation.signs 23 0x97b2b781b28192718271974197318731923121808270327082a7b197978391837183708381738073b78187317031)) = box27686_24_gram2168_run0 := by decide +kernel

private theorem box27686_24_gram2168_run : box27686_24_gram2164_right.bind (run row27686Orientation.signs 23 0x97b2b781b28192718271974197318731923121808270327082a7b197978391837183708381738073b78187317031) = box27686_24_gram2168_run0 :=
  box27686_24_gram2168_run0_eq

def box27686_24_gram2168 : Tree 12 := .close 23 0x97b2b781b28192718271974197318731923121808270327082a7b197978391837183708381738073b78187317031
private theorem box27686_24_gram2168_checked : box27686_24_gram2168.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2164_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2168_run (by decide +kernel)

def box27686_24_gram2164 : Tree 12 := .split 23 0xb197b183b781b398b1839831b3989783918371837083807387a17083817387a198319731873191837183817387a1 3 7 (125655761355746) box27686_24_gram2165 box27686_24_gram2168
private theorem box27686_24_gram2164_checked : box27686_24_gram2164.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2162_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2164_run box27686_24_gram2164_left_eq box27686_24_gram2164_right_eq box27686_24_gram2165_checked box27686_24_gram2168_checked

def box27686_24_gram2162 : Tree 12 := .split 12 0xb183b398b78398319183817387a19830b083817380737031 1 10 (49315370295797) box27686_24_gram2163 box27686_24_gram2164
private theorem box27686_24_gram2162_checked : box27686_24_gram2162.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2161_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2162_run box27686_24_gram2162_left_eq box27686_24_gram2162_right_eq box27686_24_gram2163_checked box27686_24_gram2164_checked

private def box27686_24_gram2169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2161_right.bind (run row27686Orientation.signs 1 0x8731))).map Grid.toRows)
private def box27686_24_gram2169_run0 : Option (Grid 12) := box27686_24_gram2169_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2169_run0_eq : (box27686_24_gram2161_right.bind (run row27686Orientation.signs 1 0x8731)) = box27686_24_gram2169_run0 := by decide +kernel

private theorem box27686_24_gram2169_run : box27686_24_gram2161_right.bind (run row27686Orientation.signs 1 0x8731) = box27686_24_gram2169_run0 :=
  box27686_24_gram2169_run0_eq

def box27686_24_gram2169 : Tree 12 := .close 1 0x8731
private theorem box27686_24_gram2169_checked : box27686_24_gram2169.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2161_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2169_run (by decide +kernel)

def box27686_24_gram2161 : Tree 12 := .split 6 0xa28771838273914387a14371 3 7 (137477200015664) box27686_24_gram2162 box27686_24_gram2169
private theorem box27686_24_gram2161_checked : box27686_24_gram2161.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2159_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2161_run box27686_24_gram2161_left_eq box27686_24_gram2161_right_eq box27686_24_gram2162_checked box27686_24_gram2169_checked

def box27686_24_gram2159 : Tree 12 := .split 0 0x0 1 7 (-53676137353483) box27686_24_gram2160 box27686_24_gram2161
theorem box27686_24_gram2159_checked : box27686_24_gram2159.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2158_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2159_run box27686_24_gram2159_left_eq box27686_24_gram2159_right_eq box27686_24_gram2160_checked box27686_24_gram2161_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
