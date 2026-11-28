module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box09.Bounds

/-! # Gram checks for row 27924 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27924_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram16_right.bind (run row27924Orientation.signs 2 0xb8979783))).map Grid.toRows)
private def box27924_9_gram36_run0 : Option (Grid 12) := box27924_9_gram36_run0Rows.map Grid.ofRows
private theorem box27924_9_gram36_run0_eq : (box27924_9_gram16_right.bind (run row27924Orientation.signs 2 0xb8979783)) = box27924_9_gram36_run0 := by decide +kernel

private theorem box27924_9_gram36_run : box27924_9_gram16_right.bind (run row27924Orientation.signs 2 0xb8979783) = box27924_9_gram36_run0 :=
  box27924_9_gram36_run0_eq

private def box27924_9_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_9_gram36_run0 0 0 1 7 (-90807148285016) false).map Grid.toRows)
private def box27924_9_gram36_left : Option (Grid 12) := box27924_9_gram36_leftRows.map Grid.ofRows
private theorem box27924_9_gram36_left_eq : splitChild? row27924Orientation.signs box27924_9_gram36_run0 0 0 1 7 (-90807148285016) false = box27924_9_gram36_left := by decide +kernel

private def box27924_9_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_9_gram36_run0 0 0 1 7 (-90807148285016) true).map Grid.toRows)
private def box27924_9_gram36_right : Option (Grid 12) := box27924_9_gram36_rightRows.map Grid.ofRows
private theorem box27924_9_gram36_right_eq : splitChild? row27924Orientation.signs box27924_9_gram36_run0 0 0 1 7 (-90807148285016) true = box27924_9_gram36_right := by decide +kernel

private def box27924_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram36_left.bind (run row27924Orientation.signs 13 0x9152502121303210927321303210928382732130547182713271))).map Grid.toRows)
private def box27924_9_gram37_run0 : Option (Grid 12) := box27924_9_gram37_run0Rows.map Grid.ofRows
private theorem box27924_9_gram37_run0_eq : (box27924_9_gram36_left.bind (run row27924Orientation.signs 13 0x9152502121303210927321303210928382732130547182713271)) = box27924_9_gram37_run0 := by decide +kernel

private theorem box27924_9_gram37_run : box27924_9_gram36_left.bind (run row27924Orientation.signs 13 0x9152502121303210927321303210928382732130547182713271) = box27924_9_gram37_run0 :=
  box27924_9_gram37_run0_eq

private def box27924_9_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_9_gram37_run0 0 0 3 7 (80609547397966) false).map Grid.toRows)
private def box27924_9_gram37_left : Option (Grid 12) := box27924_9_gram37_leftRows.map Grid.ofRows
private theorem box27924_9_gram37_left_eq : splitChild? row27924Orientation.signs box27924_9_gram37_run0 0 0 3 7 (80609547397966) false = box27924_9_gram37_left := by decide +kernel

private def box27924_9_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_9_gram37_run0 0 0 3 7 (80609547397966) true).map Grid.toRows)
private def box27924_9_gram37_right : Option (Grid 12) := box27924_9_gram37_rightRows.map Grid.ofRows
private theorem box27924_9_gram37_right_eq : splitChild? row27924Orientation.signs box27924_9_gram37_run0 0 0 3 7 (80609547397966) true = box27924_9_gram37_right := by decide +kernel

private def box27924_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram37_left.bind (run row27924Orientation.signs 5 0x92734350859797838273))).map Grid.toRows)
private def box27924_9_gram38_run0 : Option (Grid 12) := box27924_9_gram38_run0Rows.map Grid.ofRows
private theorem box27924_9_gram38_run0_eq : (box27924_9_gram37_left.bind (run row27924Orientation.signs 5 0x92734350859797838273)) = box27924_9_gram38_run0 := by decide +kernel

private theorem box27924_9_gram38_run : box27924_9_gram37_left.bind (run row27924Orientation.signs 5 0x92734350859797838273) = box27924_9_gram38_run0 :=
  box27924_9_gram38_run0_eq

private def box27924_9_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_9_gram38_run0 0 0 1 7 (-102055438522200) false).map Grid.toRows)
private def box27924_9_gram38_left : Option (Grid 12) := box27924_9_gram38_leftRows.map Grid.ofRows
private theorem box27924_9_gram38_left_eq : splitChild? row27924Orientation.signs box27924_9_gram38_run0 0 0 1 7 (-102055438522200) false = box27924_9_gram38_left := by decide +kernel

private def box27924_9_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_9_gram38_run0 0 0 1 7 (-102055438522200) true).map Grid.toRows)
private def box27924_9_gram38_right : Option (Grid 12) := box27924_9_gram38_rightRows.map Grid.ofRows
private theorem box27924_9_gram38_right_eq : splitChild? row27924Orientation.signs box27924_9_gram38_run0 0 0 1 7 (-102055438522200) true = box27924_9_gram38_right := by decide +kernel

private def box27924_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram38_left.bind (run row27924Orientation.signs 32 0x973292a1a2812130321021a8a2b6a1848273b2538471ba90213032105287a08485738173b0738073b753847185415341a0414031213032108193917354714371827132717031))).map Grid.toRows)
private def box27924_9_gram39_run0 : Option (Grid 12) := box27924_9_gram39_run0Rows.map Grid.ofRows
private theorem box27924_9_gram39_run0_eq : (box27924_9_gram38_left.bind (run row27924Orientation.signs 32 0x973292a1a2812130321021a8a2b6a1848273b2538471ba90213032105287a08485738173b0738073b753847185415341a0414031213032108193917354714371827132717031)) = box27924_9_gram39_run0 := by decide +kernel

private def box27924_9_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram39_run0.bind (run row27924Orientation.signs 3 0x973292a1a281))).map Grid.toRows)
private def box27924_9_gram39_run32 : Option (Grid 12) := box27924_9_gram39_run32Rows.map Grid.ofRows
private theorem box27924_9_gram39_run32_eq : (box27924_9_gram39_run0.bind (run row27924Orientation.signs 3 0x973292a1a281)) = box27924_9_gram39_run32 := by decide +kernel

private theorem box27924_9_gram39_run : box27924_9_gram38_left.bind (run row27924Orientation.signs 35 0x973292a1a2812130321021a8a2b6a1848273b2538471ba90213032105287a08485738173b0738073b753847185415341a0414031213032108193917354714371827132717031) = box27924_9_gram39_run32 :=
  run_from_eq row27924Orientation.signs 32 3 0x973292a1a2812130321021a8a2b6a1848273b2538471ba90213032105287a08485738173b0738073b753847185415341a0414031213032108193917354714371827132717031 box27924_9_gram39_run0_eq (box27924_9_gram39_run32_eq)

def box27924_9_gram39 : Tree 12 := .close 35 0x973292a1a2812130321021a8a2b6a1848273b2538471ba90213032105287a08485738173b0738073b753847185415341a0414031213032108193917354714371827132717031
private theorem box27924_9_gram39_checked : box27924_9_gram39.checkToFrom row27924Orientation.signs (fun _ => false) box27924_9_gram38_left = true :=
  Tree.checkToFrom_close_eq box27924_9_gram39_run (by decide +kernel)

private def box27924_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram38_right.bind (run row27924Orientation.signs 32 0x21a992b7a2b6b2a692a1a281ba21a2b6b2a6a174ba53b253ba62a791a391a2815287b175a584a184a5748573b273b753b253a791857184715341a1849173817354714371))).map Grid.toRows)
private def box27924_9_gram40_run0 : Option (Grid 12) := box27924_9_gram40_run0Rows.map Grid.ofRows
private theorem box27924_9_gram40_run0_eq : (box27924_9_gram38_right.bind (run row27924Orientation.signs 32 0x21a992b7a2b6b2a692a1a281ba21a2b6b2a6a174ba53b253ba62a791a391a2815287b175a584a184a5748573b273b753b253a791857184715341a1849173817354714371)) = box27924_9_gram40_run0 := by decide +kernel

private def box27924_9_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram40_run0.bind (run row27924Orientation.signs 2 0x21a992b7))).map Grid.toRows)
private def box27924_9_gram40_run32 : Option (Grid 12) := box27924_9_gram40_run32Rows.map Grid.ofRows
private theorem box27924_9_gram40_run32_eq : (box27924_9_gram40_run0.bind (run row27924Orientation.signs 2 0x21a992b7)) = box27924_9_gram40_run32 := by decide +kernel

private theorem box27924_9_gram40_run : box27924_9_gram38_right.bind (run row27924Orientation.signs 34 0x21a992b7a2b6b2a692a1a281ba21a2b6b2a6a174ba53b253ba62a791a391a2815287b175a584a184a5748573b273b753b253a791857184715341a1849173817354714371) = box27924_9_gram40_run32 :=
  run_from_eq row27924Orientation.signs 32 2 0x21a992b7a2b6b2a692a1a281ba21a2b6b2a6a174ba53b253ba62a791a391a2815287b175a584a184a5748573b273b753b253a791857184715341a1849173817354714371 box27924_9_gram40_run0_eq (box27924_9_gram40_run32_eq)

def box27924_9_gram40 : Tree 12 := .close 34 0x21a992b7a2b6b2a692a1a281ba21a2b6b2a6a174ba53b253ba62a791a391a2815287b175a584a184a5748573b273b753b253a791857184715341a1849173817354714371
private theorem box27924_9_gram40_checked : box27924_9_gram40.checkToFrom row27924Orientation.signs (fun _ => false) box27924_9_gram38_right = true :=
  Tree.checkToFrom_close_eq box27924_9_gram40_run (by decide +kernel)

def box27924_9_gram38 : Tree 12 := .split 5 0x92734350859797838273 1 7 (-102055438522200) box27924_9_gram39 box27924_9_gram40
private theorem box27924_9_gram38_checked : box27924_9_gram38.checkToFrom row27924Orientation.signs (fun _ => false) box27924_9_gram37_left = true :=
  Tree.checkToFrom_split_eq box27924_9_gram38_run box27924_9_gram38_left_eq box27924_9_gram38_right_eq box27924_9_gram39_checked box27924_9_gram40_checked

private def box27924_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram37_right.bind (run row27924Orientation.signs 32 0xa193a3b291a2a182ba62a281ba21a821b321a2b6b2a6a174928392738273b253a182ba628132a28152715321ba90a79021303210b2a6a0848273b0739073b753b253a062605281327032a281527140315321ba904350213032105097a184a0848193957382739173b0739073a062915260527032a281527140315021435021303210b175b79397839283827321738073b753437132717031))).map Grid.toRows)
private def box27924_9_gram41_run0 : Option (Grid 12) := box27924_9_gram41_run0Rows.map Grid.ofRows
private theorem box27924_9_gram41_run0_eq : (box27924_9_gram37_right.bind (run row27924Orientation.signs 32 0xa193a3b291a2a182ba62a281ba21a821b321a2b6b2a6a174928392738273b253a182ba628132a28152715321ba90a79021303210b2a6a0848273b0739073b753b253a062605281327032a281527140315321ba904350213032105097a184a0848193957382739173b0739073a062915260527032a281527140315021435021303210b175b79397839283827321738073b753437132717031)) = box27924_9_gram41_run0 := by decide +kernel

private def box27924_9_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram41_run0.bind (run row27924Orientation.signs 32 0xa193a3b291a2a182ba62a281ba21a821b321a2b6b2a6a174928392738273b253a182ba628132a28152715321ba90a79021303210b2a6a0848273b0739073b753b253a062605281327032a281527140315321ba9043502130))).map Grid.toRows)
private def box27924_9_gram41_run32 : Option (Grid 12) := box27924_9_gram41_run32Rows.map Grid.ofRows
private theorem box27924_9_gram41_run32_eq : (box27924_9_gram41_run0.bind (run row27924Orientation.signs 32 0xa193a3b291a2a182ba62a281ba21a821b321a2b6b2a6a174928392738273b253a182ba628132a28152715321ba90a79021303210b2a6a0848273b0739073b753b253a062605281327032a281527140315321ba9043502130)) = box27924_9_gram41_run32 := by decide +kernel

private def box27924_9_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram41_run32.bind (run row27924Orientation.signs 12 0xa193a3b291a2a182ba62a281ba21a821b321a2b6b2a6a174))).map Grid.toRows)
private def box27924_9_gram41_run64 : Option (Grid 12) := box27924_9_gram41_run64Rows.map Grid.ofRows
private theorem box27924_9_gram41_run64_eq : (box27924_9_gram41_run32.bind (run row27924Orientation.signs 12 0xa193a3b291a2a182ba62a281ba21a821b321a2b6b2a6a174)) = box27924_9_gram41_run64 := by decide +kernel

private theorem box27924_9_gram41_run : box27924_9_gram37_right.bind (run row27924Orientation.signs 76 0xa193a3b291a2a182ba62a281ba21a821b321a2b6b2a6a174928392738273b253a182ba628132a28152715321ba90a79021303210b2a6a0848273b0739073b753b253a062605281327032a281527140315321ba904350213032105097a184a0848193957382739173b0739073a062915260527032a281527140315021435021303210b175b79397839283827321738073b753437132717031) = box27924_9_gram41_run64 :=
  run_from_eq row27924Orientation.signs 32 44 0xa193a3b291a2a182ba62a281ba21a821b321a2b6b2a6a174928392738273b253a182ba628132a28152715321ba90a79021303210b2a6a0848273b0739073b753b253a062605281327032a281527140315321ba904350213032105097a184a0848193957382739173b0739073a062915260527032a281527140315021435021303210b175b79397839283827321738073b753437132717031 box27924_9_gram41_run0_eq (run_from_eq row27924Orientation.signs 32 12 0xa193a3b291a2a182ba62a281ba21a821b321a2b6b2a6a174928392738273b253a182ba628132a28152715321ba90a79021303210b2a6a0848273b0739073b753b253a062605281327032a281527140315321ba9043502130 box27924_9_gram41_run32_eq (box27924_9_gram41_run64_eq))

def box27924_9_gram41 : Tree 12 := .close 76 0xa193a3b291a2a182ba62a281ba21a821b321a2b6b2a6a174928392738273b253a182ba628132a28152715321ba90a79021303210b2a6a0848273b0739073b753b253a062605281327032a281527140315321ba904350213032105097a184a0848193957382739173b0739073a062915260527032a281527140315021435021303210b175b79397839283827321738073b753437132717031
private theorem box27924_9_gram41_checked : box27924_9_gram41.checkToFrom row27924Orientation.signs (fun _ => false) box27924_9_gram37_right = true :=
  Tree.checkToFrom_close_eq box27924_9_gram41_run (by decide +kernel)

def box27924_9_gram37 : Tree 12 := .split 13 0x9152502121303210927321303210928382732130547182713271 3 7 (80609547397966) box27924_9_gram38 box27924_9_gram41
private theorem box27924_9_gram37_checked : box27924_9_gram37.checkToFrom row27924Orientation.signs (fun _ => false) box27924_9_gram36_left = true :=
  Tree.checkToFrom_split_eq box27924_9_gram37_run box27924_9_gram37_left_eq box27924_9_gram37_right_eq box27924_9_gram38_checked box27924_9_gram41_checked

private def box27924_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram36_right.bind (run row27924Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27924_9_gram42_run0 : Option (Grid 12) := box27924_9_gram42_run0Rows.map Grid.ofRows
private theorem box27924_9_gram42_run0_eq : (box27924_9_gram36_right.bind (run row27924Orientation.signs 1 0x5471)) = box27924_9_gram42_run0 := by decide +kernel

private theorem box27924_9_gram42_run : box27924_9_gram36_right.bind (run row27924Orientation.signs 1 0x5471) = box27924_9_gram42_run0 :=
  box27924_9_gram42_run0_eq

private def box27924_9_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_9_gram42_run0 0 0 3 7 (80609547397966) false).map Grid.toRows)
private def box27924_9_gram42_left : Option (Grid 12) := box27924_9_gram42_leftRows.map Grid.ofRows
private theorem box27924_9_gram42_left_eq : splitChild? row27924Orientation.signs box27924_9_gram42_run0 0 0 3 7 (80609547397966) false = box27924_9_gram42_left := by decide +kernel

private def box27924_9_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_9_gram42_run0 0 0 3 7 (80609547397966) true).map Grid.toRows)
private def box27924_9_gram42_right : Option (Grid 12) := box27924_9_gram42_rightRows.map Grid.ofRows
private theorem box27924_9_gram42_right_eq : splitChild? row27924Orientation.signs box27924_9_gram42_run0 0 0 3 7 (80609547397966) true = box27924_9_gram42_right := by decide +kernel

private def box27924_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram42_left.bind (run row27924Orientation.signs 9 0x9173859792874375a1849783827381735371))).map Grid.toRows)
private def box27924_9_gram43_run0 : Option (Grid 12) := box27924_9_gram43_run0Rows.map Grid.ofRows
private theorem box27924_9_gram43_run0_eq : (box27924_9_gram42_left.bind (run row27924Orientation.signs 9 0x9173859792874375a1849783827381735371)) = box27924_9_gram43_run0 := by decide +kernel

private theorem box27924_9_gram43_run : box27924_9_gram42_left.bind (run row27924Orientation.signs 9 0x9173859792874375a1849783827381735371) = box27924_9_gram43_run0 :=
  box27924_9_gram43_run0_eq

private def box27924_9_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_9_gram43_run0 0 0 1 7 (-79558858047833) false).map Grid.toRows)
private def box27924_9_gram43_left : Option (Grid 12) := box27924_9_gram43_leftRows.map Grid.ofRows
private theorem box27924_9_gram43_left_eq : splitChild? row27924Orientation.signs box27924_9_gram43_run0 0 0 1 7 (-79558858047833) false = box27924_9_gram43_left := by decide +kernel

private def box27924_9_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_9_gram43_run0 0 0 1 7 (-79558858047833) true).map Grid.toRows)
private def box27924_9_gram43_right : Option (Grid 12) := box27924_9_gram43_rightRows.map Grid.ofRows
private theorem box27924_9_gram43_right_eq : splitChild? row27924Orientation.signs box27924_9_gram43_run0 0 0 1 7 (-79558858047833) true = box27924_9_gram43_right := by decide +kernel

private def box27924_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram43_left.bind (run row27924Orientation.signs 32 0x907292a1213032b7a2b6b2a6a174ba53a352a791a391a281a2b6a574a174ba53a791a39121905287a784a184a574a1748573b27392738273b753a79185718471927153413270a784a184a174917381739073a791847154714371827132717031))).map Grid.toRows)
private def box27924_9_gram44_run0 : Option (Grid 12) := box27924_9_gram44_run0Rows.map Grid.ofRows
private theorem box27924_9_gram44_run0_eq : (box27924_9_gram43_left.bind (run row27924Orientation.signs 32 0x907292a1213032b7a2b6b2a6a174ba53a352a791a391a281a2b6a574a174ba53a791a39121905287a784a184a574a1748573b27392738273b753a79185718471927153413270a784a184a174917381739073a791847154714371827132717031)) = box27924_9_gram44_run0 := by decide +kernel

private def box27924_9_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram44_run0.bind (run row27924Orientation.signs 16 0x907292a1213032b7a2b6b2a6a174ba53a352a791a391a281a2b6a574a174ba53))).map Grid.toRows)
private def box27924_9_gram44_run32 : Option (Grid 12) := box27924_9_gram44_run32Rows.map Grid.ofRows
private theorem box27924_9_gram44_run32_eq : (box27924_9_gram44_run0.bind (run row27924Orientation.signs 16 0x907292a1213032b7a2b6b2a6a174ba53a352a791a391a281a2b6a574a174ba53)) = box27924_9_gram44_run32 := by decide +kernel

private theorem box27924_9_gram44_run : box27924_9_gram43_left.bind (run row27924Orientation.signs 48 0x907292a1213032b7a2b6b2a6a174ba53a352a791a391a281a2b6a574a174ba53a791a39121905287a784a184a574a1748573b27392738273b753a79185718471927153413270a784a184a174917381739073a791847154714371827132717031) = box27924_9_gram44_run32 :=
  run_from_eq row27924Orientation.signs 32 16 0x907292a1213032b7a2b6b2a6a174ba53a352a791a391a281a2b6a574a174ba53a791a39121905287a784a184a574a1748573b27392738273b753a79185718471927153413270a784a184a174917381739073a791847154714371827132717031 box27924_9_gram44_run0_eq (box27924_9_gram44_run32_eq)

def box27924_9_gram44 : Tree 12 := .close 48 0x907292a1213032b7a2b6b2a6a174ba53a352a791a391a281a2b6a574a174ba53a791a39121905287a784a184a574a1748573b27392738273b753a79185718471927153413270a784a184a174917381739073a791847154714371827132717031
private theorem box27924_9_gram44_checked : box27924_9_gram44.checkToFrom row27924Orientation.signs (fun _ => false) box27924_9_gram43_left = true :=
  Tree.checkToFrom_close_eq box27924_9_gram44_run (by decide +kernel)

private def box27924_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram43_right.bind (run row27924Orientation.signs 32 0x92a1a2912190921021a9a2b692b6b2a6a174ba53a352a791a391a281a2b6a574a174ba53a352a791a391a2b6ba84a784a184a574a174b873b273927382732173ba53b753a352a791a391847153413270b475a784a184a574917381739073b753a79184715471537143717031))).map Grid.toRows)
private def box27924_9_gram45_run0 : Option (Grid 12) := box27924_9_gram45_run0Rows.map Grid.ofRows
private theorem box27924_9_gram45_run0_eq : (box27924_9_gram43_right.bind (run row27924Orientation.signs 32 0x92a1a2912190921021a9a2b692b6b2a6a174ba53a352a791a391a281a2b6a574a174ba53a352a791a391a2b6ba84a784a184a574a174b873b273927382732173ba53b753a352a791a391847153413270b475a784a184a574917381739073b753a79184715471537143717031)) = box27924_9_gram45_run0 := by decide +kernel

private def box27924_9_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram45_run0.bind (run row27924Orientation.signs 22 0x92a1a2912190921021a9a2b692b6b2a6a174ba53a352a791a391a281a2b6a574a174ba53a352a791a391a2b6))).map Grid.toRows)
private def box27924_9_gram45_run32 : Option (Grid 12) := box27924_9_gram45_run32Rows.map Grid.ofRows
private theorem box27924_9_gram45_run32_eq : (box27924_9_gram45_run0.bind (run row27924Orientation.signs 22 0x92a1a2912190921021a9a2b692b6b2a6a174ba53a352a791a391a281a2b6a574a174ba53a352a791a391a2b6)) = box27924_9_gram45_run32 := by decide +kernel

private theorem box27924_9_gram45_run : box27924_9_gram43_right.bind (run row27924Orientation.signs 54 0x92a1a2912190921021a9a2b692b6b2a6a174ba53a352a791a391a281a2b6a574a174ba53a352a791a391a2b6ba84a784a184a574a174b873b273927382732173ba53b753a352a791a391847153413270b475a784a184a574917381739073b753a79184715471537143717031) = box27924_9_gram45_run32 :=
  run_from_eq row27924Orientation.signs 32 22 0x92a1a2912190921021a9a2b692b6b2a6a174ba53a352a791a391a281a2b6a574a174ba53a352a791a391a2b6ba84a784a184a574a174b873b273927382732173ba53b753a352a791a391847153413270b475a784a184a574917381739073b753a79184715471537143717031 box27924_9_gram45_run0_eq (box27924_9_gram45_run32_eq)

def box27924_9_gram45 : Tree 12 := .close 54 0x92a1a2912190921021a9a2b692b6b2a6a174ba53a352a791a391a281a2b6a574a174ba53a352a791a391a2b6ba84a784a184a574a174b873b273927382732173ba53b753a352a791a391847153413270b475a784a184a574917381739073b753a79184715471537143717031
private theorem box27924_9_gram45_checked : box27924_9_gram45.checkToFrom row27924Orientation.signs (fun _ => false) box27924_9_gram43_right = true :=
  Tree.checkToFrom_close_eq box27924_9_gram45_run (by decide +kernel)

def box27924_9_gram43 : Tree 12 := .split 9 0x9173859792874375a1849783827381735371 1 7 (-79558858047833) box27924_9_gram44 box27924_9_gram45
private theorem box27924_9_gram43_checked : box27924_9_gram43.checkToFrom row27924Orientation.signs (fun _ => false) box27924_9_gram42_left = true :=
  Tree.checkToFrom_split_eq box27924_9_gram43_run box27924_9_gram43_left_eq box27924_9_gram43_right_eq box27924_9_gram44_checked box27924_9_gram45_checked

private def box27924_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram42_right.bind (run row27924Orientation.signs 14 0x3210502121303210213032109573a041213097839283827381733271))).map Grid.toRows)
private def box27924_9_gram46_run0 : Option (Grid 12) := box27924_9_gram46_run0Rows.map Grid.ofRows
private theorem box27924_9_gram46_run0_eq : (box27924_9_gram42_right.bind (run row27924Orientation.signs 14 0x3210502121303210213032109573a041213097839283827381733271)) = box27924_9_gram46_run0 := by decide +kernel

private theorem box27924_9_gram46_run : box27924_9_gram42_right.bind (run row27924Orientation.signs 14 0x3210502121303210213032109573a041213097839283827381733271) = box27924_9_gram46_run0 :=
  box27924_9_gram46_run0_eq

private def box27924_9_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_9_gram46_run0 0 0 1 7 (-79558858047833) false).map Grid.toRows)
private def box27924_9_gram46_left : Option (Grid 12) := box27924_9_gram46_leftRows.map Grid.ofRows
private theorem box27924_9_gram46_left_eq : splitChild? row27924Orientation.signs box27924_9_gram46_run0 0 0 1 7 (-79558858047833) false = box27924_9_gram46_left := by decide +kernel

private def box27924_9_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_9_gram46_run0 0 0 1 7 (-79558858047833) true).map Grid.toRows)
private def box27924_9_gram46_right : Option (Grid 12) := box27924_9_gram46_rightRows.map Grid.ofRows
private theorem box27924_9_gram46_right_eq : splitChild? row27924Orientation.signs box27924_9_gram46_run0 0 0 1 7 (-79558858047833) true = box27924_9_gram46_right := by decide +kernel

private def box27924_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram46_left.bind (run row27924Orientation.signs 32 0xb0a4a0848073b4a2b092a0927092ba62a062a28142714251ba212130321060a93297a2b692b6b2a6b475b175ba848273b253ba62a062b732a2815271b8212130962096ba3297a2b692b6b2a6b475ba84b25360b2ba62b732a2815271b8212130321096bab2a6b475b17592738273b073b253ba62b732b132a28121303210b2a68273b253ba62a281527121303210b2a68273b253ba62a2815271ba9021303210b2a6a0848273b073b753b253527153414031ba9021303210a184a281a08184714371435021305097a18482738173b07390738073b753847154715371827132717031))).map Grid.toRows)
private def box27924_9_gram47_run0 : Option (Grid 12) := box27924_9_gram47_run0Rows.map Grid.ofRows
private theorem box27924_9_gram47_run0_eq : (box27924_9_gram46_left.bind (run row27924Orientation.signs 32 0xb0a4a0848073b4a2b092a0927092ba62a062a28142714251ba212130321060a93297a2b692b6b2a6b475b175ba848273b253ba62a062b732a2815271b8212130962096ba3297a2b692b6b2a6b475ba84b25360b2ba62b732a2815271b8212130321096bab2a6b475b17592738273b073b253ba62b732b132a28121303210b2a68273b253ba62a281527121303210b2a68273b253ba62a2815271ba9021303210b2a6a0848273b073b753b253527153414031ba9021303210a184a281a08184714371435021305097a18482738173b07390738073b753847154715371827132717031)) = box27924_9_gram47_run0 := by decide +kernel

private def box27924_9_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram47_run0.bind (run row27924Orientation.signs 32 0xb0a4a0848073b4a2b092a0927092ba62a062a28142714251ba212130321060a93297a2b692b6b2a6b475b175ba848273b253ba62a062b732a2815271b8212130962096ba3297a2b692b6b2a6b475ba84b25360b2ba62b732a2815271b8212130321096bab2a6b475b17592738273b073b253ba62b732b132a28121303210b2a68273b253ba62a281527121303210b2a68273b253ba62a2815271ba9021303210b2a6))).map Grid.toRows)
private def box27924_9_gram47_run32 : Option (Grid 12) := box27924_9_gram47_run32Rows.map Grid.ofRows
private theorem box27924_9_gram47_run32_eq : (box27924_9_gram47_run0.bind (run row27924Orientation.signs 32 0xb0a4a0848073b4a2b092a0927092ba62a062a28142714251ba212130321060a93297a2b692b6b2a6b475b175ba848273b253ba62a062b732a2815271b8212130962096ba3297a2b692b6b2a6b475ba84b25360b2ba62b732a2815271b8212130321096bab2a6b475b17592738273b073b253ba62b732b132a28121303210b2a68273b253ba62a281527121303210b2a68273b253ba62a2815271ba9021303210b2a6)) = box27924_9_gram47_run32 := by decide +kernel

private def box27924_9_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram47_run32.bind (run row27924Orientation.signs 32 0xb0a4a0848073b4a2b092a0927092ba62a062a28142714251ba212130321060a93297a2b692b6b2a6b475b175ba848273b253ba62a062b732a2815271b8212130962096ba3297a2b692b6b2a6b475ba84b25360b2ba62b732a2815271b82121303210))).map Grid.toRows)
private def box27924_9_gram47_run64 : Option (Grid 12) := box27924_9_gram47_run64Rows.map Grid.ofRows
private theorem box27924_9_gram47_run64_eq : (box27924_9_gram47_run32.bind (run row27924Orientation.signs 32 0xb0a4a0848073b4a2b092a0927092ba62a062a28142714251ba212130321060a93297a2b692b6b2a6b475b175ba848273b253ba62a062b732a2815271b8212130962096ba3297a2b692b6b2a6b475ba84b25360b2ba62b732a2815271b82121303210)) = box27924_9_gram47_run64 := by decide +kernel

private def box27924_9_gram47_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram47_run64.bind (run row27924Orientation.signs 17 0xb0a4a0848073b4a2b092a0927092ba62a062a28142714251ba212130321060a93297))).map Grid.toRows)
private def box27924_9_gram47_run96 : Option (Grid 12) := box27924_9_gram47_run96Rows.map Grid.ofRows
private theorem box27924_9_gram47_run96_eq : (box27924_9_gram47_run64.bind (run row27924Orientation.signs 17 0xb0a4a0848073b4a2b092a0927092ba62a062a28142714251ba212130321060a93297)) = box27924_9_gram47_run96 := by decide +kernel

private theorem box27924_9_gram47_run : box27924_9_gram46_left.bind (run row27924Orientation.signs 113 0xb0a4a0848073b4a2b092a0927092ba62a062a28142714251ba212130321060a93297a2b692b6b2a6b475b175ba848273b253ba62a062b732a2815271b8212130962096ba3297a2b692b6b2a6b475ba84b25360b2ba62b732a2815271b8212130321096bab2a6b475b17592738273b073b253ba62b732b132a28121303210b2a68273b253ba62a281527121303210b2a68273b253ba62a2815271ba9021303210b2a6a0848273b073b753b253527153414031ba9021303210a184a281a08184714371435021305097a18482738173b07390738073b753847154715371827132717031) = box27924_9_gram47_run96 :=
  run_from_eq row27924Orientation.signs 32 81 0xb0a4a0848073b4a2b092a0927092ba62a062a28142714251ba212130321060a93297a2b692b6b2a6b475b175ba848273b253ba62a062b732a2815271b8212130962096ba3297a2b692b6b2a6b475ba84b25360b2ba62b732a2815271b8212130321096bab2a6b475b17592738273b073b253ba62b732b132a28121303210b2a68273b253ba62a281527121303210b2a68273b253ba62a2815271ba9021303210b2a6a0848273b073b753b253527153414031ba9021303210a184a281a08184714371435021305097a18482738173b07390738073b753847154715371827132717031 box27924_9_gram47_run0_eq (run_from_eq row27924Orientation.signs 32 49 0xb0a4a0848073b4a2b092a0927092ba62a062a28142714251ba212130321060a93297a2b692b6b2a6b475b175ba848273b253ba62a062b732a2815271b8212130962096ba3297a2b692b6b2a6b475ba84b25360b2ba62b732a2815271b8212130321096bab2a6b475b17592738273b073b253ba62b732b132a28121303210b2a68273b253ba62a281527121303210b2a68273b253ba62a2815271ba9021303210b2a6 box27924_9_gram47_run32_eq (run_from_eq row27924Orientation.signs 32 17 0xb0a4a0848073b4a2b092a0927092ba62a062a28142714251ba212130321060a93297a2b692b6b2a6b475b175ba848273b253ba62a062b732a2815271b8212130962096ba3297a2b692b6b2a6b475ba84b25360b2ba62b732a2815271b82121303210 box27924_9_gram47_run64_eq (box27924_9_gram47_run96_eq)))

def box27924_9_gram47 : Tree 12 := .close 113 0xb0a4a0848073b4a2b092a0927092ba62a062a28142714251ba212130321060a93297a2b692b6b2a6b475b175ba848273b253ba62a062b732a2815271b8212130962096ba3297a2b692b6b2a6b475ba84b25360b2ba62b732a2815271b8212130321096bab2a6b475b17592738273b073b253ba62b732b132a28121303210b2a68273b253ba62a281527121303210b2a68273b253ba62a2815271ba9021303210b2a6a0848273b073b753b253527153414031ba9021303210a184a281a08184714371435021305097a18482738173b07390738073b753847154715371827132717031
private theorem box27924_9_gram47_checked : box27924_9_gram47.checkToFrom row27924Orientation.signs (fun _ => false) box27924_9_gram46_left = true :=
  Tree.checkToFrom_close_eq box27924_9_gram47_run (by decide +kernel)

private def box27924_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram46_right.bind (run row27924Orientation.signs 11 0xa395a574a791a39184714375a1849173817354715371))).map Grid.toRows)
private def box27924_9_gram48_run0 : Option (Grid 12) := box27924_9_gram48_run0Rows.map Grid.ofRows
private theorem box27924_9_gram48_run0_eq : (box27924_9_gram46_right.bind (run row27924Orientation.signs 11 0xa395a574a791a39184714375a1849173817354715371)) = box27924_9_gram48_run0 := by decide +kernel

private theorem box27924_9_gram48_run : box27924_9_gram46_right.bind (run row27924Orientation.signs 11 0xa395a574a791a39184714375a1849173817354715371) = box27924_9_gram48_run0 :=
  box27924_9_gram48_run0_eq

private def box27924_9_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_9_gram48_run0 0 0 3 7 (90158237487308) false).map Grid.toRows)
private def box27924_9_gram48_left : Option (Grid 12) := box27924_9_gram48_leftRows.map Grid.ofRows
private theorem box27924_9_gram48_left_eq : splitChild? row27924Orientation.signs box27924_9_gram48_run0 0 0 3 7 (90158237487308) false = box27924_9_gram48_left := by decide +kernel

private def box27924_9_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_9_gram48_run0 0 0 3 7 (90158237487308) true).map Grid.toRows)
private def box27924_9_gram48_right : Option (Grid 12) := box27924_9_gram48_rightRows.map Grid.ofRows
private theorem box27924_9_gram48_right_eq : splitChild? row27924Orientation.signs box27924_9_gram48_run0 0 0 3 7 (90158237487308) true = box27924_9_gram48_right := by decide +kernel

private def box27924_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram48_left.bind (run row27924Orientation.signs 23 0x90a4a072a791a781a2819471827140312180a2b6a1849783b27382739173817390738073ba53b753537143717031))).map Grid.toRows)
private def box27924_9_gram49_run0 : Option (Grid 12) := box27924_9_gram49_run0Rows.map Grid.ofRows
private theorem box27924_9_gram49_run0_eq : (box27924_9_gram48_left.bind (run row27924Orientation.signs 23 0x90a4a072a791a781a2819471827140312180a2b6a1849783b27382739173817390738073ba53b753537143717031)) = box27924_9_gram49_run0 := by decide +kernel

private theorem box27924_9_gram49_run : box27924_9_gram48_left.bind (run row27924Orientation.signs 23 0x90a4a072a791a781a2819471827140312180a2b6a1849783b27382739173817390738073ba53b753537143717031) = box27924_9_gram49_run0 :=
  box27924_9_gram49_run0_eq

def box27924_9_gram49 : Tree 12 := .close 23 0x90a4a072a791a781a2819471827140312180a2b6a1849783b27382739173817390738073ba53b753537143717031
private theorem box27924_9_gram49_checked : box27924_9_gram49.checkToFrom row27924Orientation.signs (fun _ => false) box27924_9_gram48_left = true :=
  Tree.checkToFrom_close_eq box27924_9_gram49_run (by decide +kernel)

private def box27924_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram48_right.bind (run row27924Orientation.signs 28 0x21a8a2b6a174b273b753ba43a352a791a281827121803270b397a395b475a184b793978395738273917381738073b7535371437132717031))).map Grid.toRows)
private def box27924_9_gram50_run0 : Option (Grid 12) := box27924_9_gram50_run0Rows.map Grid.ofRows
private theorem box27924_9_gram50_run0_eq : (box27924_9_gram48_right.bind (run row27924Orientation.signs 28 0x21a8a2b6a174b273b753ba43a352a791a281827121803270b397a395b475a184b793978395738273917381738073b7535371437132717031)) = box27924_9_gram50_run0 := by decide +kernel

private theorem box27924_9_gram50_run : box27924_9_gram48_right.bind (run row27924Orientation.signs 28 0x21a8a2b6a174b273b753ba43a352a791a281827121803270b397a395b475a184b793978395738273917381738073b7535371437132717031) = box27924_9_gram50_run0 :=
  box27924_9_gram50_run0_eq

def box27924_9_gram50 : Tree 12 := .close 28 0x21a8a2b6a174b273b753ba43a352a791a281827121803270b397a395b475a184b793978395738273917381738073b7535371437132717031
private theorem box27924_9_gram50_checked : box27924_9_gram50.checkToFrom row27924Orientation.signs (fun _ => false) box27924_9_gram48_right = true :=
  Tree.checkToFrom_close_eq box27924_9_gram50_run (by decide +kernel)

def box27924_9_gram48 : Tree 12 := .split 11 0xa395a574a791a39184714375a1849173817354715371 3 7 (90158237487308) box27924_9_gram49 box27924_9_gram50
private theorem box27924_9_gram48_checked : box27924_9_gram48.checkToFrom row27924Orientation.signs (fun _ => false) box27924_9_gram46_right = true :=
  Tree.checkToFrom_split_eq box27924_9_gram48_run box27924_9_gram48_left_eq box27924_9_gram48_right_eq box27924_9_gram49_checked box27924_9_gram50_checked

def box27924_9_gram46 : Tree 12 := .split 14 0x3210502121303210213032109573a041213097839283827381733271 1 7 (-79558858047833) box27924_9_gram47 box27924_9_gram48
private theorem box27924_9_gram46_checked : box27924_9_gram46.checkToFrom row27924Orientation.signs (fun _ => false) box27924_9_gram42_right = true :=
  Tree.checkToFrom_split_eq box27924_9_gram46_run box27924_9_gram46_left_eq box27924_9_gram46_right_eq box27924_9_gram47_checked box27924_9_gram48_checked

def box27924_9_gram42 : Tree 12 := .split 1 0x5471 3 7 (80609547397966) box27924_9_gram43 box27924_9_gram46
private theorem box27924_9_gram42_checked : box27924_9_gram42.checkToFrom row27924Orientation.signs (fun _ => false) box27924_9_gram36_right = true :=
  Tree.checkToFrom_split_eq box27924_9_gram42_run box27924_9_gram42_left_eq box27924_9_gram42_right_eq box27924_9_gram43_checked box27924_9_gram46_checked

def box27924_9_gram36 : Tree 12 := .split 2 0xb8979783 1 7 (-90807148285016) box27924_9_gram37 box27924_9_gram42
theorem box27924_9_gram36_checked : box27924_9_gram36.checkToFrom row27924Orientation.signs (fun _ => false) box27924_9_gram16_right = true :=
  Tree.checkToFrom_split_eq box27924_9_gram36_run box27924_9_gram36_left_eq box27924_9_gram36_right_eq box27924_9_gram37_checked box27924_9_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
