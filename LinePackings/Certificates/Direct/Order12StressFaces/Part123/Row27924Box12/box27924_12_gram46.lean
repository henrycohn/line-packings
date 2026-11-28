module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box12.Bounds

/-! # Gram checks for row 27924 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27924_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram16_right.bind (run row27924Orientation.signs 2 0xb8979783))).map Grid.toRows)
private def box27924_12_gram46_run0 : Option (Grid 12) := box27924_12_gram46_run0Rows.map Grid.ofRows
private theorem box27924_12_gram46_run0_eq : (box27924_12_gram16_right.bind (run row27924Orientation.signs 2 0xb8979783)) = box27924_12_gram46_run0 := by decide +kernel

private theorem box27924_12_gram46_run : box27924_12_gram16_right.bind (run row27924Orientation.signs 2 0xb8979783) = box27924_12_gram46_run0 :=
  box27924_12_gram46_run0_eq

private def box27924_12_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram46_run0 0 0 1 7 (-91356711596220) false).map Grid.toRows)
private def box27924_12_gram46_left : Option (Grid 12) := box27924_12_gram46_leftRows.map Grid.ofRows
private theorem box27924_12_gram46_left_eq : splitChild? row27924Orientation.signs box27924_12_gram46_run0 0 0 1 7 (-91356711596220) false = box27924_12_gram46_left := by decide +kernel

private def box27924_12_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram46_run0 0 0 1 7 (-91356711596220) true).map Grid.toRows)
private def box27924_12_gram46_right : Option (Grid 12) := box27924_12_gram46_rightRows.map Grid.ofRows
private theorem box27924_12_gram46_right_eq : splitChild? row27924Orientation.signs box27924_12_gram46_run0 0 0 1 7 (-91356711596220) true = box27924_12_gram46_right := by decide +kernel

private def box27924_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram46_left.bind (run row27924Orientation.signs 10 0x3210928350212130321021309175547182713271))).map Grid.toRows)
private def box27924_12_gram47_run0 : Option (Grid 12) := box27924_12_gram47_run0Rows.map Grid.ofRows
private theorem box27924_12_gram47_run0_eq : (box27924_12_gram46_left.bind (run row27924Orientation.signs 10 0x3210928350212130321021309175547182713271)) = box27924_12_gram47_run0 := by decide +kernel

private theorem box27924_12_gram47_run : box27924_12_gram46_left.bind (run row27924Orientation.signs 10 0x3210928350212130321021309175547182713271) = box27924_12_gram47_run0 :=
  box27924_12_gram47_run0_eq

private def box27924_12_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram47_run0 0 0 3 7 (82589503588222) false).map Grid.toRows)
private def box27924_12_gram47_left : Option (Grid 12) := box27924_12_gram47_leftRows.map Grid.ofRows
private theorem box27924_12_gram47_left_eq : splitChild? row27924Orientation.signs box27924_12_gram47_run0 0 0 3 7 (82589503588222) false = box27924_12_gram47_left := by decide +kernel

private def box27924_12_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram47_run0 0 0 3 7 (82589503588222) true).map Grid.toRows)
private def box27924_12_gram47_right : Option (Grid 12) := box27924_12_gram47_rightRows.map Grid.ofRows
private theorem box27924_12_gram47_right_eq : splitChild? row27924Orientation.signs box27924_12_gram47_run0 0 0 3 7 (82589503588222) true = box27924_12_gram47_right := by decide +kernel

private def box27924_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram47_left.bind (run row27924Orientation.signs 3 0x435085979783))).map Grid.toRows)
private def box27924_12_gram48_run0 : Option (Grid 12) := box27924_12_gram48_run0Rows.map Grid.ofRows
private theorem box27924_12_gram48_run0_eq : (box27924_12_gram47_left.bind (run row27924Orientation.signs 3 0x435085979783)) = box27924_12_gram48_run0 := by decide +kernel

private theorem box27924_12_gram48_run : box27924_12_gram47_left.bind (run row27924Orientation.signs 3 0x435085979783) = box27924_12_gram48_run0 :=
  box27924_12_gram48_run0_eq

private def box27924_12_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram48_run0 0 0 1 7 (-102151469948180) false).map Grid.toRows)
private def box27924_12_gram48_left : Option (Grid 12) := box27924_12_gram48_leftRows.map Grid.ofRows
private theorem box27924_12_gram48_left_eq : splitChild? row27924Orientation.signs box27924_12_gram48_run0 0 0 1 7 (-102151469948180) false = box27924_12_gram48_left := by decide +kernel

private def box27924_12_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram48_run0 0 0 1 7 (-102151469948180) true).map Grid.toRows)
private def box27924_12_gram48_right : Option (Grid 12) := box27924_12_gram48_rightRows.map Grid.ofRows
private theorem box27924_12_gram48_right_eq : splitChild? row27924Orientation.signs box27924_12_gram48_run0 0 0 1 7 (-102151469948180) true = box27924_12_gram48_right := by decide +kernel

private def box27924_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram48_left.bind (run row27924Orientation.signs 32 0x21a992a5a265a584a17465b3a5626352a2815321a790213032105287a2b6a17465b39573857392738273b253a06263526532a281a54185415321ba90a7902130632032105287a184a0848573b07390738073b7537053a0626052a28184715271854153414031502143502130a184819382739173504354714371827132717031))).map Grid.toRows)
private def box27924_12_gram49_run0 : Option (Grid 12) := box27924_12_gram49_run0Rows.map Grid.ofRows
private theorem box27924_12_gram49_run0_eq : (box27924_12_gram48_left.bind (run row27924Orientation.signs 32 0x21a992a5a265a584a17465b3a5626352a2815321a790213032105287a2b6a17465b39573857392738273b253a06263526532a281a54185415321ba90a7902130632032105287a184a0848573b07390738073b7537053a0626052a28184715271854153414031502143502130a184819382739173504354714371827132717031)) = box27924_12_gram49_run0 := by decide +kernel

private def box27924_12_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram49_run0.bind (run row27924Orientation.signs 32 0x21a992a5a265a584a17465b3a5626352a2815321a790213032105287a2b6a17465b39573857392738273b253a06263526532a281a54185415321ba90a7902130))).map Grid.toRows)
private def box27924_12_gram49_run32 : Option (Grid 12) := box27924_12_gram49_run32Rows.map Grid.ofRows
private theorem box27924_12_gram49_run32_eq : (box27924_12_gram49_run0.bind (run row27924Orientation.signs 32 0x21a992a5a265a584a17465b3a5626352a2815321a790213032105287a2b6a17465b39573857392738273b253a06263526532a281a54185415321ba90a7902130)) = box27924_12_gram49_run32 := by decide +kernel

private theorem box27924_12_gram49_run : box27924_12_gram48_left.bind (run row27924Orientation.signs 64 0x21a992a5a265a584a17465b3a5626352a2815321a790213032105287a2b6a17465b39573857392738273b253a06263526532a281a54185415321ba90a7902130632032105287a184a0848573b07390738073b7537053a0626052a28184715271854153414031502143502130a184819382739173504354714371827132717031) = box27924_12_gram49_run32 :=
  run_from_eq row27924Orientation.signs 32 32 0x21a992a5a265a584a17465b3a5626352a2815321a790213032105287a2b6a17465b39573857392738273b253a06263526532a281a54185415321ba90a7902130632032105287a184a0848573b07390738073b7537053a0626052a28184715271854153414031502143502130a184819382739173504354714371827132717031 box27924_12_gram49_run0_eq (box27924_12_gram49_run32_eq)

def box27924_12_gram49 : Tree 12 := .close 64 0x21a992a5a265a584a17465b3a5626352a2815321a790213032105287a2b6a17465b39573857392738273b253a06263526532a281a54185415321ba90a7902130632032105287a184a0848573b07390738073b7537053a0626052a28184715271854153414031502143502130a184819382739173504354714371827132717031
private theorem box27924_12_gram49_checked : box27924_12_gram49.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram48_left = true :=
  Tree.checkToFrom_close_eq box27924_12_gram49_run (by decide +kernel)

private def box27924_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram48_right.bind (run row27924Orientation.signs 13 0xba90a084b073b75384715341a041403181738073547143717031))).map Grid.toRows)
private def box27924_12_gram50_run0 : Option (Grid 12) := box27924_12_gram50_run0Rows.map Grid.ofRows
private theorem box27924_12_gram50_run0_eq : (box27924_12_gram48_right.bind (run row27924Orientation.signs 13 0xba90a084b073b75384715341a041403181738073547143717031)) = box27924_12_gram50_run0 := by decide +kernel

private theorem box27924_12_gram50_run : box27924_12_gram48_right.bind (run row27924Orientation.signs 13 0xba90a084b073b75384715341a041403181738073547143717031) = box27924_12_gram50_run0 :=
  box27924_12_gram50_run0_eq

private def box27924_12_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram50_run0 0 0 3 7 (73255946570928) false).map Grid.toRows)
private def box27924_12_gram50_left : Option (Grid 12) := box27924_12_gram50_leftRows.map Grid.ofRows
private theorem box27924_12_gram50_left_eq : splitChild? row27924Orientation.signs box27924_12_gram50_run0 0 0 3 7 (73255946570928) false = box27924_12_gram50_left := by decide +kernel

private def box27924_12_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram50_run0 0 0 3 7 (73255946570928) true).map Grid.toRows)
private def box27924_12_gram50_right : Option (Grid 12) := box27924_12_gram50_rightRows.map Grid.ofRows
private theorem box27924_12_gram50_right_eq : splitChild? row27924Orientation.signs box27924_12_gram50_run0 0 0 3 7 (73255946570928) true = box27924_12_gram50_right := by decide +kernel

private def box27924_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram50_left.bind (run row27924Orientation.signs 32 0x21a9a2b692a5ba84a574a174b8739573b27392739173b753ba43a891a791a391a781a28184715341b3975287a2b6b475a18497838573b273827391738173b75353714371))).map Grid.toRows)
private def box27924_12_gram51_run0 : Option (Grid 12) := box27924_12_gram51_run0Rows.map Grid.ofRows
private theorem box27924_12_gram51_run0_eq : (box27924_12_gram50_left.bind (run row27924Orientation.signs 32 0x21a9a2b692a5ba84a574a174b8739573b27392739173b753ba43a891a791a391a781a28184715341b3975287a2b6b475a18497838573b273827391738173b75353714371)) = box27924_12_gram51_run0 := by decide +kernel

private def box27924_12_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram51_run0.bind (run row27924Orientation.signs 2 0x21a9a2b6))).map Grid.toRows)
private def box27924_12_gram51_run32 : Option (Grid 12) := box27924_12_gram51_run32Rows.map Grid.ofRows
private theorem box27924_12_gram51_run32_eq : (box27924_12_gram51_run0.bind (run row27924Orientation.signs 2 0x21a9a2b6)) = box27924_12_gram51_run32 := by decide +kernel

private theorem box27924_12_gram51_run : box27924_12_gram50_left.bind (run row27924Orientation.signs 34 0x21a9a2b692a5ba84a574a174b8739573b27392739173b753ba43a891a791a391a781a28184715341b3975287a2b6b475a18497838573b273827391738173b75353714371) = box27924_12_gram51_run32 :=
  run_from_eq row27924Orientation.signs 32 2 0x21a9a2b692a5ba84a574a174b8739573b27392739173b753ba43a891a791a391a781a28184715341b3975287a2b6b475a18497838573b273827391738173b75353714371 box27924_12_gram51_run0_eq (box27924_12_gram51_run32_eq)

def box27924_12_gram51 : Tree 12 := .close 34 0x21a9a2b692a5ba84a574a174b8739573b27392739173b753ba43a891a791a391a781a28184715341b3975287a2b6b475a18497838573b273827391738173b75353714371
private theorem box27924_12_gram51_checked : box27924_12_gram51.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram50_left = true :=
  Tree.checkToFrom_close_eq box27924_12_gram51_run (by decide +kernel)

private def box27924_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram50_right.bind (run row27924Orientation.signs 22 0x21a9a2b6a17492739173b253ba43a791a391534121305287b475a18497838573827391738173b75343713271))).map Grid.toRows)
private def box27924_12_gram52_run0 : Option (Grid 12) := box27924_12_gram52_run0Rows.map Grid.ofRows
private theorem box27924_12_gram52_run0_eq : (box27924_12_gram50_right.bind (run row27924Orientation.signs 22 0x21a9a2b6a17492739173b253ba43a791a391534121305287b475a18497838573827391738173b75343713271)) = box27924_12_gram52_run0 := by decide +kernel

private theorem box27924_12_gram52_run : box27924_12_gram50_right.bind (run row27924Orientation.signs 22 0x21a9a2b6a17492739173b253ba43a791a391534121305287b475a18497838573827391738173b75343713271) = box27924_12_gram52_run0 :=
  box27924_12_gram52_run0_eq

def box27924_12_gram52 : Tree 12 := .close 22 0x21a9a2b6a17492739173b253ba43a791a391534121305287b475a18497838573827391738173b75343713271
private theorem box27924_12_gram52_checked : box27924_12_gram52.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram50_right = true :=
  Tree.checkToFrom_close_eq box27924_12_gram52_run (by decide +kernel)

def box27924_12_gram50 : Tree 12 := .split 13 0xba90a084b073b75384715341a041403181738073547143717031 3 7 (73255946570928) box27924_12_gram51 box27924_12_gram52
private theorem box27924_12_gram50_checked : box27924_12_gram50.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram48_right = true :=
  Tree.checkToFrom_split_eq box27924_12_gram50_run box27924_12_gram50_left_eq box27924_12_gram50_right_eq box27924_12_gram51_checked box27924_12_gram52_checked

def box27924_12_gram48 : Tree 12 := .split 3 0x435085979783 1 7 (-102151469948180) box27924_12_gram49 box27924_12_gram50
private theorem box27924_12_gram48_checked : box27924_12_gram48.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram47_left = true :=
  Tree.checkToFrom_split_eq box27924_12_gram48_run box27924_12_gram48_left_eq box27924_12_gram48_right_eq box27924_12_gram49_checked box27924_12_gram50_checked

private def box27924_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram47_right.bind (run row27924Orientation.signs 32 0x21a9a2b692b6b2a6a174928382739173b2539172ba62a16296526152a281527173215321ba90a79096502130321061a85287b2a6a184a08465b39783928385738273b07390738073b753b253a0626352605285326532813271327032a281527170314031862173215321ba904350213086206320612032105097a184a08495736152605281327032a08152714031a0215021435021303210978382732173b07390738073b7535043a281437132717031))).map Grid.toRows)
private def box27924_12_gram53_run0 : Option (Grid 12) := box27924_12_gram53_run0Rows.map Grid.ofRows
private theorem box27924_12_gram53_run0_eq : (box27924_12_gram47_right.bind (run row27924Orientation.signs 32 0x21a9a2b692b6b2a6a174928382739173b2539172ba62a16296526152a281527173215321ba90a79096502130321061a85287b2a6a184a08465b39783928385738273b07390738073b753b253a0626352605285326532813271327032a281527170314031862173215321ba904350213086206320612032105097a184a08495736152605281327032a08152714031a0215021435021303210978382732173b07390738073b7535043a281437132717031)) = box27924_12_gram53_run0 := by decide +kernel

private def box27924_12_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram53_run0.bind (run row27924Orientation.signs 32 0x21a9a2b692b6b2a6a174928382739173b2539172ba62a16296526152a281527173215321ba90a79096502130321061a85287b2a6a184a08465b39783928385738273b07390738073b753b253a0626352605285326532813271327032a281527170314031862173215321ba9043502130))).map Grid.toRows)
private def box27924_12_gram53_run32 : Option (Grid 12) := box27924_12_gram53_run32Rows.map Grid.ofRows
private theorem box27924_12_gram53_run32_eq : (box27924_12_gram53_run0.bind (run row27924Orientation.signs 32 0x21a9a2b692b6b2a6a174928382739173b2539172ba62a16296526152a281527173215321ba90a79096502130321061a85287b2a6a184a08465b39783928385738273b07390738073b753b253a0626352605285326532813271327032a281527170314031862173215321ba9043502130)) = box27924_12_gram53_run32 := by decide +kernel

private def box27924_12_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram53_run32.bind (run row27924Orientation.signs 24 0x21a9a2b692b6b2a6a174928382739173b2539172ba62a16296526152a281527173215321ba90a79096502130321061a8))).map Grid.toRows)
private def box27924_12_gram53_run64 : Option (Grid 12) := box27924_12_gram53_run64Rows.map Grid.ofRows
private theorem box27924_12_gram53_run64_eq : (box27924_12_gram53_run32.bind (run row27924Orientation.signs 24 0x21a9a2b692b6b2a6a174928382739173b2539172ba62a16296526152a281527173215321ba90a79096502130321061a8)) = box27924_12_gram53_run64 := by decide +kernel

private theorem box27924_12_gram53_run : box27924_12_gram47_right.bind (run row27924Orientation.signs 88 0x21a9a2b692b6b2a6a174928382739173b2539172ba62a16296526152a281527173215321ba90a79096502130321061a85287b2a6a184a08465b39783928385738273b07390738073b753b253a0626352605285326532813271327032a281527170314031862173215321ba904350213086206320612032105097a184a08495736152605281327032a08152714031a0215021435021303210978382732173b07390738073b7535043a281437132717031) = box27924_12_gram53_run64 :=
  run_from_eq row27924Orientation.signs 32 56 0x21a9a2b692b6b2a6a174928382739173b2539172ba62a16296526152a281527173215321ba90a79096502130321061a85287b2a6a184a08465b39783928385738273b07390738073b753b253a0626352605285326532813271327032a281527170314031862173215321ba904350213086206320612032105097a184a08495736152605281327032a08152714031a0215021435021303210978382732173b07390738073b7535043a281437132717031 box27924_12_gram53_run0_eq (run_from_eq row27924Orientation.signs 32 24 0x21a9a2b692b6b2a6a174928382739173b2539172ba62a16296526152a281527173215321ba90a79096502130321061a85287b2a6a184a08465b39783928385738273b07390738073b753b253a0626352605285326532813271327032a281527170314031862173215321ba9043502130 box27924_12_gram53_run32_eq (box27924_12_gram53_run64_eq))

def box27924_12_gram53 : Tree 12 := .close 88 0x21a9a2b692b6b2a6a174928382739173b2539172ba62a16296526152a281527173215321ba90a79096502130321061a85287b2a6a184a08465b39783928385738273b07390738073b753b253a0626352605285326532813271327032a281527170314031862173215321ba904350213086206320612032105097a184a08495736152605281327032a08152714031a0215021435021303210978382732173b07390738073b7535043a281437132717031
private theorem box27924_12_gram53_checked : box27924_12_gram53.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram47_right = true :=
  Tree.checkToFrom_close_eq box27924_12_gram53_run (by decide +kernel)

def box27924_12_gram47 : Tree 12 := .split 10 0x3210928350212130321021309175547182713271 3 7 (82589503588222) box27924_12_gram48 box27924_12_gram53
private theorem box27924_12_gram47_checked : box27924_12_gram47.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram46_left = true :=
  Tree.checkToFrom_split_eq box27924_12_gram47_run box27924_12_gram47_left_eq box27924_12_gram47_right_eq box27924_12_gram48_checked box27924_12_gram53_checked

private def box27924_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram46_right.bind (run row27924Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27924_12_gram54_run0 : Option (Grid 12) := box27924_12_gram54_run0Rows.map Grid.ofRows
private theorem box27924_12_gram54_run0_eq : (box27924_12_gram46_right.bind (run row27924Orientation.signs 1 0x5471)) = box27924_12_gram54_run0 := by decide +kernel

private theorem box27924_12_gram54_run : box27924_12_gram46_right.bind (run row27924Orientation.signs 1 0x5471) = box27924_12_gram54_run0 :=
  box27924_12_gram54_run0_eq

private def box27924_12_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram54_run0 0 0 3 7 (82589503588222) false).map Grid.toRows)
private def box27924_12_gram54_left : Option (Grid 12) := box27924_12_gram54_leftRows.map Grid.ofRows
private theorem box27924_12_gram54_left_eq : splitChild? row27924Orientation.signs box27924_12_gram54_run0 0 0 3 7 (82589503588222) false = box27924_12_gram54_left := by decide +kernel

private def box27924_12_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram54_run0 0 0 3 7 (82589503588222) true).map Grid.toRows)
private def box27924_12_gram54_right : Option (Grid 12) := box27924_12_gram54_rightRows.map Grid.ofRows
private theorem box27924_12_gram54_right_eq : splitChild? row27924Orientation.signs box27924_12_gram54_run0 0 0 3 7 (82589503588222) true = box27924_12_gram54_right := by decide +kernel

private def box27924_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram54_left.bind (run row27924Orientation.signs 5 0x92874375978382735371))).map Grid.toRows)
private def box27924_12_gram55_run0 : Option (Grid 12) := box27924_12_gram55_run0Rows.map Grid.ofRows
private theorem box27924_12_gram55_run0_eq : (box27924_12_gram54_left.bind (run row27924Orientation.signs 5 0x92874375978382735371)) = box27924_12_gram55_run0 := by decide +kernel

private theorem box27924_12_gram55_run : box27924_12_gram54_left.bind (run row27924Orientation.signs 5 0x92874375978382735371) = box27924_12_gram55_run0 :=
  box27924_12_gram55_run0_eq

private def box27924_12_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram55_run0 0 0 1 7 (-80561953244260) false).map Grid.toRows)
private def box27924_12_gram55_left : Option (Grid 12) := box27924_12_gram55_leftRows.map Grid.ofRows
private theorem box27924_12_gram55_left_eq : splitChild? row27924Orientation.signs box27924_12_gram55_run0 0 0 1 7 (-80561953244260) false = box27924_12_gram55_left := by decide +kernel

private def box27924_12_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram55_run0 0 0 1 7 (-80561953244260) true).map Grid.toRows)
private def box27924_12_gram55_right : Option (Grid 12) := box27924_12_gram55_rightRows.map Grid.ofRows
private theorem box27924_12_gram55_right_eq : splitChild? row27924Orientation.signs box27924_12_gram55_run0 0 0 1 7 (-80561953244260) true = box27924_12_gram55_right := by decide +kernel

private def box27924_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram55_left.bind (run row27924Orientation.signs 10 0xa174a791a174a791a18484719173817354713271))).map Grid.toRows)
private def box27924_12_gram56_run0 : Option (Grid 12) := box27924_12_gram56_run0Rows.map Grid.ofRows
private theorem box27924_12_gram56_run0_eq : (box27924_12_gram55_left.bind (run row27924Orientation.signs 10 0xa174a791a174a791a18484719173817354713271)) = box27924_12_gram56_run0 := by decide +kernel

private theorem box27924_12_gram56_run : box27924_12_gram55_left.bind (run row27924Orientation.signs 10 0xa174a791a174a791a18484719173817354713271) = box27924_12_gram56_run0 :=
  box27924_12_gram56_run0_eq

private def box27924_12_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram56_run0 0 0 3 7 (73255946570928) false).map Grid.toRows)
private def box27924_12_gram56_left : Option (Grid 12) := box27924_12_gram56_leftRows.map Grid.ofRows
private theorem box27924_12_gram56_left_eq : splitChild? row27924Orientation.signs box27924_12_gram56_run0 0 0 3 7 (73255946570928) false = box27924_12_gram56_left := by decide +kernel

private def box27924_12_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram56_run0 0 0 3 7 (73255946570928) true).map Grid.toRows)
private def box27924_12_gram56_right : Option (Grid 12) := box27924_12_gram56_rightRows.map Grid.ofRows
private theorem box27924_12_gram56_right_eq : splitChild? row27924Orientation.signs box27924_12_gram56_run0 0 0 3 7 (73255946570928) true = box27924_12_gram56_right := by decide +kernel

private def box27924_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram56_left.bind (run row27924Orientation.signs 32 0x521021a9a2b6ba84a174b873b273927391735073ba53b753a891a791a2818471534132702130b397b475a574a174978391738173b753a791a391537143717031))).map Grid.toRows)
private def box27924_12_gram57_run0 : Option (Grid 12) := box27924_12_gram57_run0Rows.map Grid.ofRows
private theorem box27924_12_gram57_run0_eq : (box27924_12_gram56_left.bind (run row27924Orientation.signs 32 0x521021a9a2b6ba84a174b873b273927391735073ba53b753a891a791a2818471534132702130b397b475a574a174978391738173b753a791a391537143717031)) = box27924_12_gram57_run0 := by decide +kernel

private theorem box27924_12_gram57_run : box27924_12_gram56_left.bind (run row27924Orientation.signs 32 0x521021a9a2b6ba84a174b873b273927391735073ba53b753a891a791a2818471534132702130b397b475a574a174978391738173b753a791a391537143717031) = box27924_12_gram57_run0 :=
  box27924_12_gram57_run0_eq

def box27924_12_gram57 : Tree 12 := .close 32 0x521021a9a2b6ba84a174b873b273927391735073ba53b753a891a791a2818471534132702130b397b475a574a174978391738173b753a791a391537143717031
private theorem box27924_12_gram57_checked : box27924_12_gram57.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram56_left = true :=
  Tree.checkToFrom_close_eq box27924_12_gram57_run (by decide +kernel)

private def box27924_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram56_right.bind (run row27924Orientation.signs 32 0x321021a932b7a2b6b2a692a5a574a174ba53ba62a352a791a781a2812130a2b6b2a6a395ba84a184a574a174b8739573b273927382739173ba53b753a791a391a781a2818471534132702130b397b475a574978391738173b7535371437132717031))).map Grid.toRows)
private def box27924_12_gram58_run0 : Option (Grid 12) := box27924_12_gram58_run0Rows.map Grid.ofRows
private theorem box27924_12_gram58_run0_eq : (box27924_12_gram56_right.bind (run row27924Orientation.signs 32 0x321021a932b7a2b6b2a692a5a574a174ba53ba62a352a791a781a2812130a2b6b2a6a395ba84a184a574a174b8739573b273927382739173ba53b753a791a391a781a2818471534132702130b397b475a574978391738173b7535371437132717031)) = box27924_12_gram58_run0 := by decide +kernel

private def box27924_12_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram58_run0.bind (run row27924Orientation.signs 17 0x321021a932b7a2b6b2a692a5a574a174ba53ba62a352a791a781a2812130a2b6b2a6))).map Grid.toRows)
private def box27924_12_gram58_run32 : Option (Grid 12) := box27924_12_gram58_run32Rows.map Grid.ofRows
private theorem box27924_12_gram58_run32_eq : (box27924_12_gram58_run0.bind (run row27924Orientation.signs 17 0x321021a932b7a2b6b2a692a5a574a174ba53ba62a352a791a781a2812130a2b6b2a6)) = box27924_12_gram58_run32 := by decide +kernel

private theorem box27924_12_gram58_run : box27924_12_gram56_right.bind (run row27924Orientation.signs 49 0x321021a932b7a2b6b2a692a5a574a174ba53ba62a352a791a781a2812130a2b6b2a6a395ba84a184a574a174b8739573b273927382739173ba53b753a791a391a781a2818471534132702130b397b475a574978391738173b7535371437132717031) = box27924_12_gram58_run32 :=
  run_from_eq row27924Orientation.signs 32 17 0x321021a932b7a2b6b2a692a5a574a174ba53ba62a352a791a781a2812130a2b6b2a6a395ba84a184a574a174b8739573b273927382739173ba53b753a791a391a781a2818471534132702130b397b475a574978391738173b7535371437132717031 box27924_12_gram58_run0_eq (box27924_12_gram58_run32_eq)

def box27924_12_gram58 : Tree 12 := .close 49 0x321021a932b7a2b6b2a692a5a574a174ba53ba62a352a791a781a2812130a2b6b2a6a395ba84a184a574a174b8739573b273927382739173ba53b753a791a391a781a2818471534132702130b397b475a574978391738173b7535371437132717031
private theorem box27924_12_gram58_checked : box27924_12_gram58.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram56_right = true :=
  Tree.checkToFrom_close_eq box27924_12_gram58_run (by decide +kernel)

def box27924_12_gram56 : Tree 12 := .split 10 0xa174a791a174a791a18484719173817354713271 3 7 (73255946570928) box27924_12_gram57 box27924_12_gram58
private theorem box27924_12_gram56_checked : box27924_12_gram56.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram55_left = true :=
  Tree.checkToFrom_split_eq box27924_12_gram56_run box27924_12_gram56_left_eq box27924_12_gram56_right_eq box27924_12_gram57_checked box27924_12_gram58_checked

private def box27924_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram55_right.bind (run row27924Orientation.signs 15 0xa174a791a174a791a174a791a784a1848471534191738173547143717031))).map Grid.toRows)
private def box27924_12_gram59_run0 : Option (Grid 12) := box27924_12_gram59_run0Rows.map Grid.ofRows
private theorem box27924_12_gram59_run0_eq : (box27924_12_gram55_right.bind (run row27924Orientation.signs 15 0xa174a791a174a791a174a791a784a1848471534191738173547143717031)) = box27924_12_gram59_run0 := by decide +kernel

private theorem box27924_12_gram59_run : box27924_12_gram55_right.bind (run row27924Orientation.signs 15 0xa174a791a174a791a174a791a784a1848471534191738173547143717031) = box27924_12_gram59_run0 :=
  box27924_12_gram59_run0_eq

private def box27924_12_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram59_run0 0 0 3 7 (73255946570928) false).map Grid.toRows)
private def box27924_12_gram59_left : Option (Grid 12) := box27924_12_gram59_leftRows.map Grid.ofRows
private theorem box27924_12_gram59_left_eq : splitChild? row27924Orientation.signs box27924_12_gram59_run0 0 0 3 7 (73255946570928) false = box27924_12_gram59_left := by decide +kernel

private def box27924_12_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram59_run0 0 0 3 7 (73255946570928) true).map Grid.toRows)
private def box27924_12_gram59_right : Option (Grid 12) := box27924_12_gram59_rightRows.map Grid.ofRows
private theorem box27924_12_gram59_right_eq : splitChild? row27924Orientation.signs box27924_12_gram59_run0 0 0 3 7 (73255946570928) true = box27924_12_gram59_right := by decide +kernel

private def box27924_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram59_left.bind (run row27924Orientation.signs 32 0x821021a9a2b692b6b2a696a5a295a574a1749573b273927352739173ba53b753a352a791a391a281534121803270a574a17497838273527391738073a791437170313270))).map Grid.toRows)
private def box27924_12_gram60_run0 : Option (Grid 12) := box27924_12_gram60_run0Rows.map Grid.ofRows
private theorem box27924_12_gram60_run0_eq : (box27924_12_gram59_left.bind (run row27924Orientation.signs 32 0x821021a9a2b692b6b2a696a5a295a574a1749573b273927352739173ba53b753a352a791a391a281534121803270a574a17497838273527391738073a791437170313270)) = box27924_12_gram60_run0 := by decide +kernel

private def box27924_12_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram60_run0.bind (run row27924Orientation.signs 2 0x821021a9))).map Grid.toRows)
private def box27924_12_gram60_run32 : Option (Grid 12) := box27924_12_gram60_run32Rows.map Grid.ofRows
private theorem box27924_12_gram60_run32_eq : (box27924_12_gram60_run0.bind (run row27924Orientation.signs 2 0x821021a9)) = box27924_12_gram60_run32 := by decide +kernel

private theorem box27924_12_gram60_run : box27924_12_gram59_left.bind (run row27924Orientation.signs 34 0x821021a9a2b692b6b2a696a5a295a574a1749573b273927352739173ba53b753a352a791a391a281534121803270a574a17497838273527391738073a791437170313270) = box27924_12_gram60_run32 :=
  run_from_eq row27924Orientation.signs 32 2 0x821021a9a2b692b6b2a696a5a295a574a1749573b273927352739173ba53b753a352a791a391a281534121803270a574a17497838273527391738073a791437170313270 box27924_12_gram60_run0_eq (box27924_12_gram60_run32_eq)

def box27924_12_gram60 : Tree 12 := .close 34 0x821021a9a2b692b6b2a696a5a295a574a1749573b273927352739173ba53b753a352a791a391a281534121803270a574a17497838273527391738073a791437170313270
private theorem box27924_12_gram60_checked : box27924_12_gram60.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram59_left = true :=
  Tree.checkToFrom_close_eq box27924_12_gram60_run (by decide +kernel)

private def box27924_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram59_right.bind (run row27924Orientation.signs 32 0x312021a93297a2b692a5a295a574a1749573b273927352739173ba53b753a352a791a781a28153413270b397a395a574a1749783957382735273917381732173b753a791a37153714371327170313270))).map Grid.toRows)
private def box27924_12_gram61_run0 : Option (Grid 12) := box27924_12_gram61_run0Rows.map Grid.ofRows
private theorem box27924_12_gram61_run0_eq : (box27924_12_gram59_right.bind (run row27924Orientation.signs 32 0x312021a93297a2b692a5a295a574a1749573b273927352739173ba53b753a352a791a781a28153413270b397a395a574a1749783957382735273917381732173b753a791a37153714371327170313270)) = box27924_12_gram61_run0 := by decide +kernel

private def box27924_12_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram61_run0.bind (run row27924Orientation.signs 8 0x312021a93297a2b692a5a295a574a174))).map Grid.toRows)
private def box27924_12_gram61_run32 : Option (Grid 12) := box27924_12_gram61_run32Rows.map Grid.ofRows
private theorem box27924_12_gram61_run32_eq : (box27924_12_gram61_run0.bind (run row27924Orientation.signs 8 0x312021a93297a2b692a5a295a574a174)) = box27924_12_gram61_run32 := by decide +kernel

private theorem box27924_12_gram61_run : box27924_12_gram59_right.bind (run row27924Orientation.signs 40 0x312021a93297a2b692a5a295a574a1749573b273927352739173ba53b753a352a791a781a28153413270b397a395a574a1749783957382735273917381732173b753a791a37153714371327170313270) = box27924_12_gram61_run32 :=
  run_from_eq row27924Orientation.signs 32 8 0x312021a93297a2b692a5a295a574a1749573b273927352739173ba53b753a352a791a781a28153413270b397a395a574a1749783957382735273917381732173b753a791a37153714371327170313270 box27924_12_gram61_run0_eq (box27924_12_gram61_run32_eq)

def box27924_12_gram61 : Tree 12 := .close 40 0x312021a93297a2b692a5a295a574a1749573b273927352739173ba53b753a352a791a781a28153413270b397a395a574a1749783957382735273917381732173b753a791a37153714371327170313270
private theorem box27924_12_gram61_checked : box27924_12_gram61.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram59_right = true :=
  Tree.checkToFrom_close_eq box27924_12_gram61_run (by decide +kernel)

def box27924_12_gram59 : Tree 12 := .split 15 0xa174a791a174a791a174a791a784a1848471534191738173547143717031 3 7 (73255946570928) box27924_12_gram60 box27924_12_gram61
private theorem box27924_12_gram59_checked : box27924_12_gram59.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram55_right = true :=
  Tree.checkToFrom_split_eq box27924_12_gram59_run box27924_12_gram59_left_eq box27924_12_gram59_right_eq box27924_12_gram60_checked box27924_12_gram61_checked

def box27924_12_gram55 : Tree 12 := .split 5 0x92874375978382735371 1 7 (-80561953244260) box27924_12_gram56 box27924_12_gram59
private theorem box27924_12_gram55_checked : box27924_12_gram55.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram54_left = true :=
  Tree.checkToFrom_split_eq box27924_12_gram55_run box27924_12_gram55_left_eq box27924_12_gram55_right_eq box27924_12_gram56_checked box27924_12_gram59_checked

private def box27924_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram54_right.bind (run row27924Orientation.signs 13 0x435032105021213032102130321085972130b793978392833271))).map Grid.toRows)
private def box27924_12_gram62_run0 : Option (Grid 12) := box27924_12_gram62_run0Rows.map Grid.ofRows
private theorem box27924_12_gram62_run0_eq : (box27924_12_gram54_right.bind (run row27924Orientation.signs 13 0x435032105021213032102130321085972130b793978392833271)) = box27924_12_gram62_run0 := by decide +kernel

private theorem box27924_12_gram62_run : box27924_12_gram54_right.bind (run row27924Orientation.signs 13 0x435032105021213032102130321085972130b793978392833271) = box27924_12_gram62_run0 :=
  box27924_12_gram62_run0_eq

private def box27924_12_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram62_run0 0 0 1 7 (-80561953244260) false).map Grid.toRows)
private def box27924_12_gram62_left : Option (Grid 12) := box27924_12_gram62_leftRows.map Grid.ofRows
private theorem box27924_12_gram62_left_eq : splitChild? row27924Orientation.signs box27924_12_gram62_run0 0 0 1 7 (-80561953244260) false = box27924_12_gram62_left := by decide +kernel

private def box27924_12_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram62_run0 0 0 1 7 (-80561953244260) true).map Grid.toRows)
private def box27924_12_gram62_right : Option (Grid 12) := box27924_12_gram62_rightRows.map Grid.ofRows
private theorem box27924_12_gram62_right_eq : splitChild? row27924Orientation.signs box27924_12_gram62_run0 0 0 1 7 (-80561953244260) true = box27924_12_gram62_right := by decide +kernel

private def box27924_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram62_left.bind (run row27924Orientation.signs 32 0x321052712130321021303210b2a6ba9021303210a084a5748073a062a781a281403121303210a784a184847143714350213082738173b0735471827132717031))).map Grid.toRows)
private def box27924_12_gram63_run0 : Option (Grid 12) := box27924_12_gram63_run0Rows.map Grid.ofRows
private theorem box27924_12_gram63_run0_eq : (box27924_12_gram62_left.bind (run row27924Orientation.signs 32 0x321052712130321021303210b2a6ba9021303210a084a5748073a062a781a281403121303210a784a184847143714350213082738173b0735471827132717031)) = box27924_12_gram63_run0 := by decide +kernel

private theorem box27924_12_gram63_run : box27924_12_gram62_left.bind (run row27924Orientation.signs 32 0x321052712130321021303210b2a6ba9021303210a084a5748073a062a781a281403121303210a784a184847143714350213082738173b0735471827132717031) = box27924_12_gram63_run0 :=
  box27924_12_gram63_run0_eq

private def box27924_12_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram63_run0 0 0 3 7 (91923060605516) false).map Grid.toRows)
private def box27924_12_gram63_left : Option (Grid 12) := box27924_12_gram63_leftRows.map Grid.ofRows
private theorem box27924_12_gram63_left_eq : splitChild? row27924Orientation.signs box27924_12_gram63_run0 0 0 3 7 (91923060605516) false = box27924_12_gram63_left := by decide +kernel

private def box27924_12_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram63_run0 0 0 3 7 (91923060605516) true).map Grid.toRows)
private def box27924_12_gram63_right : Option (Grid 12) := box27924_12_gram63_rightRows.map Grid.ofRows
private theorem box27924_12_gram63_right_eq : splitChild? row27924Orientation.signs box27924_12_gram63_run0 0 0 3 7 (91923060605516) true = box27924_12_gram63_right := by decide +kernel

private def box27924_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram63_left.bind (run row27924Orientation.signs 32 0xb2a5a295ba74a574a5b3b4a3a793ba43a372ba6292a1a791a281a721b397a2b6b2a6a395b475ba84a184a574a174b873957392739173b753ba62a791a781a2818471b397b475a1849783827391738173b753b25353714371))).map Grid.toRows)
private def box27924_12_gram64_run0 : Option (Grid 12) := box27924_12_gram64_run0Rows.map Grid.ofRows
private theorem box27924_12_gram64_run0_eq : (box27924_12_gram63_left.bind (run row27924Orientation.signs 32 0xb2a5a295ba74a574a5b3b4a3a793ba43a372ba6292a1a791a281a721b397a2b6b2a6a395b475ba84a184a574a174b873957392739173b753ba62a791a781a2818471b397b475a1849783827391738173b753b25353714371)) = box27924_12_gram64_run0 := by decide +kernel

private def box27924_12_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram64_run0.bind (run row27924Orientation.signs 12 0xb2a5a295ba74a574a5b3b4a3a793ba43a372ba6292a1a791))).map Grid.toRows)
private def box27924_12_gram64_run32 : Option (Grid 12) := box27924_12_gram64_run32Rows.map Grid.ofRows
private theorem box27924_12_gram64_run32_eq : (box27924_12_gram64_run0.bind (run row27924Orientation.signs 12 0xb2a5a295ba74a574a5b3b4a3a793ba43a372ba6292a1a791)) = box27924_12_gram64_run32 := by decide +kernel

private theorem box27924_12_gram64_run : box27924_12_gram63_left.bind (run row27924Orientation.signs 44 0xb2a5a295ba74a574a5b3b4a3a793ba43a372ba6292a1a791a281a721b397a2b6b2a6a395b475ba84a184a574a174b873957392739173b753ba62a791a781a2818471b397b475a1849783827391738173b753b25353714371) = box27924_12_gram64_run32 :=
  run_from_eq row27924Orientation.signs 32 12 0xb2a5a295ba74a574a5b3b4a3a793ba43a372ba6292a1a791a281a721b397a2b6b2a6a395b475ba84a184a574a174b873957392739173b753ba62a791a781a2818471b397b475a1849783827391738173b753b25353714371 box27924_12_gram64_run0_eq (box27924_12_gram64_run32_eq)

def box27924_12_gram64 : Tree 12 := .close 44 0xb2a5a295ba74a574a5b3b4a3a793ba43a372ba6292a1a791a281a721b397a2b6b2a6a395b475ba84a184a574a174b873957392739173b753ba62a791a781a2818471b397b475a1849783827391738173b753b25353714371
private theorem box27924_12_gram64_checked : box27924_12_gram64.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram63_left = true :=
  Tree.checkToFrom_close_eq box27924_12_gram64_run (by decide +kernel)

private def box27924_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram63_right.bind (run row27924Orientation.signs 22 0xa2b6b273b753ba43a2812130b397a395b475a584a184b79397839573857382738173b753a371537143713271))).map Grid.toRows)
private def box27924_12_gram65_run0 : Option (Grid 12) := box27924_12_gram65_run0Rows.map Grid.ofRows
private theorem box27924_12_gram65_run0_eq : (box27924_12_gram63_right.bind (run row27924Orientation.signs 22 0xa2b6b273b753ba43a2812130b397a395b475a584a184b79397839573857382738173b753a371537143713271)) = box27924_12_gram65_run0 := by decide +kernel

private theorem box27924_12_gram65_run : box27924_12_gram63_right.bind (run row27924Orientation.signs 22 0xa2b6b273b753ba43a2812130b397a395b475a584a184b79397839573857382738173b753a371537143713271) = box27924_12_gram65_run0 :=
  box27924_12_gram65_run0_eq

def box27924_12_gram65 : Tree 12 := .close 22 0xa2b6b273b753ba43a2812130b397a395b475a584a184b79397839573857382738173b753a371537143713271
private theorem box27924_12_gram65_checked : box27924_12_gram65.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram63_right = true :=
  Tree.checkToFrom_close_eq box27924_12_gram65_run (by decide +kernel)

def box27924_12_gram63 : Tree 12 := .split 32 0x321052712130321021303210b2a6ba9021303210a084a5748073a062a781a281403121303210a784a184847143714350213082738173b0735471827132717031 3 7 (91923060605516) box27924_12_gram64 box27924_12_gram65
private theorem box27924_12_gram63_checked : box27924_12_gram63.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram62_left = true :=
  Tree.checkToFrom_split_eq box27924_12_gram63_run box27924_12_gram63_left_eq box27924_12_gram63_right_eq box27924_12_gram64_checked box27924_12_gram65_checked

private def box27924_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram62_right.bind (run row27924Orientation.signs 13 0xb397a574b753a791b397a784a184b75384719173817354715371))).map Grid.toRows)
private def box27924_12_gram66_run0 : Option (Grid 12) := box27924_12_gram66_run0Rows.map Grid.ofRows
private theorem box27924_12_gram66_run0_eq : (box27924_12_gram62_right.bind (run row27924Orientation.signs 13 0xb397a574b753a791b397a784a184b75384719173817354715371)) = box27924_12_gram66_run0 := by decide +kernel

private theorem box27924_12_gram66_run : box27924_12_gram62_right.bind (run row27924Orientation.signs 13 0xb397a574b753a791b397a784a184b75384719173817354715371) = box27924_12_gram66_run0 :=
  box27924_12_gram66_run0_eq

private def box27924_12_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram66_run0 0 0 3 7 (91923060605516) false).map Grid.toRows)
private def box27924_12_gram66_left : Option (Grid 12) := box27924_12_gram66_leftRows.map Grid.ofRows
private theorem box27924_12_gram66_left_eq : splitChild? row27924Orientation.signs box27924_12_gram66_run0 0 0 3 7 (91923060605516) false = box27924_12_gram66_left := by decide +kernel

private def box27924_12_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram66_run0 0 0 3 7 (91923060605516) true).map Grid.toRows)
private def box27924_12_gram66_right : Option (Grid 12) := box27924_12_gram66_rightRows.map Grid.ofRows
private theorem box27924_12_gram66_right_eq : splitChild? row27924Orientation.signs box27924_12_gram66_run0 0 0 3 7 (91923060605516) true = box27924_12_gram66_right := by decide +kernel

private def box27924_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram66_left.bind (run row27924Orientation.signs 32 0x21a9a2b692a5a574a174b273ba53a352a791a7812130b3975297329792a5a395a574a174957392739173b753a791a781a2813270b397a184978382739173817353717031))).map Grid.toRows)
private def box27924_12_gram67_run0 : Option (Grid 12) := box27924_12_gram67_run0Rows.map Grid.ofRows
private theorem box27924_12_gram67_run0_eq : (box27924_12_gram66_left.bind (run row27924Orientation.signs 32 0x21a9a2b692a5a574a174b273ba53a352a791a7812130b3975297329792a5a395a574a174957392739173b753a791a781a2813270b397a184978382739173817353717031)) = box27924_12_gram67_run0 := by decide +kernel

private def box27924_12_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram67_run0.bind (run row27924Orientation.signs 2 0x21a9a2b6))).map Grid.toRows)
private def box27924_12_gram67_run32 : Option (Grid 12) := box27924_12_gram67_run32Rows.map Grid.ofRows
private theorem box27924_12_gram67_run32_eq : (box27924_12_gram67_run0.bind (run row27924Orientation.signs 2 0x21a9a2b6)) = box27924_12_gram67_run32 := by decide +kernel

private theorem box27924_12_gram67_run : box27924_12_gram66_left.bind (run row27924Orientation.signs 34 0x21a9a2b692a5a574a174b273ba53a352a791a7812130b3975297329792a5a395a574a174957392739173b753a791a781a2813270b397a184978382739173817353717031) = box27924_12_gram67_run32 :=
  run_from_eq row27924Orientation.signs 32 2 0x21a9a2b692a5a574a174b273ba53a352a791a7812130b3975297329792a5a395a574a174957392739173b753a791a781a2813270b397a184978382739173817353717031 box27924_12_gram67_run0_eq (box27924_12_gram67_run32_eq)

def box27924_12_gram67 : Tree 12 := .close 34 0x21a9a2b692a5a574a174b273ba53a352a791a7812130b3975297329792a5a395a574a174957392739173b753a791a781a2813270b397a184978382739173817353717031
private theorem box27924_12_gram67_checked : box27924_12_gram67.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram66_left = true :=
  Tree.checkToFrom_close_eq box27924_12_gram67_run (by decide +kernel)

private def box27924_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram66_right.bind (run row27924Orientation.signs 24 0x52a9a2b6a5749573b2739273b753ba43a791a281b397a395b475a184b79397839573827391738173b753537143713271))).map Grid.toRows)
private def box27924_12_gram68_run0 : Option (Grid 12) := box27924_12_gram68_run0Rows.map Grid.ofRows
private theorem box27924_12_gram68_run0_eq : (box27924_12_gram66_right.bind (run row27924Orientation.signs 24 0x52a9a2b6a5749573b2739273b753ba43a791a281b397a395b475a184b79397839573827391738173b753537143713271)) = box27924_12_gram68_run0 := by decide +kernel

private theorem box27924_12_gram68_run : box27924_12_gram66_right.bind (run row27924Orientation.signs 24 0x52a9a2b6a5749573b2739273b753ba43a791a281b397a395b475a184b79397839573827391738173b753537143713271) = box27924_12_gram68_run0 :=
  box27924_12_gram68_run0_eq

def box27924_12_gram68 : Tree 12 := .close 24 0x52a9a2b6a5749573b2739273b753ba43a791a281b397a395b475a184b79397839573827391738173b753537143713271
private theorem box27924_12_gram68_checked : box27924_12_gram68.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram66_right = true :=
  Tree.checkToFrom_close_eq box27924_12_gram68_run (by decide +kernel)

def box27924_12_gram66 : Tree 12 := .split 13 0xb397a574b753a791b397a784a184b75384719173817354715371 3 7 (91923060605516) box27924_12_gram67 box27924_12_gram68
private theorem box27924_12_gram66_checked : box27924_12_gram66.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram62_right = true :=
  Tree.checkToFrom_split_eq box27924_12_gram66_run box27924_12_gram66_left_eq box27924_12_gram66_right_eq box27924_12_gram67_checked box27924_12_gram68_checked

def box27924_12_gram62 : Tree 12 := .split 13 0x435032105021213032102130321085972130b793978392833271 1 7 (-80561953244260) box27924_12_gram63 box27924_12_gram66
private theorem box27924_12_gram62_checked : box27924_12_gram62.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram54_right = true :=
  Tree.checkToFrom_split_eq box27924_12_gram62_run box27924_12_gram62_left_eq box27924_12_gram62_right_eq box27924_12_gram63_checked box27924_12_gram66_checked

def box27924_12_gram54 : Tree 12 := .split 1 0x5471 3 7 (82589503588222) box27924_12_gram55 box27924_12_gram62
private theorem box27924_12_gram54_checked : box27924_12_gram54.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram46_right = true :=
  Tree.checkToFrom_split_eq box27924_12_gram54_run box27924_12_gram54_left_eq box27924_12_gram54_right_eq box27924_12_gram55_checked box27924_12_gram62_checked

def box27924_12_gram46 : Tree 12 := .split 2 0xb8979783 1 7 (-91356711596220) box27924_12_gram47 box27924_12_gram54
theorem box27924_12_gram46_checked : box27924_12_gram46.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram16_right = true :=
  Tree.checkToFrom_split_eq box27924_12_gram46_run box27924_12_gram46_left_eq box27924_12_gram46_right_eq box27924_12_gram47_checked box27924_12_gram54_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
