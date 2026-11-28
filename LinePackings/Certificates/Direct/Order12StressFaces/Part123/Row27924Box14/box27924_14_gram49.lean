module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box14.Bounds

/-! # Gram checks for row 27924 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27924_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram48_left.bind (run row27924Orientation.signs 18 0x915232109283213032108273502121303210213032102130321021303210547182713271))).map Grid.toRows)
private def box27924_14_gram49_run0 : Option (Grid 12) := box27924_14_gram49_run0Rows.map Grid.ofRows
private theorem box27924_14_gram49_run0_eq : (box27924_14_gram48_left.bind (run row27924Orientation.signs 18 0x915232109283213032108273502121303210213032102130321021303210547182713271)) = box27924_14_gram49_run0 := by decide +kernel

private theorem box27924_14_gram49_run : box27924_14_gram48_left.bind (run row27924Orientation.signs 18 0x915232109283213032108273502121303210213032102130321021303210547182713271) = box27924_14_gram49_run0 :=
  box27924_14_gram49_run0_eq

private def box27924_14_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram49_run0 0 0 3 7 (83903200460906) false).map Grid.toRows)
private def box27924_14_gram49_left : Option (Grid 12) := box27924_14_gram49_leftRows.map Grid.ofRows
private theorem box27924_14_gram49_left_eq : splitChild? row27924Orientation.signs box27924_14_gram49_run0 0 0 3 7 (83903200460906) false = box27924_14_gram49_left := by decide +kernel

private def box27924_14_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram49_run0 0 0 3 7 (83903200460906) true).map Grid.toRows)
private def box27924_14_gram49_right : Option (Grid 12) := box27924_14_gram49_rightRows.map Grid.ofRows
private theorem box27924_14_gram49_right_eq : splitChild? row27924Orientation.signs box27924_14_gram49_run0 0 0 3 7 (83903200460906) true = box27924_14_gram49_right := by decide +kernel

private def box27924_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram49_left.bind (run row27924Orientation.signs 9 0x81939173435076b9b897859797838273b753))).map Grid.toRows)
private def box27924_14_gram50_run0 : Option (Grid 12) := box27924_14_gram50_run0Rows.map Grid.ofRows
private theorem box27924_14_gram50_run0_eq : (box27924_14_gram49_left.bind (run row27924Orientation.signs 9 0x81939173435076b9b897859797838273b753)) = box27924_14_gram50_run0 := by decide +kernel

private theorem box27924_14_gram50_run : box27924_14_gram49_left.bind (run row27924Orientation.signs 9 0x81939173435076b9b897859797838273b753) = box27924_14_gram50_run0 :=
  box27924_14_gram50_run0_eq

private def box27924_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram50_run0 0 0 1 7 (-102218815325383) false).map Grid.toRows)
private def box27924_14_gram50_left : Option (Grid 12) := box27924_14_gram50_leftRows.map Grid.ofRows
private theorem box27924_14_gram50_left_eq : splitChild? row27924Orientation.signs box27924_14_gram50_run0 0 0 1 7 (-102218815325383) false = box27924_14_gram50_left := by decide +kernel

private def box27924_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram50_run0 0 0 1 7 (-102218815325383) true).map Grid.toRows)
private def box27924_14_gram50_right : Option (Grid 12) := box27924_14_gram50_rightRows.map Grid.ofRows
private theorem box27924_14_gram50_right_eq : splitChild? row27924Orientation.signs box27924_14_gram50_run0 0 0 1 7 (-102218815325383) true = box27924_14_gram50_right := by decide +kernel

private def box27924_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram50_left.bind (run row27924Orientation.signs 32 0x65b36543635264a863a5a395a365a584a57465b364a2a5626352a28184714251854186215321a7402130321061a85287a2b6a17465b3957385738273b25361528132854186215321ba90a790a3902130632032105287a784a08465b385736173b0739073b753a06263526152605265327032a2818571847152715341403143502130632032105097a184819395738273917321739073807386726052703250325471537143718271527132717031))).map Grid.toRows)
private def box27924_14_gram51_run0 : Option (Grid 12) := box27924_14_gram51_run0Rows.map Grid.ofRows
private theorem box27924_14_gram51_run0_eq : (box27924_14_gram50_left.bind (run row27924Orientation.signs 32 0x65b36543635264a863a5a395a365a584a57465b364a2a5626352a28184714251854186215321a7402130321061a85287a2b6a17465b3957385738273b25361528132854186215321ba90a790a3902130632032105287a784a08465b385736173b0739073b753a06263526152605265327032a2818571847152715341403143502130632032105097a184819395738273917321739073807386726052703250325471537143718271527132717031)) = box27924_14_gram51_run0 := by decide +kernel

private def box27924_14_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram51_run0.bind (run row27924Orientation.signs 32 0x65b36543635264a863a5a395a365a584a57465b364a2a5626352a28184714251854186215321a7402130321061a85287a2b6a17465b3957385738273b25361528132854186215321ba90a790a3902130632032105287a784a08465b385736173b0739073b753a062635261526052))).map Grid.toRows)
private def box27924_14_gram51_run32 : Option (Grid 12) := box27924_14_gram51_run32Rows.map Grid.ofRows
private theorem box27924_14_gram51_run32_eq : (box27924_14_gram51_run0.bind (run row27924Orientation.signs 32 0x65b36543635264a863a5a395a365a584a57465b364a2a5626352a28184714251854186215321a7402130321061a85287a2b6a17465b3957385738273b25361528132854186215321ba90a790a3902130632032105287a784a08465b385736173b0739073b753a062635261526052)) = box27924_14_gram51_run32 := by decide +kernel

private def box27924_14_gram51_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram51_run32.bind (run row27924Orientation.signs 23 0x65b36543635264a863a5a395a365a584a57465b364a2a5626352a28184714251854186215321a7402130321061a8))).map Grid.toRows)
private def box27924_14_gram51_run64 : Option (Grid 12) := box27924_14_gram51_run64Rows.map Grid.ofRows
private theorem box27924_14_gram51_run64_eq : (box27924_14_gram51_run32.bind (run row27924Orientation.signs 23 0x65b36543635264a863a5a395a365a584a57465b364a2a5626352a28184714251854186215321a7402130321061a8)) = box27924_14_gram51_run64 := by decide +kernel

private theorem box27924_14_gram51_run : box27924_14_gram50_left.bind (run row27924Orientation.signs 87 0x65b36543635264a863a5a395a365a584a57465b364a2a5626352a28184714251854186215321a7402130321061a85287a2b6a17465b3957385738273b25361528132854186215321ba90a790a3902130632032105287a784a08465b385736173b0739073b753a06263526152605265327032a2818571847152715341403143502130632032105097a184819395738273917321739073807386726052703250325471537143718271527132717031) = box27924_14_gram51_run64 :=
  run_from_eq row27924Orientation.signs 32 55 0x65b36543635264a863a5a395a365a584a57465b364a2a5626352a28184714251854186215321a7402130321061a85287a2b6a17465b3957385738273b25361528132854186215321ba90a790a3902130632032105287a784a08465b385736173b0739073b753a06263526152605265327032a2818571847152715341403143502130632032105097a184819395738273917321739073807386726052703250325471537143718271527132717031 box27924_14_gram51_run0_eq (run_from_eq row27924Orientation.signs 32 23 0x65b36543635264a863a5a395a365a584a57465b364a2a5626352a28184714251854186215321a7402130321061a85287a2b6a17465b3957385738273b25361528132854186215321ba90a790a3902130632032105287a784a08465b385736173b0739073b753a062635261526052 box27924_14_gram51_run32_eq (box27924_14_gram51_run64_eq))

def box27924_14_gram51 : Tree 12 := .close 87 0x65b36543635264a863a5a395a365a584a57465b364a2a5626352a28184714251854186215321a7402130321061a85287a2b6a17465b3957385738273b25361528132854186215321ba90a790a3902130632032105287a784a08465b385736173b0739073b753a06263526152605265327032a2818571847152715341403143502130632032105097a184819395738273917321739073807386726052703250325471537143718271527132717031
private theorem box27924_14_gram51_checked : box27924_14_gram51.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram50_left = true :=
  Tree.checkToFrom_close_eq box27924_14_gram51_run (by decide +kernel)

private def box27924_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram50_right.bind (run row27924Orientation.signs 16 0xb2a6a281ba90a184a084b073b75384715341a041403181738073547143717031))).map Grid.toRows)
private def box27924_14_gram52_run0 : Option (Grid 12) := box27924_14_gram52_run0Rows.map Grid.ofRows
private theorem box27924_14_gram52_run0_eq : (box27924_14_gram50_right.bind (run row27924Orientation.signs 16 0xb2a6a281ba90a184a084b073b75384715341a041403181738073547143717031)) = box27924_14_gram52_run0 := by decide +kernel

private theorem box27924_14_gram52_run : box27924_14_gram50_right.bind (run row27924Orientation.signs 16 0xb2a6a281ba90a184a084b073b75384715341a041403181738073547143717031) = box27924_14_gram52_run0 :=
  box27924_14_gram52_run0_eq

private def box27924_14_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram52_run0 0 0 3 7 (74715727427206) false).map Grid.toRows)
private def box27924_14_gram52_left : Option (Grid 12) := box27924_14_gram52_leftRows.map Grid.ofRows
private theorem box27924_14_gram52_left_eq : splitChild? row27924Orientation.signs box27924_14_gram52_run0 0 0 3 7 (74715727427206) false = box27924_14_gram52_left := by decide +kernel

private def box27924_14_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram52_run0 0 0 3 7 (74715727427206) true).map Grid.toRows)
private def box27924_14_gram52_right : Option (Grid 12) := box27924_14_gram52_rightRows.map Grid.ofRows
private theorem box27924_14_gram52_right_eq : splitChild? row27924Orientation.signs box27924_14_gram52_run0 0 0 3 7 (74715727427206) true = box27924_14_gram52_right := by decide +kernel

private def box27924_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram52_left.bind (run row27924Orientation.signs 32 0xa3b5b3a5a395a574a793ba53a543a592a372ba6292a1a791a391a281a7215287a2b6b2a6ba84a784a184a574a174b8739573857392739173b753b253ba62a791a28184715341ba90b0975287b475a18497838573b2738273917381739073b753537143717031))).map Grid.toRows)
private def box27924_14_gram53_run0 : Option (Grid 12) := box27924_14_gram53_run0Rows.map Grid.ofRows
private theorem box27924_14_gram53_run0_eq : (box27924_14_gram52_left.bind (run row27924Orientation.signs 32 0xa3b5b3a5a395a574a793ba53a543a592a372ba6292a1a791a391a281a7215287a2b6b2a6ba84a784a184a574a174b8739573857392739173b753b253ba62a791a28184715341ba90b0975287b475a18497838573b2738273917381739073b753537143717031)) = box27924_14_gram53_run0 := by decide +kernel

private def box27924_14_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram53_run0.bind (run row27924Orientation.signs 19 0xa3b5b3a5a395a574a793ba53a543a592a372ba6292a1a791a391a281a7215287a2b6b2a6ba84))).map Grid.toRows)
private def box27924_14_gram53_run32 : Option (Grid 12) := box27924_14_gram53_run32Rows.map Grid.ofRows
private theorem box27924_14_gram53_run32_eq : (box27924_14_gram53_run0.bind (run row27924Orientation.signs 19 0xa3b5b3a5a395a574a793ba53a543a592a372ba6292a1a791a391a281a7215287a2b6b2a6ba84)) = box27924_14_gram53_run32 := by decide +kernel

private theorem box27924_14_gram53_run : box27924_14_gram52_left.bind (run row27924Orientation.signs 51 0xa3b5b3a5a395a574a793ba53a543a592a372ba6292a1a791a391a281a7215287a2b6b2a6ba84a784a184a574a174b8739573857392739173b753b253ba62a791a28184715341ba90b0975287b475a18497838573b2738273917381739073b753537143717031) = box27924_14_gram53_run32 :=
  run_from_eq row27924Orientation.signs 32 19 0xa3b5b3a5a395a574a793ba53a543a592a372ba6292a1a791a391a281a7215287a2b6b2a6ba84a784a184a574a174b8739573857392739173b753b253ba62a791a28184715341ba90b0975287b475a18497838573b2738273917381739073b753537143717031 box27924_14_gram53_run0_eq (box27924_14_gram53_run32_eq)

def box27924_14_gram53 : Tree 12 := .close 51 0xa3b5b3a5a395a574a793ba53a543a592a372ba6292a1a791a391a281a7215287a2b6b2a6ba84a784a184a574a174b8739573857392739173b753b253ba62a791a28184715341ba90b0975287b475a18497838573b2738273917381739073b753537143717031
private theorem box27924_14_gram53_checked : box27924_14_gram53.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram52_left = true :=
  Tree.checkToFrom_close_eq box27924_14_gram53_run (by decide +kernel)

private def box27924_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram52_right.bind (run row27924Orientation.signs 32 0x21a9a2b6a17492839273b253ba43a352a790a590213032105287a395b475a584a184a084a574957385739173b753a0626052a781a2818471534140315021a3902130b397978382738173907380735073b753437132717031))).map Grid.toRows)
private def box27924_14_gram54_run0 : Option (Grid 12) := box27924_14_gram54_run0Rows.map Grid.ofRows
private theorem box27924_14_gram54_run0_eq : (box27924_14_gram52_right.bind (run row27924Orientation.signs 32 0x21a9a2b6a17492839273b253ba43a352a790a590213032105287a395b475a584a184a084a574957385739173b753a0626052a781a2818471534140315021a3902130b397978382738173907380735073b753437132717031)) = box27924_14_gram54_run0 := by decide +kernel

private def box27924_14_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram54_run0.bind (run row27924Orientation.signs 12 0x21a9a2b6a17492839273b253ba43a352a790a59021303210))).map Grid.toRows)
private def box27924_14_gram54_run32 : Option (Grid 12) := box27924_14_gram54_run32Rows.map Grid.ofRows
private theorem box27924_14_gram54_run32_eq : (box27924_14_gram54_run0.bind (run row27924Orientation.signs 12 0x21a9a2b6a17492839273b253ba43a352a790a59021303210)) = box27924_14_gram54_run32 := by decide +kernel

private theorem box27924_14_gram54_run : box27924_14_gram52_right.bind (run row27924Orientation.signs 44 0x21a9a2b6a17492839273b253ba43a352a790a590213032105287a395b475a584a184a084a574957385739173b753a0626052a781a2818471534140315021a3902130b397978382738173907380735073b753437132717031) = box27924_14_gram54_run32 :=
  run_from_eq row27924Orientation.signs 32 12 0x21a9a2b6a17492839273b253ba43a352a790a590213032105287a395b475a584a184a084a574957385739173b753a0626052a781a2818471534140315021a3902130b397978382738173907380735073b753437132717031 box27924_14_gram54_run0_eq (box27924_14_gram54_run32_eq)

def box27924_14_gram54 : Tree 12 := .close 44 0x21a9a2b6a17492839273b253ba43a352a790a590213032105287a395b475a584a184a084a574957385739173b753a0626052a781a2818471534140315021a3902130b397978382738173907380735073b753437132717031
private theorem box27924_14_gram54_checked : box27924_14_gram54.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram52_right = true :=
  Tree.checkToFrom_close_eq box27924_14_gram54_run (by decide +kernel)

def box27924_14_gram52 : Tree 12 := .split 16 0xb2a6a281ba90a184a084b073b75384715341a041403181738073547143717031 3 7 (74715727427206) box27924_14_gram53 box27924_14_gram54
private theorem box27924_14_gram52_checked : box27924_14_gram52.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram50_right = true :=
  Tree.checkToFrom_split_eq box27924_14_gram52_run box27924_14_gram52_left_eq box27924_14_gram52_right_eq box27924_14_gram53_checked box27924_14_gram54_checked

def box27924_14_gram50 : Tree 12 := .split 9 0x81939173435076b9b897859797838273b753 1 7 (-102218815325383) box27924_14_gram51 box27924_14_gram52
private theorem box27924_14_gram50_checked : box27924_14_gram50.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram49_left = true :=
  Tree.checkToFrom_split_eq box27924_14_gram50_run box27924_14_gram50_left_eq box27924_14_gram50_right_eq box27924_14_gram51_checked box27924_14_gram52_checked

private def box27924_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram49_right.bind (run row27924Orientation.signs 32 0x42a942a8a2b694759783928395738273b253a2818471547152714271425173215321ba909470213032105287a184a084978385738273b07390738073b753a06260528532813271327032a28170314031732153214350213032105297509797839283957382732173437132717031))).map Grid.toRows)
private def box27924_14_gram55_run0 : Option (Grid 12) := box27924_14_gram55_run0Rows.map Grid.ofRows
private theorem box27924_14_gram55_run0_eq : (box27924_14_gram49_right.bind (run row27924Orientation.signs 32 0x42a942a8a2b694759783928395738273b253a2818471547152714271425173215321ba909470213032105287a184a084978385738273b07390738073b753a06260528532813271327032a28170314031732153214350213032105297509797839283957382732173437132717031)) = box27924_14_gram55_run0 := by decide +kernel

private def box27924_14_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram55_run0.bind (run row27924Orientation.signs 23 0x42a942a8a2b694759783928395738273b253a2818471547152714271425173215321ba909470213032105287a184))).map Grid.toRows)
private def box27924_14_gram55_run32 : Option (Grid 12) := box27924_14_gram55_run32Rows.map Grid.ofRows
private theorem box27924_14_gram55_run32_eq : (box27924_14_gram55_run0.bind (run row27924Orientation.signs 23 0x42a942a8a2b694759783928395738273b253a2818471547152714271425173215321ba909470213032105287a184)) = box27924_14_gram55_run32 := by decide +kernel

private theorem box27924_14_gram55_run : box27924_14_gram49_right.bind (run row27924Orientation.signs 55 0x42a942a8a2b694759783928395738273b253a2818471547152714271425173215321ba909470213032105287a184a084978385738273b07390738073b753a06260528532813271327032a28170314031732153214350213032105297509797839283957382732173437132717031) = box27924_14_gram55_run32 :=
  run_from_eq row27924Orientation.signs 32 23 0x42a942a8a2b694759783928395738273b253a2818471547152714271425173215321ba909470213032105287a184a084978385738273b07390738073b753a06260528532813271327032a28170314031732153214350213032105297509797839283957382732173437132717031 box27924_14_gram55_run0_eq (box27924_14_gram55_run32_eq)

def box27924_14_gram55 : Tree 12 := .close 55 0x42a942a8a2b694759783928395738273b253a2818471547152714271425173215321ba909470213032105287a184a084978385738273b07390738073b753a06260528532813271327032a28170314031732153214350213032105297509797839283957382732173437132717031
private theorem box27924_14_gram55_checked : box27924_14_gram55.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram49_right = true :=
  Tree.checkToFrom_close_eq box27924_14_gram55_run (by decide +kernel)

def box27924_14_gram49 : Tree 12 := .split 18 0x915232109283213032108273502121303210213032102130321021303210547182713271 3 7 (83903200460906) box27924_14_gram50 box27924_14_gram55
theorem box27924_14_gram49_checked : box27924_14_gram49.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram48_left = true :=
  Tree.checkToFrom_split_eq box27924_14_gram49_run box27924_14_gram49_left_eq box27924_14_gram49_right_eq box27924_14_gram50_checked box27924_14_gram55_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
