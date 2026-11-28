module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box15.Bounds

/-! # Gram checks for row 29424 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29424_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram49_left.bind (run row29424Orientation.signs 3 0x847287608130))).map Grid.toRows)
private def box29424_15_gram50_run0 : Option (Grid 12) := box29424_15_gram50_run0Rows.map Grid.ofRows
private theorem box29424_15_gram50_run0_eq : (box29424_15_gram49_left.bind (run row29424Orientation.signs 3 0x847287608130)) = box29424_15_gram50_run0 := by decide +kernel

private theorem box29424_15_gram50_run : box29424_15_gram49_left.bind (run row29424Orientation.signs 3 0x847287608130) = box29424_15_gram50_run0 :=
  box29424_15_gram50_run0_eq

private def box29424_15_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram50_run0 0 0 2 4 (-118688066641648) false).map Grid.toRows)
private def box29424_15_gram50_left : Option (Grid 12) := box29424_15_gram50_leftRows.map Grid.ofRows
private theorem box29424_15_gram50_left_eq : splitChild? row29424Orientation.signs box29424_15_gram50_run0 0 0 2 4 (-118688066641648) false = box29424_15_gram50_left := by decide +kernel

private def box29424_15_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram50_run0 0 0 2 4 (-118688066641648) true).map Grid.toRows)
private def box29424_15_gram50_right : Option (Grid 12) := box29424_15_gram50_rightRows.map Grid.ofRows
private theorem box29424_15_gram50_right_eq : splitChild? row29424Orientation.signs box29424_15_gram50_run0 0 0 2 4 (-118688066641648) true = box29424_15_gram50_right := by decide +kernel

private def box29424_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram50_left.bind (run row29424Orientation.signs 32 0xa098a08690439782913294819281a670a098a086904391329032948192816321a6706340617421749083a682a0726072913292818340734081407140a287a684a082708286728472874287647642604283213240814021408420))).map Grid.toRows)
private def box29424_15_gram51_run0 : Option (Grid 12) := box29424_15_gram51_run0Rows.map Grid.ofRows
private theorem box29424_15_gram51_run0_eq : (box29424_15_gram50_left.bind (run row29424Orientation.signs 32 0xa098a08690439782913294819281a670a098a086904391329032948192816321a6706340617421749083a682a0726072913292818340734081407140a287a684a082708286728472874287647642604283213240814021408420)) = box29424_15_gram51_run0 := by decide +kernel

private def box29424_15_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram51_run0.bind (run row29424Orientation.signs 13 0xa098a08690439782913294819281a670a098a086904391329032))).map Grid.toRows)
private def box29424_15_gram51_run32 : Option (Grid 12) := box29424_15_gram51_run32Rows.map Grid.ofRows
private theorem box29424_15_gram51_run32_eq : (box29424_15_gram51_run0.bind (run row29424Orientation.signs 13 0xa098a08690439782913294819281a670a098a086904391329032)) = box29424_15_gram51_run32 := by decide +kernel

private theorem box29424_15_gram51_run : box29424_15_gram50_left.bind (run row29424Orientation.signs 45 0xa098a08690439782913294819281a670a098a086904391329032948192816321a6706340617421749083a682a0726072913292818340734081407140a287a684a082708286728472874287647642604283213240814021408420) = box29424_15_gram51_run32 :=
  run_from_eq row29424Orientation.signs 32 13 0xa098a08690439782913294819281a670a098a086904391329032948192816321a6706340617421749083a682a0726072913292818340734081407140a287a684a082708286728472874287647642604283213240814021408420 box29424_15_gram51_run0_eq (box29424_15_gram51_run32_eq)

private def box29424_15_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram51_run32 0 0 0 8 (181017017292311) false).map Grid.toRows)
private def box29424_15_gram51_left : Option (Grid 12) := box29424_15_gram51_leftRows.map Grid.ofRows
private theorem box29424_15_gram51_left_eq : splitChild? row29424Orientation.signs box29424_15_gram51_run32 0 0 0 8 (181017017292311) false = box29424_15_gram51_left := by decide +kernel

private def box29424_15_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram51_run32 0 0 0 8 (181017017292311) true).map Grid.toRows)
private def box29424_15_gram51_right : Option (Grid 12) := box29424_15_gram51_rightRows.map Grid.ofRows
private theorem box29424_15_gram51_right_eq : splitChild? row29424Orientation.signs box29424_15_gram51_run32 0 0 0 8 (181017017292311) true = box29424_15_gram51_right := by decide +kernel

private def box29424_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram51_left.bind (run row29424Orientation.signs 32 0x61b5b192b29165819281b261b196b1a585a4ba849132b891968192815471a470a198a098b496a186b1a5ba84a0846174217475a3ba63716291329032b89196819281b86194216321a970a670a470714097a8a398a198a098b496b396b165a08461742174904370829132903296816581948192819421a970a470a370734071408130a098a087a38687649043708287429732913290329481928185613280a6708340814084208320))).map Grid.toRows)
private def box29424_15_gram52_run0 : Option (Grid 12) := box29424_15_gram52_run0Rows.map Grid.ofRows
private theorem box29424_15_gram52_run0_eq : (box29424_15_gram51_left.bind (run row29424Orientation.signs 32 0x61b5b192b29165819281b261b196b1a585a4ba849132b891968192815471a470a198a098b496a186b1a5ba84a0846174217475a3ba63716291329032b89196819281b86194216321a970a670a470714097a8a398a198a098b496b396b165a08461742174904370829132903296816581948192819421a970a470a370734071408130a098a087a38687649043708287429732913290329481928185613280a6708340814084208320)) = box29424_15_gram52_run0 := by decide +kernel

private def box29424_15_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram52_run0.bind (run row29424Orientation.signs 32 0x61b5b192b29165819281b261b196b1a585a4ba849132b891968192815471a470a198a098b496a186b1a5ba84a0846174217475a3ba63716291329032b89196819281b86194216321a970a670a470714097a8a398a198a098b496b396b165a0846174217490437082))).map Grid.toRows)
private def box29424_15_gram52_run32 : Option (Grid 12) := box29424_15_gram52_run32Rows.map Grid.ofRows
private theorem box29424_15_gram52_run32_eq : (box29424_15_gram52_run0.bind (run row29424Orientation.signs 32 0x61b5b192b29165819281b261b196b1a585a4ba849132b891968192815471a470a198a098b496a186b1a5ba84a0846174217475a3ba63716291329032b89196819281b86194216321a970a670a470714097a8a398a198a098b496b396b165a0846174217490437082)) = box29424_15_gram52_run32 := by decide +kernel

private def box29424_15_gram52_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram52_run32.bind (run row29424Orientation.signs 20 0x61b5b192b29165819281b261b196b1a585a4ba849132b891968192815471a470a198a098b496a186))).map Grid.toRows)
private def box29424_15_gram52_run64 : Option (Grid 12) := box29424_15_gram52_run64Rows.map Grid.ofRows
private theorem box29424_15_gram52_run64_eq : (box29424_15_gram52_run32.bind (run row29424Orientation.signs 20 0x61b5b192b29165819281b261b196b1a585a4ba849132b891968192815471a470a198a098b496a186)) = box29424_15_gram52_run64 := by decide +kernel

private theorem box29424_15_gram52_run : box29424_15_gram51_left.bind (run row29424Orientation.signs 84 0x61b5b192b29165819281b261b196b1a585a4ba849132b891968192815471a470a198a098b496a186b1a5ba84a0846174217475a3ba63716291329032b89196819281b86194216321a970a670a470714097a8a398a198a098b496b396b165a08461742174904370829132903296816581948192819421a970a470a370734071408130a098a087a38687649043708287429732913290329481928185613280a6708340814084208320) = box29424_15_gram52_run64 :=
  run_from_eq row29424Orientation.signs 32 52 0x61b5b192b29165819281b261b196b1a585a4ba849132b891968192815471a470a198a098b496a186b1a5ba84a0846174217475a3ba63716291329032b89196819281b86194216321a970a670a470714097a8a398a198a098b496b396b165a08461742174904370829132903296816581948192819421a970a470a370734071408130a098a087a38687649043708287429732913290329481928185613280a6708340814084208320 box29424_15_gram52_run0_eq (run_from_eq row29424Orientation.signs 32 20 0x61b5b192b29165819281b261b196b1a585a4ba849132b891968192815471a470a198a098b496a186b1a5ba84a0846174217475a3ba63716291329032b89196819281b86194216321a970a670a470714097a8a398a198a098b496b396b165a0846174217490437082 box29424_15_gram52_run32_eq (box29424_15_gram52_run64_eq))

def box29424_15_gram52 : Tree 12 := .close 84 0x61b5b192b29165819281b261b196b1a585a4ba849132b891968192815471a470a198a098b496a186b1a5ba84a0846174217475a3ba63716291329032b89196819281b86194216321a970a670a470714097a8a398a198a098b496b396b165a08461742174904370829132903296816581948192819421a970a470a370734071408130a098a087a38687649043708287429732913290329481928185613280a6708340814084208320
private theorem box29424_15_gram52_checked : box29424_15_gram52.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram51_left = true :=
  Tree.checkToFrom_close_eq box29424_15_gram52_run (by decide +kernel)

private def box29424_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram51_right.bind (run row29424Orientation.signs 32 0xa398a273a932a398a273a932a398a273a932a340a398a084a273a932a470a340a398a098a084a273a93290329281a470a340a398a098a932913290329281a340a27391329281a370a398a0842174a970a470734071408130a098a986a486a3869083978270828742973291329032968192813280a67083408140813084208320))).map Grid.toRows)
private def box29424_15_gram53_run0 : Option (Grid 12) := box29424_15_gram53_run0Rows.map Grid.ofRows
private theorem box29424_15_gram53_run0_eq : (box29424_15_gram51_right.bind (run row29424Orientation.signs 32 0xa398a273a932a398a273a932a398a273a932a340a398a084a273a932a470a340a398a098a084a273a93290329281a470a340a398a098a932913290329281a340a27391329281a370a398a0842174a970a470734071408130a098a986a486a3869083978270828742973291329032968192813280a67083408140813084208320)) = box29424_15_gram53_run0 := by decide +kernel

private def box29424_15_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram53_run0.bind (run row29424Orientation.signs 32 0xa398a273a932a398a273a932a398a273a932a340a398a084a273a932a470a340a398a098a084a273a93290329281a470a340a398a098a932913290329281a340))).map Grid.toRows)
private def box29424_15_gram53_run32 : Option (Grid 12) := box29424_15_gram53_run32Rows.map Grid.ofRows
private theorem box29424_15_gram53_run32_eq : (box29424_15_gram53_run0.bind (run row29424Orientation.signs 32 0xa398a273a932a398a273a932a398a273a932a340a398a084a273a932a470a340a398a098a084a273a93290329281a470a340a398a098a932913290329281a340)) = box29424_15_gram53_run32 := by decide +kernel

private theorem box29424_15_gram53_run : box29424_15_gram51_right.bind (run row29424Orientation.signs 64 0xa398a273a932a398a273a932a398a273a932a340a398a084a273a932a470a340a398a098a084a273a93290329281a470a340a398a098a932913290329281a340a27391329281a370a398a0842174a970a470734071408130a098a986a486a3869083978270828742973291329032968192813280a67083408140813084208320) = box29424_15_gram53_run32 :=
  run_from_eq row29424Orientation.signs 32 32 0xa398a273a932a398a273a932a398a273a932a340a398a084a273a932a470a340a398a098a084a273a93290329281a470a340a398a098a932913290329281a340a27391329281a370a398a0842174a970a470734071408130a098a986a486a3869083978270828742973291329032968192813280a67083408140813084208320 box29424_15_gram53_run0_eq (box29424_15_gram53_run32_eq)

private def box29424_15_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram53_run32 0 0 2 4 (-126517529053037) false).map Grid.toRows)
private def box29424_15_gram53_left : Option (Grid 12) := box29424_15_gram53_leftRows.map Grid.ofRows
private theorem box29424_15_gram53_left_eq : splitChild? row29424Orientation.signs box29424_15_gram53_run32 0 0 2 4 (-126517529053037) false = box29424_15_gram53_left := by decide +kernel

private def box29424_15_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram53_run32 0 0 2 4 (-126517529053037) true).map Grid.toRows)
private def box29424_15_gram53_right : Option (Grid 12) := box29424_15_gram53_rightRows.map Grid.ofRows
private theorem box29424_15_gram53_right_eq : splitChild? row29424Orientation.signs box29424_15_gram53_run32 0 0 2 4 (-126517529053037) true = box29424_15_gram53_right := by decide +kernel

private def box29424_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram53_left.bind (run row29424Orientation.signs 1 0x4120))).map Grid.toRows)
private def box29424_15_gram54_run0 : Option (Grid 12) := box29424_15_gram54_run0Rows.map Grid.ofRows
private theorem box29424_15_gram54_run0_eq : (box29424_15_gram53_left.bind (run row29424Orientation.signs 1 0x4120)) = box29424_15_gram54_run0 := by decide +kernel

private theorem box29424_15_gram54_run : box29424_15_gram53_left.bind (run row29424Orientation.signs 1 0x4120) = box29424_15_gram54_run0 :=
  box29424_15_gram54_run0_eq

def box29424_15_gram54 : Tree 12 := .close 1 0x4120
private theorem box29424_15_gram54_checked : box29424_15_gram54.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram53_left = true :=
  Tree.checkToFrom_close_eq box29424_15_gram54_run (by decide +kernel)

private def box29424_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram53_right.bind (run row29424Orientation.signs 32 0x918696b191b6b1a5ba739681b761b751a340a398a198b396b196b1a5a084617475a3ba73ba63b7639672b76271629732913296819281b261a970a670a470a34073407140813097a8a398a198a098b396b196a0846174904396727062a9329732913290329681948192813280a470a3408340734063408140714097a8a398a284a084617421746074a273867284727062874276426042a932))).map Grid.toRows)
private def box29424_15_gram55_run0 : Option (Grid 12) := box29424_15_gram55_run0Rows.map Grid.ofRows
private theorem box29424_15_gram55_run0_eq : (box29424_15_gram53_right.bind (run row29424Orientation.signs 32 0x918696b191b6b1a5ba739681b761b751a340a398a198b396b196b1a5a084617475a3ba73ba63b7639672b76271629732913296819281b261a970a670a470a34073407140813097a8a398a198a098b396b196a0846174904396727062a9329732913290329681948192813280a470a3408340734063408140714097a8a398a284a084617421746074a273867284727062874276426042a932)) = box29424_15_gram55_run0 := by decide +kernel

private def box29424_15_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram55_run0.bind (run row29424Orientation.signs 32 0x918696b191b6b1a5ba739681b761b751a340a398a198b396b196b1a5a084617475a3ba73ba63b7639672b76271629732913296819281b261a970a670a470a34073407140813097a8a398a198a098b396b196a08461749043))).map Grid.toRows)
private def box29424_15_gram55_run32 : Option (Grid 12) := box29424_15_gram55_run32Rows.map Grid.ofRows
private theorem box29424_15_gram55_run32_eq : (box29424_15_gram55_run0.bind (run row29424Orientation.signs 32 0x918696b191b6b1a5ba739681b761b751a340a398a198b396b196b1a5a084617475a3ba73ba63b7639672b76271629732913296819281b261a970a670a470a34073407140813097a8a398a198a098b396b196a08461749043)) = box29424_15_gram55_run32 := by decide +kernel

private def box29424_15_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram55_run32.bind (run row29424Orientation.signs 12 0x918696b191b6b1a5ba739681b761b751a340a398a198b396))).map Grid.toRows)
private def box29424_15_gram55_run64 : Option (Grid 12) := box29424_15_gram55_run64Rows.map Grid.ofRows
private theorem box29424_15_gram55_run64_eq : (box29424_15_gram55_run32.bind (run row29424Orientation.signs 12 0x918696b191b6b1a5ba739681b761b751a340a398a198b396)) = box29424_15_gram55_run64 := by decide +kernel

private theorem box29424_15_gram55_run : box29424_15_gram53_right.bind (run row29424Orientation.signs 76 0x918696b191b6b1a5ba739681b761b751a340a398a198b396b196b1a5a084617475a3ba73ba63b7639672b76271629732913296819281b261a970a670a470a34073407140813097a8a398a198a098b396b196a0846174904396727062a9329732913290329681948192813280a470a3408340734063408140714097a8a398a284a084617421746074a273867284727062874276426042a932) = box29424_15_gram55_run64 :=
  run_from_eq row29424Orientation.signs 32 44 0x918696b191b6b1a5ba739681b761b751a340a398a198b396b196b1a5a084617475a3ba73ba63b7639672b76271629732913296819281b261a970a670a470a34073407140813097a8a398a198a098b396b196a0846174904396727062a9329732913290329681948192813280a470a3408340734063408140714097a8a398a284a084617421746074a273867284727062874276426042a932 box29424_15_gram55_run0_eq (run_from_eq row29424Orientation.signs 32 12 0x918696b191b6b1a5ba739681b761b751a340a398a198b396b196b1a5a084617475a3ba73ba63b7639672b76271629732913296819281b261a970a670a470a34073407140813097a8a398a198a098b396b196a08461749043 box29424_15_gram55_run32_eq (box29424_15_gram55_run64_eq))

def box29424_15_gram55 : Tree 12 := .close 76 0x918696b191b6b1a5ba739681b761b751a340a398a198b396b196b1a5a084617475a3ba73ba63b7639672b76271629732913296819281b261a970a670a470a34073407140813097a8a398a198a098b396b196a0846174904396727062a9329732913290329681948192813280a470a3408340734063408140714097a8a398a284a084617421746074a273867284727062874276426042a932
private theorem box29424_15_gram55_checked : box29424_15_gram55.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram53_right = true :=
  Tree.checkToFrom_close_eq box29424_15_gram55_run (by decide +kernel)

def box29424_15_gram53 : Tree 12 := .split 64 0xa398a273a932a398a273a932a398a273a932a340a398a084a273a932a470a340a398a098a084a273a93290329281a470a340a398a098a932913290329281a340a27391329281a370a398a0842174a970a470734071408130a098a986a486a3869083978270828742973291329032968192813280a67083408140813084208320 2 4 (-126517529053037) box29424_15_gram54 box29424_15_gram55
private theorem box29424_15_gram53_checked : box29424_15_gram53.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram51_right = true :=
  Tree.checkToFrom_split_eq box29424_15_gram53_run box29424_15_gram53_left_eq box29424_15_gram53_right_eq box29424_15_gram54_checked box29424_15_gram55_checked

def box29424_15_gram51 : Tree 12 := .split 45 0xa098a08690439782913294819281a670a098a086904391329032948192816321a6706340617421749083a682a0726072913292818340734081407140a287a684a082708286728472874287647642604283213240814021408420 0 8 (181017017292311) box29424_15_gram52 box29424_15_gram53
private theorem box29424_15_gram51_checked : box29424_15_gram51.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram50_left = true :=
  Tree.checkToFrom_split_eq box29424_15_gram51_run box29424_15_gram51_left_eq box29424_15_gram51_right_eq box29424_15_gram52_checked box29424_15_gram53_checked

private def box29424_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram50_right.bind (run row29424Orientation.signs 9 0x617421747340714070428341874081408420))).map Grid.toRows)
private def box29424_15_gram56_run0 : Option (Grid 12) := box29424_15_gram56_run0Rows.map Grid.ofRows
private theorem box29424_15_gram56_run0_eq : (box29424_15_gram50_right.bind (run row29424Orientation.signs 9 0x617421747340714070428341874081408420)) = box29424_15_gram56_run0 := by decide +kernel

private theorem box29424_15_gram56_run : box29424_15_gram50_right.bind (run row29424Orientation.signs 9 0x617421747340714070428341874081408420) = box29424_15_gram56_run0 :=
  box29424_15_gram56_run0_eq

private def box29424_15_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram56_run0 0 0 0 8 (181017017292311) false).map Grid.toRows)
private def box29424_15_gram56_left : Option (Grid 12) := box29424_15_gram56_leftRows.map Grid.ofRows
private theorem box29424_15_gram56_left_eq : splitChild? row29424Orientation.signs box29424_15_gram56_run0 0 0 0 8 (181017017292311) false = box29424_15_gram56_left := by decide +kernel

private def box29424_15_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram56_run0 0 0 0 8 (181017017292311) true).map Grid.toRows)
private def box29424_15_gram56_right : Option (Grid 12) := box29424_15_gram56_rightRows.map Grid.ofRows
private theorem box29424_15_gram56_right_eq : splitChild? row29424Orientation.signs box29424_15_gram56_run0 0 0 0 8 (181017017292311) true = box29424_15_gram56_right := by decide +kernel

private def box29424_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram56_left.bind (run row29424Orientation.signs 16 0x9764913296819281526196218621942121402174714070828742328083408140))).map Grid.toRows)
private def box29424_15_gram57_run0 : Option (Grid 12) := box29424_15_gram57_run0Rows.map Grid.ofRows
private theorem box29424_15_gram57_run0_eq : (box29424_15_gram56_left.bind (run row29424Orientation.signs 16 0x9764913296819281526196218621942121402174714070828742328083408140)) = box29424_15_gram57_run0 := by decide +kernel

private theorem box29424_15_gram57_run : box29424_15_gram56_left.bind (run row29424Orientation.signs 16 0x9764913296819281526196218621942121402174714070828742328083408140) = box29424_15_gram57_run0 :=
  box29424_15_gram57_run0_eq

private def box29424_15_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram57_run0 0 0 2 4 (-110858604230259) false).map Grid.toRows)
private def box29424_15_gram57_left : Option (Grid 12) := box29424_15_gram57_leftRows.map Grid.ofRows
private theorem box29424_15_gram57_left_eq : splitChild? row29424Orientation.signs box29424_15_gram57_run0 0 0 2 4 (-110858604230259) false = box29424_15_gram57_left := by decide +kernel

private def box29424_15_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram57_run0 0 0 2 4 (-110858604230259) true).map Grid.toRows)
private def box29424_15_gram57_right : Option (Grid 12) := box29424_15_gram57_rightRows.map Grid.ofRows
private theorem box29424_15_gram57_right_eq : splitChild? row29424Orientation.signs box29424_15_gram57_run0 0 0 2 4 (-110858604230259) true = box29424_15_gram57_right := by decide +kernel

private def box29424_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram57_left.bind (run row29424Orientation.signs 32 0x61b991b6b1a56174ba73b763b762716291329281b261a340a398a198a098b396b196b165a0849043962194216321a970a47065b9a098a086a68461749043a682a4829672a072716297329132928196218621952194217340714081308320a2876174708287427642704260429132928152813240814021408420))).map Grid.toRows)
private def box29424_15_gram58_run0 : Option (Grid 12) := box29424_15_gram58_run0Rows.map Grid.ofRows
private theorem box29424_15_gram58_run0_eq : (box29424_15_gram57_left.bind (run row29424Orientation.signs 32 0x61b991b6b1a56174ba73b763b762716291329281b261a340a398a198a098b396b196b165a0849043962194216321a970a47065b9a098a086a68461749043a682a4829672a072716297329132928196218621952194217340714081308320a2876174708287427642704260429132928152813240814021408420)) = box29424_15_gram58_run0 := by decide +kernel

private def box29424_15_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram58_run0.bind (run row29424Orientation.signs 29 0x61b991b6b1a56174ba73b763b762716291329281b261a340a398a198a098b396b196b165a0849043962194216321a970a47065b9a098a086a684))).map Grid.toRows)
private def box29424_15_gram58_run32 : Option (Grid 12) := box29424_15_gram58_run32Rows.map Grid.ofRows
private theorem box29424_15_gram58_run32_eq : (box29424_15_gram58_run0.bind (run row29424Orientation.signs 29 0x61b991b6b1a56174ba73b763b762716291329281b261a340a398a198a098b396b196b165a0849043962194216321a970a47065b9a098a086a684)) = box29424_15_gram58_run32 := by decide +kernel

private theorem box29424_15_gram58_run : box29424_15_gram57_left.bind (run row29424Orientation.signs 61 0x61b991b6b1a56174ba73b763b762716291329281b261a340a398a198a098b396b196b165a0849043962194216321a970a47065b9a098a086a68461749043a682a4829672a072716297329132928196218621952194217340714081308320a2876174708287427642704260429132928152813240814021408420) = box29424_15_gram58_run32 :=
  run_from_eq row29424Orientation.signs 32 29 0x61b991b6b1a56174ba73b763b762716291329281b261a340a398a198a098b396b196b165a0849043962194216321a970a47065b9a098a086a68461749043a682a4829672a072716297329132928196218621952194217340714081308320a2876174708287427642704260429132928152813240814021408420 box29424_15_gram58_run0_eq (box29424_15_gram58_run32_eq)

def box29424_15_gram58 : Tree 12 := .close 61 0x61b991b6b1a56174ba73b763b762716291329281b261a340a398a198a098b396b196b165a0849043962194216321a970a47065b9a098a086a68461749043a682a4829672a072716297329132928196218621952194217340714081308320a2876174708287427642704260429132928152813240814021408420
private theorem box29424_15_gram58_checked : box29424_15_gram58.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram57_left = true :=
  Tree.checkToFrom_close_eq box29424_15_gram58_run (by decide +kernel)

private def box29424_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram57_right.bind (run row29424Orientation.signs 32 0xa16565b3b39265a1b2919281a671b361b261a6515321a19891b6b196a1b5b1a5ba73b763526196216321a970a37065b9a398a198a098b396b196617490438392a9729732913292819621952194216321734071408320a2845284617470627642714260429132928160213240814021408420))).map Grid.toRows)
private def box29424_15_gram59_run0 : Option (Grid 12) := box29424_15_gram59_run0Rows.map Grid.ofRows
private theorem box29424_15_gram59_run0_eq : (box29424_15_gram57_right.bind (run row29424Orientation.signs 32 0xa16565b3b39265a1b2919281a671b361b261a6515321a19891b6b196a1b5b1a5ba73b763526196216321a970a37065b9a398a198a098b396b196617490438392a9729732913292819621952194216321734071408320a2845284617470627642714260429132928160213240814021408420)) = box29424_15_gram59_run0 := by decide +kernel

private def box29424_15_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram59_run0.bind (run row29424Orientation.signs 25 0xa16565b3b39265a1b2919281a671b361b261a6515321a19891b6b196a1b5b1a5ba73b763526196216321a970a37065b9a398))).map Grid.toRows)
private def box29424_15_gram59_run32 : Option (Grid 12) := box29424_15_gram59_run32Rows.map Grid.ofRows
private theorem box29424_15_gram59_run32_eq : (box29424_15_gram59_run0.bind (run row29424Orientation.signs 25 0xa16565b3b39265a1b2919281a671b361b261a6515321a19891b6b196a1b5b1a5ba73b763526196216321a970a37065b9a398)) = box29424_15_gram59_run32 := by decide +kernel

private theorem box29424_15_gram59_run : box29424_15_gram57_right.bind (run row29424Orientation.signs 57 0xa16565b3b39265a1b2919281a671b361b261a6515321a19891b6b196a1b5b1a5ba73b763526196216321a970a37065b9a398a198a098b396b196617490438392a9729732913292819621952194216321734071408320a2845284617470627642714260429132928160213240814021408420) = box29424_15_gram59_run32 :=
  run_from_eq row29424Orientation.signs 32 25 0xa16565b3b39265a1b2919281a671b361b261a6515321a19891b6b196a1b5b1a5ba73b763526196216321a970a37065b9a398a198a098b396b196617490438392a9729732913292819621952194216321734071408320a2845284617470627642714260429132928160213240814021408420 box29424_15_gram59_run0_eq (box29424_15_gram59_run32_eq)

def box29424_15_gram59 : Tree 12 := .close 57 0xa16565b3b39265a1b2919281a671b361b261a6515321a19891b6b196a1b5b1a5ba73b763526196216321a970a37065b9a398a198a098b396b196617490438392a9729732913292819621952194216321734071408320a2845284617470627642714260429132928160213240814021408420
private theorem box29424_15_gram59_checked : box29424_15_gram59.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram57_right = true :=
  Tree.checkToFrom_close_eq box29424_15_gram59_run (by decide +kernel)

def box29424_15_gram57 : Tree 12 := .split 16 0x9764913296819281526196218621942121402174714070828742328083408140 2 4 (-110858604230259) box29424_15_gram58 box29424_15_gram59
private theorem box29424_15_gram57_checked : box29424_15_gram57.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram56_left = true :=
  Tree.checkToFrom_split_eq box29424_15_gram57_run box29424_15_gram57_left_eq box29424_15_gram57_right_eq box29424_15_gram58_checked box29424_15_gram59_checked

private def box29424_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram56_right.bind (run row29424Orientation.signs 12 0xa0829761a284978287429132968192813280834081408420))).map Grid.toRows)
private def box29424_15_gram60_run0 : Option (Grid 12) := box29424_15_gram60_run0Rows.map Grid.ofRows
private theorem box29424_15_gram60_run0_eq : (box29424_15_gram56_right.bind (run row29424Orientation.signs 12 0xa0829761a284978287429132968192813280834081408420)) = box29424_15_gram60_run0 := by decide +kernel

private theorem box29424_15_gram60_run : box29424_15_gram56_right.bind (run row29424Orientation.signs 12 0xa0829761a284978287429132968192813280834081408420) = box29424_15_gram60_run0 :=
  box29424_15_gram60_run0_eq

private def box29424_15_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram60_run0 0 0 2 4 (-110858604230259) false).map Grid.toRows)
private def box29424_15_gram60_left : Option (Grid 12) := box29424_15_gram60_leftRows.map Grid.ofRows
private theorem box29424_15_gram60_left_eq : splitChild? row29424Orientation.signs box29424_15_gram60_run0 0 0 2 4 (-110858604230259) false = box29424_15_gram60_left := by decide +kernel

private def box29424_15_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram60_run0 0 0 2 4 (-110858604230259) true).map Grid.toRows)
private def box29424_15_gram60_right : Option (Grid 12) := box29424_15_gram60_rightRows.map Grid.ofRows
private theorem box29424_15_gram60_right_eq : splitChild? row29424Orientation.signs box29424_15_gram60_run0 0 0 2 4 (-110858604230259) true = box29424_15_gram60_right := by decide +kernel

private def box29424_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram60_left.bind (run row29424Orientation.signs 32 0xb1a5ba73b392b192b762b2919281a361b261ba51a651a670813065b9a398a198b196a1b5b1a5a0846174ba73b7638392b762716291329281962195216321a970a470a370a398a198a098b396b196a48661748392908296727162973291329032968192815281526186216321a970a67073407140214021308320a098a086a68461749082a672867287427642704260429732913290329281324081408420))).map Grid.toRows)
private def box29424_15_gram61_run0 : Option (Grid 12) := box29424_15_gram61_run0Rows.map Grid.ofRows
private theorem box29424_15_gram61_run0_eq : (box29424_15_gram60_left.bind (run row29424Orientation.signs 32 0xb1a5ba73b392b192b762b2919281a361b261ba51a651a670813065b9a398a198b196a1b5b1a5a0846174ba73b7638392b762716291329281962195216321a970a470a370a398a198a098b396b196a48661748392908296727162973291329032968192815281526186216321a970a67073407140214021308320a098a086a68461749082a672867287427642704260429732913290329281324081408420)) = box29424_15_gram61_run0 := by decide +kernel

private def box29424_15_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram61_run0.bind (run row29424Orientation.signs 32 0xb1a5ba73b392b192b762b2919281a361b261ba51a651a670813065b9a398a198b196a1b5b1a5a0846174ba73b7638392b762716291329281962195216321a970a470a370a398a198a098b396b196a4866174839290829672716297329132))).map Grid.toRows)
private def box29424_15_gram61_run32 : Option (Grid 12) := box29424_15_gram61_run32Rows.map Grid.ofRows
private theorem box29424_15_gram61_run32_eq : (box29424_15_gram61_run0.bind (run row29424Orientation.signs 32 0xb1a5ba73b392b192b762b2919281a361b261ba51a651a670813065b9a398a198b196a1b5b1a5a0846174ba73b7638392b762716291329281962195216321a970a470a370a398a198a098b396b196a4866174839290829672716297329132)) = box29424_15_gram61_run32 := by decide +kernel

private def box29424_15_gram61_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram61_run32.bind (run row29424Orientation.signs 15 0xb1a5ba73b392b192b762b2919281a361b261ba51a651a670813065b9a398))).map Grid.toRows)
private def box29424_15_gram61_run64 : Option (Grid 12) := box29424_15_gram61_run64Rows.map Grid.ofRows
private theorem box29424_15_gram61_run64_eq : (box29424_15_gram61_run32.bind (run row29424Orientation.signs 15 0xb1a5ba73b392b192b762b2919281a361b261ba51a651a670813065b9a398)) = box29424_15_gram61_run64 := by decide +kernel

private theorem box29424_15_gram61_run : box29424_15_gram60_left.bind (run row29424Orientation.signs 79 0xb1a5ba73b392b192b762b2919281a361b261ba51a651a670813065b9a398a198b196a1b5b1a5a0846174ba73b7638392b762716291329281962195216321a970a470a370a398a198a098b396b196a48661748392908296727162973291329032968192815281526186216321a970a67073407140214021308320a098a086a68461749082a672867287427642704260429732913290329281324081408420) = box29424_15_gram61_run64 :=
  run_from_eq row29424Orientation.signs 32 47 0xb1a5ba73b392b192b762b2919281a361b261ba51a651a670813065b9a398a198b196a1b5b1a5a0846174ba73b7638392b762716291329281962195216321a970a470a370a398a198a098b396b196a48661748392908296727162973291329032968192815281526186216321a970a67073407140214021308320a098a086a68461749082a672867287427642704260429732913290329281324081408420 box29424_15_gram61_run0_eq (run_from_eq row29424Orientation.signs 32 15 0xb1a5ba73b392b192b762b2919281a361b261ba51a651a670813065b9a398a198b196a1b5b1a5a0846174ba73b7638392b762716291329281962195216321a970a470a370a398a198a098b396b196a4866174839290829672716297329132 box29424_15_gram61_run32_eq (box29424_15_gram61_run64_eq))

def box29424_15_gram61 : Tree 12 := .close 79 0xb1a5ba73b392b192b762b2919281a361b261ba51a651a670813065b9a398a198b196a1b5b1a5a0846174ba73b7638392b762716291329281962195216321a970a470a370a398a198a098b396b196a48661748392908296727162973291329032968192815281526186216321a970a67073407140214021308320a098a086a68461749082a672867287427642704260429732913290329281324081408420
private theorem box29424_15_gram61_checked : box29424_15_gram61.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram60_left = true :=
  Tree.checkToFrom_close_eq box29424_15_gram61_run (by decide +kernel)

private def box29424_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram60_right.bind (run row29424Orientation.signs 32 0x91b6b1a5ba73b7639621a370a398a198a098b3966174913290329681928196216321a970734071408320a098a086a68461749082a67286727062874276427142604297329132903260213240814021408420))).map Grid.toRows)
private def box29424_15_gram62_run0 : Option (Grid 12) := box29424_15_gram62_run0Rows.map Grid.ofRows
private theorem box29424_15_gram62_run0_eq : (box29424_15_gram60_right.bind (run row29424Orientation.signs 32 0x91b6b1a5ba73b7639621a370a398a198a098b3966174913290329681928196216321a970734071408320a098a086a68461749082a67286727062874276427142604297329132903260213240814021408420)) = box29424_15_gram62_run0 := by decide +kernel

private def box29424_15_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram62_run0.bind (run row29424Orientation.signs 9 0x91b6b1a5ba73b7639621a370a398a198a098))).map Grid.toRows)
private def box29424_15_gram62_run32 : Option (Grid 12) := box29424_15_gram62_run32Rows.map Grid.ofRows
private theorem box29424_15_gram62_run32_eq : (box29424_15_gram62_run0.bind (run row29424Orientation.signs 9 0x91b6b1a5ba73b7639621a370a398a198a098)) = box29424_15_gram62_run32 := by decide +kernel

private theorem box29424_15_gram62_run : box29424_15_gram60_right.bind (run row29424Orientation.signs 41 0x91b6b1a5ba73b7639621a370a398a198a098b3966174913290329681928196216321a970734071408320a098a086a68461749082a67286727062874276427142604297329132903260213240814021408420) = box29424_15_gram62_run32 :=
  run_from_eq row29424Orientation.signs 32 9 0x91b6b1a5ba73b7639621a370a398a198a098b3966174913290329681928196216321a970734071408320a098a086a68461749082a67286727062874276427142604297329132903260213240814021408420 box29424_15_gram62_run0_eq (box29424_15_gram62_run32_eq)

def box29424_15_gram62 : Tree 12 := .close 41 0x91b6b1a5ba73b7639621a370a398a198a098b3966174913290329681928196216321a970734071408320a098a086a68461749082a67286727062874276427142604297329132903260213240814021408420
private theorem box29424_15_gram62_checked : box29424_15_gram62.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram60_right = true :=
  Tree.checkToFrom_close_eq box29424_15_gram62_run (by decide +kernel)

def box29424_15_gram60 : Tree 12 := .split 12 0xa0829761a284978287429132968192813280834081408420 2 4 (-110858604230259) box29424_15_gram61 box29424_15_gram62
private theorem box29424_15_gram60_checked : box29424_15_gram60.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram56_right = true :=
  Tree.checkToFrom_split_eq box29424_15_gram60_run box29424_15_gram60_left_eq box29424_15_gram60_right_eq box29424_15_gram61_checked box29424_15_gram62_checked

def box29424_15_gram56 : Tree 12 := .split 9 0x617421747340714070428341874081408420 0 8 (181017017292311) box29424_15_gram57 box29424_15_gram60
private theorem box29424_15_gram56_checked : box29424_15_gram56.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram50_right = true :=
  Tree.checkToFrom_split_eq box29424_15_gram56_run box29424_15_gram56_left_eq box29424_15_gram56_right_eq box29424_15_gram57_checked box29424_15_gram60_checked

def box29424_15_gram50 : Tree 12 := .split 3 0x847287608130 2 4 (-118688066641648) box29424_15_gram51 box29424_15_gram56
theorem box29424_15_gram50_checked : box29424_15_gram50.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram49_left = true :=
  Tree.checkToFrom_split_eq box29424_15_gram50_run box29424_15_gram50_left_eq box29424_15_gram50_right_eq box29424_15_gram51_checked box29424_15_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
