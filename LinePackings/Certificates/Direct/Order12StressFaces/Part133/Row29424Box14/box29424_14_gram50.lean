module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box14.Bounds

/-! # Gram checks for row 29424 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29424_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram49_left.bind (run row29424Orientation.signs 3 0x847287608130))).map Grid.toRows)
private def box29424_14_gram50_run0 : Option (Grid 12) := box29424_14_gram50_run0Rows.map Grid.ofRows
private theorem box29424_14_gram50_run0_eq : (box29424_14_gram49_left.bind (run row29424Orientation.signs 3 0x847287608130)) = box29424_14_gram50_run0 := by decide +kernel

private theorem box29424_14_gram50_run : box29424_14_gram49_left.bind (run row29424Orientation.signs 3 0x847287608130) = box29424_14_gram50_run0 :=
  box29424_14_gram50_run0_eq

private def box29424_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram50_run0 0 0 2 4 (-118916056492828) false).map Grid.toRows)
private def box29424_14_gram50_left : Option (Grid 12) := box29424_14_gram50_leftRows.map Grid.ofRows
private theorem box29424_14_gram50_left_eq : splitChild? row29424Orientation.signs box29424_14_gram50_run0 0 0 2 4 (-118916056492828) false = box29424_14_gram50_left := by decide +kernel

private def box29424_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram50_run0 0 0 2 4 (-118916056492828) true).map Grid.toRows)
private def box29424_14_gram50_right : Option (Grid 12) := box29424_14_gram50_rightRows.map Grid.ofRows
private theorem box29424_14_gram50_right_eq : splitChild? row29424Orientation.signs box29424_14_gram50_run0 0 0 2 4 (-118916056492828) true = box29424_14_gram50_right := by decide +kernel

private def box29424_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram50_left.bind (run row29424Orientation.signs 29 0x91329281a68791329281a670a098617421749083a682a0726072834081407140a287708286728472874287647642604283213240814021408420))).map Grid.toRows)
private def box29424_14_gram51_run0 : Option (Grid 12) := box29424_14_gram51_run0Rows.map Grid.ofRows
private theorem box29424_14_gram51_run0_eq : (box29424_14_gram50_left.bind (run row29424Orientation.signs 29 0x91329281a68791329281a670a098617421749083a682a0726072834081407140a287708286728472874287647642604283213240814021408420)) = box29424_14_gram51_run0 := by decide +kernel

private theorem box29424_14_gram51_run : box29424_14_gram50_left.bind (run row29424Orientation.signs 29 0x91329281a68791329281a670a098617421749083a682a0726072834081407140a287708286728472874287647642604283213240814021408420) = box29424_14_gram51_run0 :=
  box29424_14_gram51_run0_eq

private def box29424_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram51_run0 0 0 0 8 (180239150019098) false).map Grid.toRows)
private def box29424_14_gram51_left : Option (Grid 12) := box29424_14_gram51_leftRows.map Grid.ofRows
private theorem box29424_14_gram51_left_eq : splitChild? row29424Orientation.signs box29424_14_gram51_run0 0 0 0 8 (180239150019098) false = box29424_14_gram51_left := by decide +kernel

private def box29424_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram51_run0 0 0 0 8 (180239150019098) true).map Grid.toRows)
private def box29424_14_gram51_right : Option (Grid 12) := box29424_14_gram51_rightRows.map Grid.ofRows
private theorem box29424_14_gram51_right_eq : splitChild? row29424Orientation.signs box29424_14_gram51_run0 0 0 0 8 (180239150019098) true = box29424_14_gram51_right := by decide +kernel

private def box29424_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram51_left.bind (run row29424Orientation.signs 32 0xb1a5ba84b192b4629132b891b2919281b861b261ba51a470a198b196a1b5b1a5ba84a0849132b89196819281a970a47097a8a198b496a084617421749132968192819421a970a470714097a8a098b196a986a486a186b16561742174904370829732913290329681658194819281734071408130a687876497827082874291329281b8613280834081408420))).map Grid.toRows)
private def box29424_14_gram52_run0 : Option (Grid 12) := box29424_14_gram52_run0Rows.map Grid.ofRows
private theorem box29424_14_gram52_run0_eq : (box29424_14_gram51_left.bind (run row29424Orientation.signs 32 0xb1a5ba84b192b4629132b891b2919281b861b261ba51a470a198b196a1b5b1a5ba84a0849132b89196819281a970a47097a8a198b496a084617421749132968192819421a970a470714097a8a098b196a986a486a186b16561742174904370829732913290329681658194819281734071408130a687876497827082874291329281b8613280834081408420)) = box29424_14_gram52_run0 := by decide +kernel

private def box29424_14_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram52_run0.bind (run row29424Orientation.signs 32 0xb1a5ba84b192b4629132b891b2919281b861b261ba51a470a198b196a1b5b1a5ba84a0849132b89196819281a970a47097a8a198b496a084617421749132968192819421a970a470714097a8))).map Grid.toRows)
private def box29424_14_gram52_run32 : Option (Grid 12) := box29424_14_gram52_run32Rows.map Grid.ofRows
private theorem box29424_14_gram52_run32_eq : (box29424_14_gram52_run0.bind (run row29424Orientation.signs 32 0xb1a5ba84b192b4629132b891b2919281b861b261ba51a470a198b196a1b5b1a5ba84a0849132b89196819281a970a47097a8a198b496a084617421749132968192819421a970a470714097a8)) = box29424_14_gram52_run32 := by decide +kernel

private def box29424_14_gram52_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram52_run32.bind (run row29424Orientation.signs 6 0xb1a5ba84b192b4629132b891))).map Grid.toRows)
private def box29424_14_gram52_run64 : Option (Grid 12) := box29424_14_gram52_run64Rows.map Grid.ofRows
private theorem box29424_14_gram52_run64_eq : (box29424_14_gram52_run32.bind (run row29424Orientation.signs 6 0xb1a5ba84b192b4629132b891)) = box29424_14_gram52_run64 := by decide +kernel

private theorem box29424_14_gram52_run : box29424_14_gram51_left.bind (run row29424Orientation.signs 70 0xb1a5ba84b192b4629132b891b2919281b861b261ba51a470a198b196a1b5b1a5ba84a0849132b89196819281a970a47097a8a198b496a084617421749132968192819421a970a470714097a8a098b196a986a486a186b16561742174904370829732913290329681658194819281734071408130a687876497827082874291329281b8613280834081408420) = box29424_14_gram52_run64 :=
  run_from_eq row29424Orientation.signs 32 38 0xb1a5ba84b192b4629132b891b2919281b861b261ba51a470a198b196a1b5b1a5ba84a0849132b89196819281a970a47097a8a198b496a084617421749132968192819421a970a470714097a8a098b196a986a486a186b16561742174904370829732913290329681658194819281734071408130a687876497827082874291329281b8613280834081408420 box29424_14_gram52_run0_eq (run_from_eq row29424Orientation.signs 32 6 0xb1a5ba84b192b4629132b891b2919281b861b261ba51a470a198b196a1b5b1a5ba84a0849132b89196819281a970a47097a8a198b496a084617421749132968192819421a970a470714097a8 box29424_14_gram52_run32_eq (box29424_14_gram52_run64_eq))

def box29424_14_gram52 : Tree 12 := .close 70 0xb1a5ba84b192b4629132b891b2919281b861b261ba51a470a198b196a1b5b1a5ba84a0849132b89196819281a970a47097a8a198b496a084617421749132968192819421a970a470714097a8a098b196a986a486a186b16561742174904370829732913290329681658194819281734071408130a687876497827082874291329281b8613280834081408420
private theorem box29424_14_gram52_checked : box29424_14_gram52.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram51_left = true :=
  Tree.checkToFrom_close_eq box29424_14_gram52_run (by decide +kernel)

private def box29424_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram51_right.bind (run row29424Orientation.signs 32 0xa398a970a47097a8a0986321a970a370a084a3749043978297329132903294819281a470734071408130a098a486a086a6849083978270828742913290329281328083408140813084208320))).map Grid.toRows)
private def box29424_14_gram53_run0 : Option (Grid 12) := box29424_14_gram53_run0Rows.map Grid.ofRows
private theorem box29424_14_gram53_run0_eq : (box29424_14_gram51_right.bind (run row29424Orientation.signs 32 0xa398a970a47097a8a0986321a970a370a084a3749043978297329132903294819281a470734071408130a098a486a086a6849083978270828742913290329281328083408140813084208320)) = box29424_14_gram53_run0 := by decide +kernel

private def box29424_14_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram53_run0.bind (run row29424Orientation.signs 6 0xa398a970a47097a8a0986321))).map Grid.toRows)
private def box29424_14_gram53_run32 : Option (Grid 12) := box29424_14_gram53_run32Rows.map Grid.ofRows
private theorem box29424_14_gram53_run32_eq : (box29424_14_gram53_run0.bind (run row29424Orientation.signs 6 0xa398a970a47097a8a0986321)) = box29424_14_gram53_run32 := by decide +kernel

private theorem box29424_14_gram53_run : box29424_14_gram51_right.bind (run row29424Orientation.signs 38 0xa398a970a47097a8a0986321a970a370a084a3749043978297329132903294819281a470734071408130a098a486a086a6849083978270828742913290329281328083408140813084208320) = box29424_14_gram53_run32 :=
  run_from_eq row29424Orientation.signs 32 6 0xa398a970a47097a8a0986321a970a370a084a3749043978297329132903294819281a470734071408130a098a486a086a6849083978270828742913290329281328083408140813084208320 box29424_14_gram53_run0_eq (box29424_14_gram53_run32_eq)

private def box29424_14_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram53_run32 0 0 2 4 (-126897999082148) false).map Grid.toRows)
private def box29424_14_gram53_left : Option (Grid 12) := box29424_14_gram53_leftRows.map Grid.ofRows
private theorem box29424_14_gram53_left_eq : splitChild? row29424Orientation.signs box29424_14_gram53_run32 0 0 2 4 (-126897999082148) false = box29424_14_gram53_left := by decide +kernel

private def box29424_14_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram53_run32 0 0 2 4 (-126897999082148) true).map Grid.toRows)
private def box29424_14_gram53_right : Option (Grid 12) := box29424_14_gram53_rightRows.map Grid.ofRows
private theorem box29424_14_gram53_right_eq : splitChild? row29424Orientation.signs box29424_14_gram53_run32 0 0 2 4 (-126897999082148) true = box29424_14_gram53_right := by decide +kernel

private def box29424_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram53_left.bind (run row29424Orientation.signs 1 0x4120))).map Grid.toRows)
private def box29424_14_gram54_run0 : Option (Grid 12) := box29424_14_gram54_run0Rows.map Grid.ofRows
private theorem box29424_14_gram54_run0_eq : (box29424_14_gram53_left.bind (run row29424Orientation.signs 1 0x4120)) = box29424_14_gram54_run0 := by decide +kernel

private theorem box29424_14_gram54_run : box29424_14_gram53_left.bind (run row29424Orientation.signs 1 0x4120) = box29424_14_gram54_run0 :=
  box29424_14_gram54_run0_eq

def box29424_14_gram54 : Tree 12 := .close 1 0x4120
private theorem box29424_14_gram54_checked : box29424_14_gram54.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram53_left = true :=
  Tree.checkToFrom_close_eq box29424_14_gram54_run (by decide +kernel)

private def box29424_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram53_right.bind (run row29424Orientation.signs 32 0x91b6b1a5ba849132b89196819281b861a470a198b496b1a5a08461742174ba73ba63b76396729472b7629732913296819281b2619421a970a670a470a34073407140813097a8a398a198b396b196a08461742174907396727062a93297329132968192813280a470a3408340734063408140714097a8a284a084617421746074a273867284727062874276426042))).map Grid.toRows)
private def box29424_14_gram55_run0 : Option (Grid 12) := box29424_14_gram55_run0Rows.map Grid.ofRows
private theorem box29424_14_gram55_run0_eq : (box29424_14_gram53_right.bind (run row29424Orientation.signs 32 0x91b6b1a5ba849132b89196819281b861a470a198b496b1a5a08461742174ba73ba63b76396729472b7629732913296819281b2619421a970a670a470a34073407140813097a8a398a198b396b196a08461742174907396727062a93297329132968192813280a470a3408340734063408140714097a8a284a084617421746074a273867284727062874276426042)) = box29424_14_gram55_run0 := by decide +kernel

private def box29424_14_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram55_run0.bind (run row29424Orientation.signs 32 0x91b6b1a5ba849132b89196819281b861a470a198b496b1a5a08461742174ba73ba63b76396729472b7629732913296819281b2619421a970a670a470a34073407140813097a8a398a198b396b196))).map Grid.toRows)
private def box29424_14_gram55_run32 : Option (Grid 12) := box29424_14_gram55_run32Rows.map Grid.ofRows
private theorem box29424_14_gram55_run32_eq : (box29424_14_gram55_run0.bind (run row29424Orientation.signs 32 0x91b6b1a5ba849132b89196819281b861a470a198b496b1a5a08461742174ba73ba63b76396729472b7629732913296819281b2619421a970a670a470a34073407140813097a8a398a198b396b196)) = box29424_14_gram55_run32 := by decide +kernel

private def box29424_14_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram55_run32.bind (run row29424Orientation.signs 7 0x91b6b1a5ba849132b89196819281))).map Grid.toRows)
private def box29424_14_gram55_run64 : Option (Grid 12) := box29424_14_gram55_run64Rows.map Grid.ofRows
private theorem box29424_14_gram55_run64_eq : (box29424_14_gram55_run32.bind (run row29424Orientation.signs 7 0x91b6b1a5ba849132b89196819281)) = box29424_14_gram55_run64 := by decide +kernel

private theorem box29424_14_gram55_run : box29424_14_gram53_right.bind (run row29424Orientation.signs 71 0x91b6b1a5ba849132b89196819281b861a470a198b496b1a5a08461742174ba73ba63b76396729472b7629732913296819281b2619421a970a670a470a34073407140813097a8a398a198b396b196a08461742174907396727062a93297329132968192813280a470a3408340734063408140714097a8a284a084617421746074a273867284727062874276426042) = box29424_14_gram55_run64 :=
  run_from_eq row29424Orientation.signs 32 39 0x91b6b1a5ba849132b89196819281b861a470a198b496b1a5a08461742174ba73ba63b76396729472b7629732913296819281b2619421a970a670a470a34073407140813097a8a398a198b396b196a08461742174907396727062a93297329132968192813280a470a3408340734063408140714097a8a284a084617421746074a273867284727062874276426042 box29424_14_gram55_run0_eq (run_from_eq row29424Orientation.signs 32 7 0x91b6b1a5ba849132b89196819281b861a470a198b496b1a5a08461742174ba73ba63b76396729472b7629732913296819281b2619421a970a670a470a34073407140813097a8a398a198b396b196 box29424_14_gram55_run32_eq (box29424_14_gram55_run64_eq))

def box29424_14_gram55 : Tree 12 := .close 71 0x91b6b1a5ba849132b89196819281b861a470a198b496b1a5a08461742174ba73ba63b76396729472b7629732913296819281b2619421a970a670a470a34073407140813097a8a398a198b396b196a08461742174907396727062a93297329132968192813280a470a3408340734063408140714097a8a284a084617421746074a273867284727062874276426042
private theorem box29424_14_gram55_checked : box29424_14_gram55.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram53_right = true :=
  Tree.checkToFrom_close_eq box29424_14_gram55_run (by decide +kernel)

def box29424_14_gram53 : Tree 12 := .split 38 0xa398a970a47097a8a0986321a970a370a084a3749043978297329132903294819281a470734071408130a098a486a086a6849083978270828742913290329281328083408140813084208320 2 4 (-126897999082148) box29424_14_gram54 box29424_14_gram55
private theorem box29424_14_gram53_checked : box29424_14_gram53.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram51_right = true :=
  Tree.checkToFrom_split_eq box29424_14_gram53_run box29424_14_gram53_left_eq box29424_14_gram53_right_eq box29424_14_gram54_checked box29424_14_gram55_checked

def box29424_14_gram51 : Tree 12 := .split 29 0x91329281a68791329281a670a098617421749083a682a0726072834081407140a287708286728472874287647642604283213240814021408420 0 8 (180239150019098) box29424_14_gram52 box29424_14_gram53
private theorem box29424_14_gram51_checked : box29424_14_gram51.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram50_left = true :=
  Tree.checkToFrom_split_eq box29424_14_gram51_run box29424_14_gram51_left_eq box29424_14_gram51_right_eq box29424_14_gram52_checked box29424_14_gram53_checked

private def box29424_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram50_right.bind (run row29424Orientation.signs 12 0x976161745261973173407140764270429681834181408420))).map Grid.toRows)
private def box29424_14_gram56_run0 : Option (Grid 12) := box29424_14_gram56_run0Rows.map Grid.ofRows
private theorem box29424_14_gram56_run0_eq : (box29424_14_gram50_right.bind (run row29424Orientation.signs 12 0x976161745261973173407140764270429681834181408420)) = box29424_14_gram56_run0 := by decide +kernel

private theorem box29424_14_gram56_run : box29424_14_gram50_right.bind (run row29424Orientation.signs 12 0x976161745261973173407140764270429681834181408420) = box29424_14_gram56_run0 :=
  box29424_14_gram56_run0_eq

private def box29424_14_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram56_run0 0 0 0 8 (180239150019098) false).map Grid.toRows)
private def box29424_14_gram56_left : Option (Grid 12) := box29424_14_gram56_leftRows.map Grid.ofRows
private theorem box29424_14_gram56_left_eq : splitChild? row29424Orientation.signs box29424_14_gram56_run0 0 0 0 8 (180239150019098) false = box29424_14_gram56_left := by decide +kernel

private def box29424_14_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram56_run0 0 0 0 8 (180239150019098) true).map Grid.toRows)
private def box29424_14_gram56_right : Option (Grid 12) := box29424_14_gram56_rightRows.map Grid.ofRows
private theorem box29424_14_gram56_right_eq : splitChild? row29424Orientation.signs box29424_14_gram56_run0 0 0 0 8 (180239150019098) true = box29424_14_gram56_right := by decide +kernel

private def box29424_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram56_left.bind (run row29424Orientation.signs 6 0x913292812130324032808340))).map Grid.toRows)
private def box29424_14_gram57_run0 : Option (Grid 12) := box29424_14_gram57_run0Rows.map Grid.ofRows
private theorem box29424_14_gram57_run0_eq : (box29424_14_gram56_left.bind (run row29424Orientation.signs 6 0x913292812130324032808340)) = box29424_14_gram57_run0 := by decide +kernel

private theorem box29424_14_gram57_run : box29424_14_gram56_left.bind (run row29424Orientation.signs 6 0x913292812130324032808340) = box29424_14_gram57_run0 :=
  box29424_14_gram57_run0_eq

private def box29424_14_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram57_run0 0 0 2 4 (-110934113903508) false).map Grid.toRows)
private def box29424_14_gram57_left : Option (Grid 12) := box29424_14_gram57_leftRows.map Grid.ofRows
private theorem box29424_14_gram57_left_eq : splitChild? row29424Orientation.signs box29424_14_gram57_run0 0 0 2 4 (-110934113903508) false = box29424_14_gram57_left := by decide +kernel

private def box29424_14_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram57_run0 0 0 2 4 (-110934113903508) true).map Grid.toRows)
private def box29424_14_gram57_right : Option (Grid 12) := box29424_14_gram57_rightRows.map Grid.ofRows
private theorem box29424_14_gram57_right_eq : splitChild? row29424Orientation.signs box29424_14_gram57_run0 0 0 2 4 (-110934113903508) true = box29424_14_gram57_right := by decide +kernel

private def box29424_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram57_left.bind (run row29424Orientation.signs 32 0xb1a5ba63a671a361ba51a6516321a67065b9a398a198b396b196a1b5ba84a0849132b89192819621a970a470a098b496b196b16561749043967271629732913265b196819281a971a471b861862195219421734071408320b196a186b165a68461747082a6729672716270628742764260429732913296816581928152818621632160213240814021408420))).map Grid.toRows)
private def box29424_14_gram58_run0 : Option (Grid 12) := box29424_14_gram58_run0Rows.map Grid.ofRows
private theorem box29424_14_gram58_run0_eq : (box29424_14_gram57_left.bind (run row29424Orientation.signs 32 0xb1a5ba63a671a361ba51a6516321a67065b9a398a198b396b196a1b5ba84a0849132b89192819621a970a470a098b496b196b16561749043967271629732913265b196819281a971a471b861862195219421734071408320b196a186b165a68461747082a6729672716270628742764260429732913296816581928152818621632160213240814021408420)) = box29424_14_gram58_run0 := by decide +kernel

private def box29424_14_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram58_run0.bind (run row29424Orientation.signs 32 0xb1a5ba63a671a361ba51a6516321a67065b9a398a198b396b196a1b5ba84a0849132b89192819621a970a470a098b496b196b16561749043967271629732913265b196819281a971a471b861))).map Grid.toRows)
private def box29424_14_gram58_run32 : Option (Grid 12) := box29424_14_gram58_run32Rows.map Grid.ofRows
private theorem box29424_14_gram58_run32_eq : (box29424_14_gram58_run0.bind (run row29424Orientation.signs 32 0xb1a5ba63a671a361ba51a6516321a67065b9a398a198b396b196a1b5ba84a0849132b89192819621a970a470a098b496b196b16561749043967271629732913265b196819281a971a471b861)) = box29424_14_gram58_run32 := by decide +kernel

private def box29424_14_gram58_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram58_run32.bind (run row29424Orientation.signs 6 0xb1a5ba63a671a361ba51a651))).map Grid.toRows)
private def box29424_14_gram58_run64 : Option (Grid 12) := box29424_14_gram58_run64Rows.map Grid.ofRows
private theorem box29424_14_gram58_run64_eq : (box29424_14_gram58_run32.bind (run row29424Orientation.signs 6 0xb1a5ba63a671a361ba51a651)) = box29424_14_gram58_run64 := by decide +kernel

private theorem box29424_14_gram58_run : box29424_14_gram57_left.bind (run row29424Orientation.signs 70 0xb1a5ba63a671a361ba51a6516321a67065b9a398a198b396b196a1b5ba84a0849132b89192819621a970a470a098b496b196b16561749043967271629732913265b196819281a971a471b861862195219421734071408320b196a186b165a68461747082a6729672716270628742764260429732913296816581928152818621632160213240814021408420) = box29424_14_gram58_run64 :=
  run_from_eq row29424Orientation.signs 32 38 0xb1a5ba63a671a361ba51a6516321a67065b9a398a198b396b196a1b5ba84a0849132b89192819621a970a470a098b496b196b16561749043967271629732913265b196819281a971a471b861862195219421734071408320b196a186b165a68461747082a6729672716270628742764260429732913296816581928152818621632160213240814021408420 box29424_14_gram58_run0_eq (run_from_eq row29424Orientation.signs 32 6 0xb1a5ba63a671a361ba51a6516321a67065b9a398a198b396b196a1b5ba84a0849132b89192819621a970a470a098b496b196b16561749043967271629732913265b196819281a971a471b861 box29424_14_gram58_run32_eq (box29424_14_gram58_run64_eq))

def box29424_14_gram58 : Tree 12 := .close 70 0xb1a5ba63a671a361ba51a6516321a67065b9a398a198b396b196a1b5ba84a0849132b89192819621a970a470a098b496b196b16561749043967271629732913265b196819281a971a471b861862195219421734071408320b196a186b165a68461747082a6729672716270628742764260429732913296816581928152818621632160213240814021408420
private theorem box29424_14_gram58_checked : box29424_14_gram58.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram57_left = true :=
  Tree.checkToFrom_close_eq box29424_14_gram58_run (by decide +kernel)

private def box29424_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram57_right.bind (run row29424Orientation.signs 27 0x91b6b1a5ba73b763a370a398a198a098b396a9729732903292819621632173408320a284617476427042913292813240814021408420))).map Grid.toRows)
private def box29424_14_gram59_run0 : Option (Grid 12) := box29424_14_gram59_run0Rows.map Grid.ofRows
private theorem box29424_14_gram59_run0_eq : (box29424_14_gram57_right.bind (run row29424Orientation.signs 27 0x91b6b1a5ba73b763a370a398a198a098b396a9729732903292819621632173408320a284617476427042913292813240814021408420)) = box29424_14_gram59_run0 := by decide +kernel

private theorem box29424_14_gram59_run : box29424_14_gram57_right.bind (run row29424Orientation.signs 27 0x91b6b1a5ba73b763a370a398a198a098b396a9729732903292819621632173408320a284617476427042913292813240814021408420) = box29424_14_gram59_run0 :=
  box29424_14_gram59_run0_eq

def box29424_14_gram59 : Tree 12 := .close 27 0x91b6b1a5ba73b763a370a398a198a098b396a9729732903292819621632173408320a284617476427042913292813240814021408420
private theorem box29424_14_gram59_checked : box29424_14_gram59.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram57_right = true :=
  Tree.checkToFrom_close_eq box29424_14_gram59_run (by decide +kernel)

def box29424_14_gram57 : Tree 12 := .split 6 0x913292812130324032808340 2 4 (-110934113903508) box29424_14_gram58 box29424_14_gram59
private theorem box29424_14_gram57_checked : box29424_14_gram57.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram56_left = true :=
  Tree.checkToFrom_split_eq box29424_14_gram57_run box29424_14_gram57_left_eq box29424_14_gram57_right_eq box29424_14_gram58_checked box29424_14_gram59_checked

private def box29424_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram56_right.bind (run row29424Orientation.signs 32 0xb165a97065b9a0989043962195219421a970a0989281a970a098904390829732913292819421913292815281214021308320a0823240a28432808340814081308420))).map Grid.toRows)
private def box29424_14_gram60_run0 : Option (Grid 12) := box29424_14_gram60_run0Rows.map Grid.ofRows
private theorem box29424_14_gram60_run0_eq : (box29424_14_gram56_right.bind (run row29424Orientation.signs 32 0xb165a97065b9a0989043962195219421a970a0989281a970a098904390829732913292819421913292815281214021308320a0823240a28432808340814081308420)) = box29424_14_gram60_run0 := by decide +kernel

private def box29424_14_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram60_run0.bind (run row29424Orientation.signs 1 0xb165))).map Grid.toRows)
private def box29424_14_gram60_run32 : Option (Grid 12) := box29424_14_gram60_run32Rows.map Grid.ofRows
private theorem box29424_14_gram60_run32_eq : (box29424_14_gram60_run0.bind (run row29424Orientation.signs 1 0xb165)) = box29424_14_gram60_run32 := by decide +kernel

private theorem box29424_14_gram60_run : box29424_14_gram56_right.bind (run row29424Orientation.signs 33 0xb165a97065b9a0989043962195219421a970a0989281a970a098904390829732913292819421913292815281214021308320a0823240a28432808340814081308420) = box29424_14_gram60_run32 :=
  run_from_eq row29424Orientation.signs 32 1 0xb165a97065b9a0989043962195219421a970a0989281a970a098904390829732913292819421913292815281214021308320a0823240a28432808340814081308420 box29424_14_gram60_run0_eq (box29424_14_gram60_run32_eq)

private def box29424_14_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram60_run32 0 0 2 4 (-110934113903508) false).map Grid.toRows)
private def box29424_14_gram60_left : Option (Grid 12) := box29424_14_gram60_leftRows.map Grid.ofRows
private theorem box29424_14_gram60_left_eq : splitChild? row29424Orientation.signs box29424_14_gram60_run32 0 0 2 4 (-110934113903508) false = box29424_14_gram60_left := by decide +kernel

private def box29424_14_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram60_run32 0 0 2 4 (-110934113903508) true).map Grid.toRows)
private def box29424_14_gram60_right : Option (Grid 12) := box29424_14_gram60_rightRows.map Grid.ofRows
private theorem box29424_14_gram60_right_eq : splitChild? row29424Orientation.signs box29424_14_gram60_run32 0 0 2 4 (-110934113903508) true = box29424_14_gram60_right := by decide +kernel

private def box29424_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram60_left.bind (run row29424Orientation.signs 32 0xb291b261923191b6b196b1a56174ba73b763b392716291329281b26196216321a37073408130a398a198a098b396b196617483929672b762716270627642604297329132903292816031962163213240814021408420))).map Grid.toRows)
private def box29424_14_gram61_run0 : Option (Grid 12) := box29424_14_gram61_run0Rows.map Grid.ofRows
private theorem box29424_14_gram61_run0_eq : (box29424_14_gram60_left.bind (run row29424Orientation.signs 32 0xb291b261923191b6b196b1a56174ba73b763b392716291329281b26196216321a37073408130a398a198a098b396b196617483929672b762716270627642604297329132903292816031962163213240814021408420)) = box29424_14_gram61_run0 := by decide +kernel

private def box29424_14_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram61_run0.bind (run row29424Orientation.signs 11 0xb291b261923191b6b196b1a56174ba73b763b3927162))).map Grid.toRows)
private def box29424_14_gram61_run32 : Option (Grid 12) := box29424_14_gram61_run32Rows.map Grid.ofRows
private theorem box29424_14_gram61_run32_eq : (box29424_14_gram61_run0.bind (run row29424Orientation.signs 11 0xb291b261923191b6b196b1a56174ba73b763b3927162)) = box29424_14_gram61_run32 := by decide +kernel

private theorem box29424_14_gram61_run : box29424_14_gram60_left.bind (run row29424Orientation.signs 43 0xb291b261923191b6b196b1a56174ba73b763b392716291329281b26196216321a37073408130a398a198a098b396b196617483929672b762716270627642604297329132903292816031962163213240814021408420) = box29424_14_gram61_run32 :=
  run_from_eq row29424Orientation.signs 32 11 0xb291b261923191b6b196b1a56174ba73b763b392716291329281b26196216321a37073408130a398a198a098b396b196617483929672b762716270627642604297329132903292816031962163213240814021408420 box29424_14_gram61_run0_eq (box29424_14_gram61_run32_eq)

def box29424_14_gram61 : Tree 12 := .close 43 0xb291b261923191b6b196b1a56174ba73b763b392716291329281b26196216321a37073408130a398a198a098b396b196617483929672b762716270627642604297329132903292816031962163213240814021408420
private theorem box29424_14_gram61_checked : box29424_14_gram61.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram60_left = true :=
  Tree.checkToFrom_close_eq box29424_14_gram61_run (by decide +kernel)

private def box29424_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram60_right.bind (run row29424Orientation.signs 28 0x91b6b1a56174ba73b763913292819621a37073407140a398a198a098b3967642704291329032968192818621632183403240814021408420))).map Grid.toRows)
private def box29424_14_gram62_run0 : Option (Grid 12) := box29424_14_gram62_run0Rows.map Grid.ofRows
private theorem box29424_14_gram62_run0_eq : (box29424_14_gram60_right.bind (run row29424Orientation.signs 28 0x91b6b1a56174ba73b763913292819621a37073407140a398a198a098b3967642704291329032968192818621632183403240814021408420)) = box29424_14_gram62_run0 := by decide +kernel

private theorem box29424_14_gram62_run : box29424_14_gram60_right.bind (run row29424Orientation.signs 28 0x91b6b1a56174ba73b763913292819621a37073407140a398a198a098b3967642704291329032968192818621632183403240814021408420) = box29424_14_gram62_run0 :=
  box29424_14_gram62_run0_eq

def box29424_14_gram62 : Tree 12 := .close 28 0x91b6b1a56174ba73b763913292819621a37073407140a398a198a098b3967642704291329032968192818621632183403240814021408420
private theorem box29424_14_gram62_checked : box29424_14_gram62.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram60_right = true :=
  Tree.checkToFrom_close_eq box29424_14_gram62_run (by decide +kernel)

def box29424_14_gram60 : Tree 12 := .split 33 0xb165a97065b9a0989043962195219421a970a0989281a970a098904390829732913292819421913292815281214021308320a0823240a28432808340814081308420 2 4 (-110934113903508) box29424_14_gram61 box29424_14_gram62
private theorem box29424_14_gram60_checked : box29424_14_gram60.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram56_right = true :=
  Tree.checkToFrom_split_eq box29424_14_gram60_run box29424_14_gram60_left_eq box29424_14_gram60_right_eq box29424_14_gram61_checked box29424_14_gram62_checked

def box29424_14_gram56 : Tree 12 := .split 12 0x976161745261973173407140764270429681834181408420 0 8 (180239150019098) box29424_14_gram57 box29424_14_gram60
private theorem box29424_14_gram56_checked : box29424_14_gram56.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram50_right = true :=
  Tree.checkToFrom_split_eq box29424_14_gram56_run box29424_14_gram56_left_eq box29424_14_gram56_right_eq box29424_14_gram57_checked box29424_14_gram60_checked

def box29424_14_gram50 : Tree 12 := .split 3 0x847287608130 2 4 (-118916056492828) box29424_14_gram51 box29424_14_gram56
theorem box29424_14_gram50_checked : box29424_14_gram50.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram49_left = true :=
  Tree.checkToFrom_split_eq box29424_14_gram50_run box29424_14_gram50_left_eq box29424_14_gram50_right_eq box29424_14_gram51_checked box29424_14_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
