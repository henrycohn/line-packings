module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_20_gram906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram896_right.bind (run row27686Orientation.signs 2 0x87a175a1))).map Grid.toRows)
private def box27686_20_gram906_run0 : Option (Grid 12) := box27686_20_gram906_run0Rows.map Grid.ofRows
private theorem box27686_20_gram906_run0_eq : (box27686_20_gram896_right.bind (run row27686Orientation.signs 2 0x87a175a1)) = box27686_20_gram906_run0 := by decide +kernel

private theorem box27686_20_gram906_run : box27686_20_gram896_right.bind (run row27686Orientation.signs 2 0x87a175a1) = box27686_20_gram906_run0 :=
  box27686_20_gram906_run0_eq

private def box27686_20_gram906_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram906_run0 0 0 3 7 (76987106416912) false).map Grid.toRows)
private def box27686_20_gram906_left : Option (Grid 12) := box27686_20_gram906_leftRows.map Grid.ofRows
private theorem box27686_20_gram906_left_eq : splitChild? row27686Orientation.signs box27686_20_gram906_run0 0 0 3 7 (76987106416912) false = box27686_20_gram906_left := by decide +kernel

private def box27686_20_gram906_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram906_run0 0 0 3 7 (76987106416912) true).map Grid.toRows)
private def box27686_20_gram906_right : Option (Grid 12) := box27686_20_gram906_rightRows.map Grid.ofRows
private theorem box27686_20_gram906_right_eq : splitChild? row27686Orientation.signs box27686_20_gram906_run0 0 0 3 7 (76987106416912) true = box27686_20_gram906_right := by decide +kernel

private def box27686_20_gram907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram906_left.bind (run row27686Orientation.signs 6 0x97839830807387a181737031))).map Grid.toRows)
private def box27686_20_gram907_run0 : Option (Grid 12) := box27686_20_gram907_run0Rows.map Grid.ofRows
private theorem box27686_20_gram907_run0_eq : (box27686_20_gram906_left.bind (run row27686Orientation.signs 6 0x97839830807387a181737031)) = box27686_20_gram907_run0 := by decide +kernel

private theorem box27686_20_gram907_run : box27686_20_gram906_left.bind (run row27686Orientation.signs 6 0x97839830807387a181737031) = box27686_20_gram907_run0 :=
  box27686_20_gram907_run0_eq

private def box27686_20_gram907_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram907_run0 0 0 1 7 (-35859546445317) false).map Grid.toRows)
private def box27686_20_gram907_left : Option (Grid 12) := box27686_20_gram907_leftRows.map Grid.ofRows
private theorem box27686_20_gram907_left_eq : splitChild? row27686Orientation.signs box27686_20_gram907_run0 0 0 1 7 (-35859546445317) false = box27686_20_gram907_left := by decide +kernel

private def box27686_20_gram907_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram907_run0 0 0 1 7 (-35859546445317) true).map Grid.toRows)
private def box27686_20_gram907_right : Option (Grid 12) := box27686_20_gram907_rightRows.map Grid.ofRows
private theorem box27686_20_gram907_right_eq : splitChild? row27686Orientation.signs box27686_20_gram907_run0 0 0 1 7 (-35859546445317) true = box27686_20_gram907_right := by decide +kernel

private def box27686_20_gram908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram907_left.bind (run row27686Orientation.signs 32 0x918481939183817387a1847184909810719491748193978391838173807387a14081917481939783817387a184a1987197319031849084a7917491738173807387a1a4717031))).map Grid.toRows)
private def box27686_20_gram908_run0 : Option (Grid 12) := box27686_20_gram908_run0Rows.map Grid.ofRows
private theorem box27686_20_gram908_run0_eq : (box27686_20_gram907_left.bind (run row27686Orientation.signs 32 0x918481939183817387a1847184909810719491748193978391838173807387a14081917481939783817387a184a1987197319031849084a7917491738173807387a1a4717031)) = box27686_20_gram908_run0 := by decide +kernel

private def box27686_20_gram908_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram908_run0.bind (run row27686Orientation.signs 3 0x918481939183))).map Grid.toRows)
private def box27686_20_gram908_run32 : Option (Grid 12) := box27686_20_gram908_run32Rows.map Grid.ofRows
private theorem box27686_20_gram908_run32_eq : (box27686_20_gram908_run0.bind (run row27686Orientation.signs 3 0x918481939183)) = box27686_20_gram908_run32 := by decide +kernel

private theorem box27686_20_gram908_run : box27686_20_gram907_left.bind (run row27686Orientation.signs 35 0x918481939183817387a1847184909810719491748193978391838173807387a14081917481939783817387a184a1987197319031849084a7917491738173807387a1a4717031) = box27686_20_gram908_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x918481939183817387a1847184909810719491748193978391838173807387a14081917481939783817387a184a1987197319031849084a7917491738173807387a1a4717031 box27686_20_gram908_run0_eq (box27686_20_gram908_run32_eq)

def box27686_20_gram908 : Tree 12 := .close 35 0x918481939183817387a1847184909810719491748193978391838173807387a14081917481939783817387a184a1987197319031849084a7917491738173807387a1a4717031
private theorem box27686_20_gram908_checked : box27686_20_gram908.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram907_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram908_run (by decide +kernel)

private def box27686_20_gram909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram907_right.bind (run row27686Orientation.signs 20 0x217376536372321021737653321021732130321081732173857153712130321075a1703121303210))).map Grid.toRows)
private def box27686_20_gram909_run0 : Option (Grid 12) := box27686_20_gram909_run0Rows.map Grid.ofRows
private theorem box27686_20_gram909_run0_eq : (box27686_20_gram907_right.bind (run row27686Orientation.signs 20 0x217376536372321021737653321021732130321081732173857153712130321075a1703121303210)) = box27686_20_gram909_run0 := by decide +kernel

private theorem box27686_20_gram909_run : box27686_20_gram907_right.bind (run row27686Orientation.signs 20 0x217376536372321021737653321021732130321081732173857153712130321075a1703121303210) = box27686_20_gram909_run0 :=
  box27686_20_gram909_run0_eq

private def box27686_20_gram909_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram909_run0 0 0 1 10 (58767201607448) false).map Grid.toRows)
private def box27686_20_gram909_left : Option (Grid 12) := box27686_20_gram909_leftRows.map Grid.ofRows
private theorem box27686_20_gram909_left_eq : splitChild? row27686Orientation.signs box27686_20_gram909_run0 0 0 1 10 (58767201607448) false = box27686_20_gram909_left := by decide +kernel

private def box27686_20_gram909_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram909_run0 0 0 1 10 (58767201607448) true).map Grid.toRows)
private def box27686_20_gram909_right : Option (Grid 12) := box27686_20_gram909_rightRows.map Grid.ofRows
private theorem box27686_20_gram909_right_eq : splitChild? row27686Orientation.signs box27686_20_gram909_run0 0 0 1 10 (58767201607448) true = box27686_20_gram909_right := by decide +kernel

private def box27686_20_gram910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram909_left.bind (run row27686Orientation.signs 32 0x98b696749783763287a1867163716451984096b86387618761758673817380736352763287a184a140818490984063875286867385738273817380736352763287a184a1408184909840321063a8a685867385735273817321738073a6536352763287a185a184a15471637153718490321061a5a685857384735273817321737653637287a185a175a1a471a3713210))).map Grid.toRows)
private def box27686_20_gram910_run0 : Option (Grid 12) := box27686_20_gram910_run0Rows.map Grid.ofRows
private theorem box27686_20_gram910_run0_eq : (box27686_20_gram909_left.bind (run row27686Orientation.signs 32 0x98b696749783763287a1867163716451984096b86387618761758673817380736352763287a184a140818490984063875286867385738273817380736352763287a184a1408184909840321063a8a685867385735273817321738073a6536352763287a185a184a15471637153718490321061a5a685857384735273817321737653637287a185a175a1a471a3713210)) = box27686_20_gram910_run0 := by decide +kernel

private def box27686_20_gram910_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram910_run0.bind (run row27686Orientation.signs 32 0x98b696749783763287a1867163716451984096b86387618761758673817380736352763287a184a140818490984063875286867385738273817380736352763287a184a1408184909840321063a8a685))).map Grid.toRows)
private def box27686_20_gram910_run32 : Option (Grid 12) := box27686_20_gram910_run32Rows.map Grid.ofRows
private theorem box27686_20_gram910_run32_eq : (box27686_20_gram910_run0.bind (run row27686Orientation.signs 32 0x98b696749783763287a1867163716451984096b86387618761758673817380736352763287a184a140818490984063875286867385738273817380736352763287a184a1408184909840321063a8a685)) = box27686_20_gram910_run32 := by decide +kernel

private def box27686_20_gram910_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram910_run32.bind (run row27686Orientation.signs 8 0x98b696749783763287a1867163716451))).map Grid.toRows)
private def box27686_20_gram910_run64 : Option (Grid 12) := box27686_20_gram910_run64Rows.map Grid.ofRows
private theorem box27686_20_gram910_run64_eq : (box27686_20_gram910_run32.bind (run row27686Orientation.signs 8 0x98b696749783763287a1867163716451)) = box27686_20_gram910_run64 := by decide +kernel

private theorem box27686_20_gram910_run : box27686_20_gram909_left.bind (run row27686Orientation.signs 72 0x98b696749783763287a1867163716451984096b86387618761758673817380736352763287a184a140818490984063875286867385738273817380736352763287a184a1408184909840321063a8a685867385735273817321738073a6536352763287a185a184a15471637153718490321061a5a685857384735273817321737653637287a185a175a1a471a3713210) = box27686_20_gram910_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x98b696749783763287a1867163716451984096b86387618761758673817380736352763287a184a140818490984063875286867385738273817380736352763287a184a1408184909840321063a8a685867385735273817321738073a6536352763287a185a184a15471637153718490321061a5a685857384735273817321737653637287a185a175a1a471a3713210 box27686_20_gram910_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x98b696749783763287a1867163716451984096b86387618761758673817380736352763287a184a140818490984063875286867385738273817380736352763287a184a1408184909840321063a8a685 box27686_20_gram910_run32_eq (box27686_20_gram910_run64_eq))

def box27686_20_gram910 : Tree 12 := .close 72 0x98b696749783763287a1867163716451984096b86387618761758673817380736352763287a184a140818490984063875286867385738273817380736352763287a184a1408184909840321063a8a685867385735273817321738073a6536352763287a185a184a15471637153718490321061a5a685857384735273817321737653637287a185a175a1a471a3713210
private theorem box27686_20_gram910_checked : box27686_20_gram910.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram909_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram910_run (by decide +kernel)

private def box27686_20_gram911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram909_right.bind (run row27686Orientation.signs 32 0x98b6867396536352763296719541984096b8638761875286857661759174978386738273917380736352763287a185a184a140818490984063875286978386738573827381736352763287a184a1408184909840321063a886a5a68585735273817321738073a653635287a185a184a1547153718490321084a7527381732173637287a175a1a471a3713210))).map Grid.toRows)
private def box27686_20_gram911_run0 : Option (Grid 12) := box27686_20_gram911_run0Rows.map Grid.ofRows
private theorem box27686_20_gram911_run0_eq : (box27686_20_gram909_right.bind (run row27686Orientation.signs 32 0x98b6867396536352763296719541984096b8638761875286857661759174978386738273917380736352763287a185a184a140818490984063875286978386738573827381736352763287a184a1408184909840321063a886a5a68585735273817321738073a653635287a185a184a1547153718490321084a7527381732173637287a175a1a471a3713210)) = box27686_20_gram911_run0 := by decide +kernel

private def box27686_20_gram911_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram911_run0.bind (run row27686Orientation.signs 32 0x98b6867396536352763296719541984096b8638761875286857661759174978386738273917380736352763287a185a184a140818490984063875286978386738573827381736352763287a1))).map Grid.toRows)
private def box27686_20_gram911_run32 : Option (Grid 12) := box27686_20_gram911_run32Rows.map Grid.ofRows
private theorem box27686_20_gram911_run32_eq : (box27686_20_gram911_run0.bind (run row27686Orientation.signs 32 0x98b6867396536352763296719541984096b8638761875286857661759174978386738273917380736352763287a185a184a140818490984063875286978386738573827381736352763287a1)) = box27686_20_gram911_run32 := by decide +kernel

private def box27686_20_gram911_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram911_run32.bind (run row27686Orientation.signs 6 0x98b686739653635276329671))).map Grid.toRows)
private def box27686_20_gram911_run64 : Option (Grid 12) := box27686_20_gram911_run64Rows.map Grid.ofRows
private theorem box27686_20_gram911_run64_eq : (box27686_20_gram911_run32.bind (run row27686Orientation.signs 6 0x98b686739653635276329671)) = box27686_20_gram911_run64 := by decide +kernel

private theorem box27686_20_gram911_run : box27686_20_gram909_right.bind (run row27686Orientation.signs 70 0x98b6867396536352763296719541984096b8638761875286857661759174978386738273917380736352763287a185a184a140818490984063875286978386738573827381736352763287a184a1408184909840321063a886a5a68585735273817321738073a653635287a185a184a1547153718490321084a7527381732173637287a175a1a471a3713210) = box27686_20_gram911_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x98b6867396536352763296719541984096b8638761875286857661759174978386738273917380736352763287a185a184a140818490984063875286978386738573827381736352763287a184a1408184909840321063a886a5a68585735273817321738073a653635287a185a184a1547153718490321084a7527381732173637287a175a1a471a3713210 box27686_20_gram911_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x98b6867396536352763296719541984096b8638761875286857661759174978386738273917380736352763287a185a184a140818490984063875286978386738573827381736352763287a1 box27686_20_gram911_run32_eq (box27686_20_gram911_run64_eq))

def box27686_20_gram911 : Tree 12 := .close 70 0x98b6867396536352763296719541984096b8638761875286857661759174978386738273917380736352763287a185a184a140818490984063875286978386738573827381736352763287a184a1408184909840321063a886a5a68585735273817321738073a653635287a185a184a1547153718490321084a7527381732173637287a175a1a471a3713210
private theorem box27686_20_gram911_checked : box27686_20_gram911.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram909_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram911_run (by decide +kernel)

def box27686_20_gram909 : Tree 12 := .split 20 0x217376536372321021737653321021732130321081732173857153712130321075a1703121303210 1 10 (58767201607448) box27686_20_gram910 box27686_20_gram911
private theorem box27686_20_gram909_checked : box27686_20_gram909.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram907_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram909_run box27686_20_gram909_left_eq box27686_20_gram909_right_eq box27686_20_gram910_checked box27686_20_gram911_checked

def box27686_20_gram907 : Tree 12 := .split 6 0x97839830807387a181737031 1 7 (-35859546445317) box27686_20_gram908 box27686_20_gram909
private theorem box27686_20_gram907_checked : box27686_20_gram907.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram906_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram907_run box27686_20_gram907_left_eq box27686_20_gram907_right_eq box27686_20_gram908_checked box27686_20_gram909_checked

private def box27686_20_gram912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram906_right.bind (run row27686Orientation.signs 7 0x9783765363723270983080737031))).map Grid.toRows)
private def box27686_20_gram912_run0 : Option (Grid 12) := box27686_20_gram912_run0Rows.map Grid.ofRows
private theorem box27686_20_gram912_run0_eq : (box27686_20_gram906_right.bind (run row27686Orientation.signs 7 0x9783765363723270983080737031)) = box27686_20_gram912_run0 := by decide +kernel

private theorem box27686_20_gram912_run : box27686_20_gram906_right.bind (run row27686Orientation.signs 7 0x9783765363723270983080737031) = box27686_20_gram912_run0 :=
  box27686_20_gram912_run0_eq

private def box27686_20_gram912_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram912_run0 0 0 1 7 (-35859546445317) false).map Grid.toRows)
private def box27686_20_gram912_left : Option (Grid 12) := box27686_20_gram912_leftRows.map Grid.ofRows
private theorem box27686_20_gram912_left_eq : splitChild? row27686Orientation.signs box27686_20_gram912_run0 0 0 1 7 (-35859546445317) false = box27686_20_gram912_left := by decide +kernel

private def box27686_20_gram912_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram912_run0 0 0 1 7 (-35859546445317) true).map Grid.toRows)
private def box27686_20_gram912_right : Option (Grid 12) := box27686_20_gram912_rightRows.map Grid.ofRows
private theorem box27686_20_gram912_right_eq : splitChild? row27686Orientation.signs box27686_20_gram912_run0 0 0 1 7 (-35859546445317) true = box27686_20_gram912_right := by decide +kernel

private def box27686_20_gram913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram912_left.bind (run row27686Orientation.signs 32 0x87a18791974171949174819397839183817387a19731873198409174849381939783918381738073984387a184a198714371973184a743a791749173817387a1a471a3717031))).map Grid.toRows)
private def box27686_20_gram913_run0 : Option (Grid 12) := box27686_20_gram913_run0Rows.map Grid.ofRows
private theorem box27686_20_gram913_run0_eq : (box27686_20_gram912_left.bind (run row27686Orientation.signs 32 0x87a18791974171949174819397839183817387a19731873198409174849381939783918381738073984387a184a198714371973184a743a791749173817387a1a471a3717031)) = box27686_20_gram913_run0 := by decide +kernel

private def box27686_20_gram913_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram913_run0.bind (run row27686Orientation.signs 3 0x87a187919741))).map Grid.toRows)
private def box27686_20_gram913_run32 : Option (Grid 12) := box27686_20_gram913_run32Rows.map Grid.ofRows
private theorem box27686_20_gram913_run32_eq : (box27686_20_gram913_run0.bind (run row27686Orientation.signs 3 0x87a187919741)) = box27686_20_gram913_run32 := by decide +kernel

private theorem box27686_20_gram913_run : box27686_20_gram912_left.bind (run row27686Orientation.signs 35 0x87a18791974171949174819397839183817387a19731873198409174849381939783918381738073984387a184a198714371973184a743a791749173817387a1a471a3717031) = box27686_20_gram913_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x87a18791974171949174819397839183817387a19731873198409174849381939783918381738073984387a184a198714371973184a743a791749173817387a1a471a3717031 box27686_20_gram913_run0_eq (box27686_20_gram913_run32_eq)

def box27686_20_gram913 : Tree 12 := .close 35 0x87a18791974171949174819397839183817387a19731873198409174849381939783918381738073984387a184a198714371973184a743a791749173817387a1a471a3717031
private theorem box27686_20_gram913_checked : box27686_20_gram913.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram912_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram913_run (by decide +kernel)

private def box27686_20_gram914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram912_right.bind (run row27686Orientation.signs 4 0x3270817360727031))).map Grid.toRows)
private def box27686_20_gram914_run0 : Option (Grid 12) := box27686_20_gram914_run0Rows.map Grid.ofRows
private theorem box27686_20_gram914_run0_eq : (box27686_20_gram912_right.bind (run row27686Orientation.signs 4 0x3270817360727031)) = box27686_20_gram914_run0 := by decide +kernel

private theorem box27686_20_gram914_run : box27686_20_gram912_right.bind (run row27686Orientation.signs 4 0x3270817360727031) = box27686_20_gram914_run0 :=
  box27686_20_gram914_run0_eq

private def box27686_20_gram914_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram914_run0 0 0 1 10 (58767201607448) false).map Grid.toRows)
private def box27686_20_gram914_left : Option (Grid 12) := box27686_20_gram914_leftRows.map Grid.ofRows
private theorem box27686_20_gram914_left_eq : splitChild? row27686Orientation.signs box27686_20_gram914_run0 0 0 1 10 (58767201607448) false = box27686_20_gram914_left := by decide +kernel

private def box27686_20_gram914_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram914_run0 0 0 1 10 (58767201607448) true).map Grid.toRows)
private def box27686_20_gram914_right : Option (Grid 12) := box27686_20_gram914_rightRows.map Grid.ofRows
private theorem box27686_20_gram914_right_eq : splitChild? row27686Orientation.signs box27686_20_gram914_run0 0 0 1 10 (58767201607448) true = box27686_20_gram914_right := by decide +kernel

private def box27686_20_gram915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram914_left.bind (run row27686Orientation.signs 30 0x849064a5a6859783807387a185a184a1408181738073a653765387a184a1857384738173637287a153716451849043a76175765375a154a1a471a371))).map Grid.toRows)
private def box27686_20_gram915_run0 : Option (Grid 12) := box27686_20_gram915_run0Rows.map Grid.ofRows
private theorem box27686_20_gram915_run0_eq : (box27686_20_gram914_left.bind (run row27686Orientation.signs 30 0x849064a5a6859783807387a185a184a1408181738073a653765387a184a1857384738173637287a153716451849043a76175765375a154a1a471a371)) = box27686_20_gram915_run0 := by decide +kernel

private theorem box27686_20_gram915_run : box27686_20_gram914_left.bind (run row27686Orientation.signs 30 0x849064a5a6859783807387a185a184a1408181738073a653765387a184a1857384738173637287a153716451849043a76175765375a154a1a471a371) = box27686_20_gram915_run0 :=
  box27686_20_gram915_run0_eq

private def box27686_20_gram915_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram915_run0 0 0 3 7 (82927099768930) false).map Grid.toRows)
private def box27686_20_gram915_left : Option (Grid 12) := box27686_20_gram915_leftRows.map Grid.ofRows
private theorem box27686_20_gram915_left_eq : splitChild? row27686Orientation.signs box27686_20_gram915_run0 0 0 3 7 (82927099768930) false = box27686_20_gram915_left := by decide +kernel

private def box27686_20_gram915_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram915_run0 0 0 3 7 (82927099768930) true).map Grid.toRows)
private def box27686_20_gram915_right : Option (Grid 12) := box27686_20_gram915_rightRows.map Grid.ofRows
private theorem box27686_20_gram915_right_eq : splitChild? row27686Orientation.signs box27686_20_gram915_run0 0 0 3 7 (82927099768930) true = box27686_20_gram915_right := by decide +kernel

private def box27686_20_gram916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram915_left.bind (run row27686Orientation.signs 32 0x928798b692b682b6b286b2858265978386735263965392536352763287a1954196b86387b586528691838673827381736352763287a185a16370984063a860875286a68586738573827381738073a6536352763287a185a184a140816370327063a8a6858573527391738173a65363726072a3715371703132708640))).map Grid.toRows)
private def box27686_20_gram916_run0 : Option (Grid 12) := box27686_20_gram916_run0Rows.map Grid.ofRows
private theorem box27686_20_gram916_run0_eq : (box27686_20_gram915_left.bind (run row27686Orientation.signs 32 0x928798b692b682b6b286b2858265978386735263965392536352763287a1954196b86387b586528691838673827381736352763287a185a16370984063a860875286a68586738573827381738073a6536352763287a185a184a140816370327063a8a6858573527391738173a65363726072a3715371703132708640)) = box27686_20_gram916_run0 := by decide +kernel

private def box27686_20_gram916_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram916_run0.bind (run row27686Orientation.signs 30 0x928798b692b682b6b286b2858265978386735263965392536352763287a1954196b86387b586528691838673827381736352763287a185a163709840))).map Grid.toRows)
private def box27686_20_gram916_run32 : Option (Grid 12) := box27686_20_gram916_run32Rows.map Grid.ofRows
private theorem box27686_20_gram916_run32_eq : (box27686_20_gram916_run0.bind (run row27686Orientation.signs 30 0x928798b692b682b6b286b2858265978386735263965392536352763287a1954196b86387b586528691838673827381736352763287a185a163709840)) = box27686_20_gram916_run32 := by decide +kernel

private theorem box27686_20_gram916_run : box27686_20_gram915_left.bind (run row27686Orientation.signs 62 0x928798b692b682b6b286b2858265978386735263965392536352763287a1954196b86387b586528691838673827381736352763287a185a16370984063a860875286a68586738573827381738073a6536352763287a185a184a140816370327063a8a6858573527391738173a65363726072a3715371703132708640) = box27686_20_gram916_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x928798b692b682b6b286b2858265978386735263965392536352763287a1954196b86387b586528691838673827381736352763287a185a16370984063a860875286a68586738573827381738073a6536352763287a185a184a140816370327063a8a6858573527391738173a65363726072a3715371703132708640 box27686_20_gram916_run0_eq (box27686_20_gram916_run32_eq)

def box27686_20_gram916 : Tree 12 := .close 62 0x928798b692b682b6b286b2858265978386735263965392536352763287a1954196b86387b586528691838673827381736352763287a185a16370984063a860875286a68586738573827381738073a6536352763287a185a184a140816370327063a8a6858573527391738173a65363726072a3715371703132708640
private theorem box27686_20_gram916_checked : box27686_20_gram916.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram915_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram916_run (by decide +kernel)

private def box27686_20_gram917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram915_right.bind (run row27686Orientation.signs 32 0x31203287218782b6b285b253b5865286867382737632637063876087763287a1637032708640b3a863a864a5a6858573527381738073a65376536072a371703163708640))).map Grid.toRows)
private def box27686_20_gram917_run0 : Option (Grid 12) := box27686_20_gram917_run0Rows.map Grid.ofRows
private theorem box27686_20_gram917_run0_eq : (box27686_20_gram915_right.bind (run row27686Orientation.signs 32 0x31203287218782b6b285b253b5865286867382737632637063876087763287a1637032708640b3a863a864a5a6858573527381738073a65376536072a371703163708640)) = box27686_20_gram917_run0 := by decide +kernel

private def box27686_20_gram917_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram917_run0.bind (run row27686Orientation.signs 2 0x31203287))).map Grid.toRows)
private def box27686_20_gram917_run32 : Option (Grid 12) := box27686_20_gram917_run32Rows.map Grid.ofRows
private theorem box27686_20_gram917_run32_eq : (box27686_20_gram917_run0.bind (run row27686Orientation.signs 2 0x31203287)) = box27686_20_gram917_run32 := by decide +kernel

private theorem box27686_20_gram917_run : box27686_20_gram915_right.bind (run row27686Orientation.signs 34 0x31203287218782b6b285b253b5865286867382737632637063876087763287a1637032708640b3a863a864a5a6858573527381738073a65376536072a371703163708640) = box27686_20_gram917_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x31203287218782b6b285b253b5865286867382737632637063876087763287a1637032708640b3a863a864a5a6858573527381738073a65376536072a371703163708640 box27686_20_gram917_run0_eq (box27686_20_gram917_run32_eq)

def box27686_20_gram917 : Tree 12 := .close 34 0x31203287218782b6b285b253b5865286867382737632637063876087763287a1637032708640b3a863a864a5a6858573527381738073a65376536072a371703163708640
private theorem box27686_20_gram917_checked : box27686_20_gram917.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram915_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram917_run (by decide +kernel)

def box27686_20_gram915 : Tree 12 := .split 30 0x849064a5a6859783807387a185a184a1408181738073a653765387a184a1857384738173637287a153716451849043a76175765375a154a1a471a371 3 7 (82927099768930) box27686_20_gram916 box27686_20_gram917
private theorem box27686_20_gram915_checked : box27686_20_gram915.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram914_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram915_run box27686_20_gram915_left_eq box27686_20_gram915_right_eq box27686_20_gram916_checked box27686_20_gram917_checked

private def box27686_20_gram918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram914_right.bind (run row27686Orientation.signs 11 0x84a184a78173637287a18173765387a175a154a1a471))).map Grid.toRows)
private def box27686_20_gram918_run0 : Option (Grid 12) := box27686_20_gram918_run0Rows.map Grid.ofRows
private theorem box27686_20_gram918_run0_eq : (box27686_20_gram914_right.bind (run row27686Orientation.signs 11 0x84a184a78173637287a18173765387a175a154a1a471)) = box27686_20_gram918_run0 := by decide +kernel

private theorem box27686_20_gram918_run : box27686_20_gram914_right.bind (run row27686Orientation.signs 11 0x84a184a78173637287a18173765387a175a154a1a471) = box27686_20_gram918_run0 :=
  box27686_20_gram918_run0_eq

private def box27686_20_gram918_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram918_run0 0 0 3 7 (82927099768930) false).map Grid.toRows)
private def box27686_20_gram918_left : Option (Grid 12) := box27686_20_gram918_leftRows.map Grid.ofRows
private theorem box27686_20_gram918_left_eq : splitChild? row27686Orientation.signs box27686_20_gram918_run0 0 0 3 7 (82927099768930) false = box27686_20_gram918_left := by decide +kernel

private def box27686_20_gram918_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram918_run0 0 0 3 7 (82927099768930) true).map Grid.toRows)
private def box27686_20_gram918_right : Option (Grid 12) := box27686_20_gram918_rightRows.map Grid.ofRows
private theorem box27686_20_gram918_right_eq : splitChild? row27686Orientation.signs box27686_20_gram918_run0 0 0 3 7 (82927099768930) true = box27686_20_gram918_right := by decide +kernel

private def box27686_20_gram919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram918_left.bind (run row27686Orientation.signs 32 0x928798b692b682b6b286b285826597838673965392536352763287a196719541984096b86387b586528661759183867385738273917381736352763287a185a184a140818490984063a8528686a5a68597838573827381738073a653635287a185a184a1408185718490327098405273817380734081a3715371703184903270))).map Grid.toRows)
private def box27686_20_gram919_run0 : Option (Grid 12) := box27686_20_gram919_run0Rows.map Grid.ofRows
private theorem box27686_20_gram919_run0_eq : (box27686_20_gram918_left.bind (run row27686Orientation.signs 32 0x928798b692b682b6b286b285826597838673965392536352763287a196719541984096b86387b586528661759183867385738273917381736352763287a185a184a140818490984063a8528686a5a68597838573827381738073a653635287a185a184a1408185718490327098405273817380734081a3715371703184903270)) = box27686_20_gram919_run0 := by decide +kernel

private def box27686_20_gram919_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram919_run0.bind (run row27686Orientation.signs 32 0x928798b692b682b6b286b285826597838673965392536352763287a196719541984096b86387b586528661759183867385738273917381736352763287a185a1))).map Grid.toRows)
private def box27686_20_gram919_run32 : Option (Grid 12) := box27686_20_gram919_run32Rows.map Grid.ofRows
private theorem box27686_20_gram919_run32_eq : (box27686_20_gram919_run0.bind (run row27686Orientation.signs 32 0x928798b692b682b6b286b285826597838673965392536352763287a196719541984096b86387b586528661759183867385738273917381736352763287a185a1)) = box27686_20_gram919_run32 := by decide +kernel

private theorem box27686_20_gram919_run : box27686_20_gram918_left.bind (run row27686Orientation.signs 64 0x928798b692b682b6b286b285826597838673965392536352763287a196719541984096b86387b586528661759183867385738273917381736352763287a185a184a140818490984063a8528686a5a68597838573827381738073a653635287a185a184a1408185718490327098405273817380734081a3715371703184903270) = box27686_20_gram919_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x928798b692b682b6b286b285826597838673965392536352763287a196719541984096b86387b586528661759183867385738273917381736352763287a185a184a140818490984063a8528686a5a68597838573827381738073a653635287a185a184a1408185718490327098405273817380734081a3715371703184903270 box27686_20_gram919_run0_eq (box27686_20_gram919_run32_eq)

def box27686_20_gram919 : Tree 12 := .close 64 0x928798b692b682b6b286b285826597838673965392536352763287a196719541984096b86387b586528661759183867385738273917381736352763287a185a184a140818490984063a8528686a5a68597838573827381738073a653635287a185a184a1408185718490327098405273817380734081a3715371703184903270
private theorem box27686_20_gram919_checked : box27686_20_gram919.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram918_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram919_run (by decide +kernel)

private def box27686_20_gram920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram918_right.bind (run row27686Orientation.signs 32 0x409898b6867396536352763287a184a140819541984096b8638752869183867385738273817380736352763287a185a184a198406387528686738573827381736352763287a184a1408163a85286a68586738573827381738073a653635287a185a184a1637176218490984061a5a685857352739173817321738073a6537653635287a185a13270978385735273817387a14081a37153717031))).map Grid.toRows)
private def box27686_20_gram920_run0 : Option (Grid 12) := box27686_20_gram920_run0Rows.map Grid.ofRows
private theorem box27686_20_gram920_run0_eq : (box27686_20_gram918_right.bind (run row27686Orientation.signs 32 0x409898b6867396536352763287a184a140819541984096b8638752869183867385738273817380736352763287a185a184a198406387528686738573827381736352763287a184a1408163a85286a68586738573827381738073a653635287a185a184a1637176218490984061a5a685857352739173817321738073a6537653635287a185a13270978385735273817387a14081a37153717031)) = box27686_20_gram920_run0 := by decide +kernel

private def box27686_20_gram920_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram920_run0.bind (run row27686Orientation.signs 32 0x409898b6867396536352763287a184a140819541984096b8638752869183867385738273817380736352763287a185a184a198406387528686738573827381736352763287a184a1408163a85286a68586738573827381738073))).map Grid.toRows)
private def box27686_20_gram920_run32 : Option (Grid 12) := box27686_20_gram920_run32Rows.map Grid.ofRows
private theorem box27686_20_gram920_run32_eq : (box27686_20_gram920_run0.bind (run row27686Orientation.signs 32 0x409898b6867396536352763287a184a140819541984096b8638752869183867385738273817380736352763287a185a184a198406387528686738573827381736352763287a184a1408163a85286a68586738573827381738073)) = box27686_20_gram920_run32 := by decide +kernel

private def box27686_20_gram920_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram920_run32.bind (run row27686Orientation.signs 13 0x409898b6867396536352763287a184a140819541984096b86387))).map Grid.toRows)
private def box27686_20_gram920_run64 : Option (Grid 12) := box27686_20_gram920_run64Rows.map Grid.ofRows
private theorem box27686_20_gram920_run64_eq : (box27686_20_gram920_run32.bind (run row27686Orientation.signs 13 0x409898b6867396536352763287a184a140819541984096b86387)) = box27686_20_gram920_run64 := by decide +kernel

private theorem box27686_20_gram920_run : box27686_20_gram918_right.bind (run row27686Orientation.signs 77 0x409898b6867396536352763287a184a140819541984096b8638752869183867385738273817380736352763287a185a184a198406387528686738573827381736352763287a184a1408163a85286a68586738573827381738073a653635287a185a184a1637176218490984061a5a685857352739173817321738073a6537653635287a185a13270978385735273817387a14081a37153717031) = box27686_20_gram920_run64 :=
  run_from_eq row27686Orientation.signs 32 45 0x409898b6867396536352763287a184a140819541984096b8638752869183867385738273817380736352763287a185a184a198406387528686738573827381736352763287a184a1408163a85286a68586738573827381738073a653635287a185a184a1637176218490984061a5a685857352739173817321738073a6537653635287a185a13270978385735273817387a14081a37153717031 box27686_20_gram920_run0_eq (run_from_eq row27686Orientation.signs 32 13 0x409898b6867396536352763287a184a140819541984096b8638752869183867385738273817380736352763287a185a184a198406387528686738573827381736352763287a184a1408163a85286a68586738573827381738073 box27686_20_gram920_run32_eq (box27686_20_gram920_run64_eq))

def box27686_20_gram920 : Tree 12 := .close 77 0x409898b6867396536352763287a184a140819541984096b8638752869183867385738273817380736352763287a185a184a198406387528686738573827381736352763287a184a1408163a85286a68586738573827381738073a653635287a185a184a1637176218490984061a5a685857352739173817321738073a6537653635287a185a13270978385735273817387a14081a37153717031
private theorem box27686_20_gram920_checked : box27686_20_gram920.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram918_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram920_run (by decide +kernel)

def box27686_20_gram918 : Tree 12 := .split 11 0x84a184a78173637287a18173765387a175a154a1a471 3 7 (82927099768930) box27686_20_gram919 box27686_20_gram920
private theorem box27686_20_gram918_checked : box27686_20_gram918.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram914_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram918_run box27686_20_gram918_left_eq box27686_20_gram918_right_eq box27686_20_gram919_checked box27686_20_gram920_checked

def box27686_20_gram914 : Tree 12 := .split 4 0x3270817360727031 1 10 (58767201607448) box27686_20_gram915 box27686_20_gram918
private theorem box27686_20_gram914_checked : box27686_20_gram914.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram912_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram914_run box27686_20_gram914_left_eq box27686_20_gram914_right_eq box27686_20_gram915_checked box27686_20_gram918_checked

def box27686_20_gram912 : Tree 12 := .split 7 0x9783765363723270983080737031 1 7 (-35859546445317) box27686_20_gram913 box27686_20_gram914
private theorem box27686_20_gram912_checked : box27686_20_gram912.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram906_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram912_run box27686_20_gram912_left_eq box27686_20_gram912_right_eq box27686_20_gram913_checked box27686_20_gram914_checked

def box27686_20_gram906 : Tree 12 := .split 2 0x87a175a1 3 7 (76987106416912) box27686_20_gram907 box27686_20_gram912
theorem box27686_20_gram906_checked : box27686_20_gram906.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram896_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram906_run box27686_20_gram906_left_eq box27686_20_gram906_right_eq box27686_20_gram907_checked box27686_20_gram912_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
