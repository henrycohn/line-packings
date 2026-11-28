module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

/-! # Gram checks for row 30328 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_25_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram166_left.bind (run row30328Orientation.signs 11 0xa07272a0a07272a071a5a072a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_25_gram167_run0 : Option (Grid 12) := box30328_25_gram167_run0Rows.map Grid.ofRows
private theorem box30328_25_gram167_run0_eq : (box30328_25_gram166_left.bind (run row30328Orientation.signs 11 0xa07272a0a07272a071a5a072a05172b5a1b5b2a5ba75)) = box30328_25_gram167_run0 := by decide +kernel

private theorem box30328_25_gram167_run : box30328_25_gram166_left.bind (run row30328Orientation.signs 11 0xa07272a0a07272a071a5a072a05172b5a1b5b2a5ba75) = box30328_25_gram167_run0 :=
  box30328_25_gram167_run0_eq

private def box30328_25_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram167_run0 0 0 0 5 (140544712837054) false).map Grid.toRows)
private def box30328_25_gram167_left : Option (Grid 12) := box30328_25_gram167_leftRows.map Grid.ofRows
private theorem box30328_25_gram167_left_eq : splitChild? row30328Orientation.signs box30328_25_gram167_run0 0 0 0 5 (140544712837054) false = box30328_25_gram167_left := by decide +kernel

private def box30328_25_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram167_run0 0 0 0 5 (140544712837054) true).map Grid.toRows)
private def box30328_25_gram167_right : Option (Grid 12) := box30328_25_gram167_rightRows.map Grid.ofRows
private theorem box30328_25_gram167_right_eq : splitChild? row30328Orientation.signs box30328_25_gram167_run0 0 0 0 5 (140544712837054) true = box30328_25_gram167_right := by decide +kernel

private def box30328_25_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram167_left.bind (run row30328Orientation.signs 32 0xba7071a5b0a5a072a051a12072b5a072b052b27171b072a0712072b5b2a571a5b0a5a072b052b271a05172a0ba70a120712072b5b2a571a5b0a5a072b052a05172a0ba7072b5a1b5b2a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b052a051ba70a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a07272a0ba70b0a5b052a0512150))).map Grid.toRows)
private def box30328_25_gram168_run0 : Option (Grid 12) := box30328_25_gram168_run0Rows.map Grid.ofRows
private theorem box30328_25_gram168_run0_eq : (box30328_25_gram167_left.bind (run row30328Orientation.signs 32 0xba7071a5b0a5a072a051a12072b5a072b052b27171b072a0712072b5b2a571a5b0a5a072b052b271a05172a0ba70a120712072b5b2a571a5b0a5a072b052a05172a0ba7072b5a1b5b2a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b052a051ba70a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a07272a0ba70b0a5b052a0512150)) = box30328_25_gram168_run0 := by decide +kernel

private def box30328_25_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram168_run0.bind (run row30328Orientation.signs 32 0xba7071a5b0a5a072a051a12072b5a072b052b27171b072a0712072b5b2a571a5b0a5a072b052b271a05172a0ba70a120712072b5b2a571a5b0a5a072b052a05172a0ba7072b5a1b5b2a5a072b052a05172a0ba7072b5a1b5))).map Grid.toRows)
private def box30328_25_gram168_run32 : Option (Grid 12) := box30328_25_gram168_run32Rows.map Grid.ofRows
private theorem box30328_25_gram168_run32_eq : (box30328_25_gram168_run0.bind (run row30328Orientation.signs 32 0xba7071a5b0a5a072a051a12072b5a072b052b27171b072a0712072b5b2a571a5b0a5a072b052b271a05172a0ba70a120712072b5b2a571a5b0a5a072b052a05172a0ba7072b5a1b5b2a5a072b052a05172a0ba7072b5a1b5)) = box30328_25_gram168_run32 := by decide +kernel

private def box30328_25_gram168_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram168_run32.bind (run row30328Orientation.signs 12 0xba7071a5b0a5a072a051a12072b5a072b052b27171b072a0))).map Grid.toRows)
private def box30328_25_gram168_run64 : Option (Grid 12) := box30328_25_gram168_run64Rows.map Grid.ofRows
private theorem box30328_25_gram168_run64_eq : (box30328_25_gram168_run32.bind (run row30328Orientation.signs 12 0xba7071a5b0a5a072a051a12072b5a072b052b27171b072a0)) = box30328_25_gram168_run64 := by decide +kernel

private theorem box30328_25_gram168_run : box30328_25_gram167_left.bind (run row30328Orientation.signs 76 0xba7071a5b0a5a072a051a12072b5a072b052b27171b072a0712072b5b2a571a5b0a5a072b052b271a05172a0ba70a120712072b5b2a571a5b0a5a072b052a05172a0ba7072b5a1b5b2a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b052a051ba70a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a07272a0ba70b0a5b052a0512150) = box30328_25_gram168_run64 :=
  run_from_eq row30328Orientation.signs 32 44 0xba7071a5b0a5a072a051a12072b5a072b052b27171b072a0712072b5b2a571a5b0a5a072b052b271a05172a0ba70a120712072b5b2a571a5b0a5a072b052a05172a0ba7072b5a1b5b2a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b052a051ba70a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a07272a0ba70b0a5b052a0512150 box30328_25_gram168_run0_eq (run_from_eq row30328Orientation.signs 32 12 0xba7071a5b0a5a072a051a12072b5a072b052b27171b072a0712072b5b2a571a5b0a5a072b052b271a05172a0ba70a120712072b5b2a571a5b0a5a072b052a05172a0ba7072b5a1b5b2a5a072b052a05172a0ba7072b5a1b5 box30328_25_gram168_run32_eq (box30328_25_gram168_run64_eq))

private def box30328_25_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram168_run64 0 0 0 7 (49816930048273) false).map Grid.toRows)
private def box30328_25_gram168_left : Option (Grid 12) := box30328_25_gram168_leftRows.map Grid.ofRows
private theorem box30328_25_gram168_left_eq : splitChild? row30328Orientation.signs box30328_25_gram168_run64 0 0 0 7 (49816930048273) false = box30328_25_gram168_left := by decide +kernel

private def box30328_25_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram168_run64 0 0 0 7 (49816930048273) true).map Grid.toRows)
private def box30328_25_gram168_right : Option (Grid 12) := box30328_25_gram168_rightRows.map Grid.ofRows
private theorem box30328_25_gram168_right_eq : splitChild? row30328Orientation.signs box30328_25_gram168_run64 0 0 0 7 (49816930048273) true = box30328_25_gram168_right := by decide +kernel

private def box30328_25_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram168_left.bind (run row30328Orientation.signs 7 0x70a5a075a072507275a072a0a270))).map Grid.toRows)
private def box30328_25_gram169_run0 : Option (Grid 12) := box30328_25_gram169_run0Rows.map Grid.ofRows
private theorem box30328_25_gram169_run0_eq : (box30328_25_gram168_left.bind (run row30328Orientation.signs 7 0x70a5a075a072507275a072a0a270)) = box30328_25_gram169_run0 := by decide +kernel

private theorem box30328_25_gram169_run : box30328_25_gram168_left.bind (run row30328Orientation.signs 7 0x70a5a075a072507275a072a0a270) = box30328_25_gram169_run0 :=
  box30328_25_gram169_run0_eq

def box30328_25_gram169 : Tree 12 := .close 7 0x70a5a075a072507275a072a0a270
private theorem box30328_25_gram169_checked : box30328_25_gram169.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram168_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram169_run (by decide +kernel)

private def box30328_25_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram168_right.bind (run row30328Orientation.signs 8 0xb07171b0b2a0a370a072b07171b072a0))).map Grid.toRows)
private def box30328_25_gram170_run0 : Option (Grid 12) := box30328_25_gram170_run0Rows.map Grid.ofRows
private theorem box30328_25_gram170_run0_eq : (box30328_25_gram168_right.bind (run row30328Orientation.signs 8 0xb07171b0b2a0a370a072b07171b072a0)) = box30328_25_gram170_run0 := by decide +kernel

private theorem box30328_25_gram170_run : box30328_25_gram168_right.bind (run row30328Orientation.signs 8 0xb07171b0b2a0a370a072b07171b072a0) = box30328_25_gram170_run0 :=
  box30328_25_gram170_run0_eq

private def box30328_25_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram170_run0 0 0 5 7 (-188082736438698) false).map Grid.toRows)
private def box30328_25_gram170_left : Option (Grid 12) := box30328_25_gram170_leftRows.map Grid.ofRows
private theorem box30328_25_gram170_left_eq : splitChild? row30328Orientation.signs box30328_25_gram170_run0 0 0 5 7 (-188082736438698) false = box30328_25_gram170_left := by decide +kernel

private def box30328_25_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram170_run0 0 0 5 7 (-188082736438698) true).map Grid.toRows)
private def box30328_25_gram170_right : Option (Grid 12) := box30328_25_gram170_rightRows.map Grid.ofRows
private theorem box30328_25_gram170_right_eq : splitChild? row30328Orientation.signs box30328_25_gram170_run0 0 0 5 7 (-188082736438698) true = box30328_25_gram170_right := by decide +kernel

private def box30328_25_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram170_left.bind (run row30328Orientation.signs 32 0x86b186718761716061a991768194918498729172873287b097a032a0813061a982b680b6927690768653825390a2a672a372637291726172a6b076b065b0a1b071b097a032a063b882b6927690768653a3726372907260726052b07176b065b071b097a0b2a0321063b853b7865390a26372a0726072605276b065b072a032a0b37063703170b31053b731b792a686b5a672a372a07260726052b071a6b076b065b071b0b3a072a032a0a3726372a0726072b07171b072a032a0a270b170217072b571a5ba75))).map Grid.toRows)
private def box30328_25_gram171_run0 : Option (Grid 12) := box30328_25_gram171_run0Rows.map Grid.ofRows
private theorem box30328_25_gram171_run0_eq : (box30328_25_gram170_left.bind (run row30328Orientation.signs 32 0x86b186718761716061a991768194918498729172873287b097a032a0813061a982b680b6927690768653825390a2a672a372637291726172a6b076b065b0a1b071b097a032a063b882b6927690768653a3726372907260726052b07176b065b071b097a0b2a0321063b853b7865390a26372a0726072605276b065b072a032a0b37063703170b31053b731b792a686b5a672a372a07260726052b071a6b076b065b071b0b3a072a032a0a3726372a0726072b07171b072a032a0a270b170217072b571a5ba75)) = box30328_25_gram171_run0 := by decide +kernel

private def box30328_25_gram171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram171_run0.bind (run row30328Orientation.signs 32 0x86b186718761716061a991768194918498729172873287b097a032a0813061a982b680b6927690768653825390a2a672a372637291726172a6b076b065b0a1b071b097a032a063b882b6927690768653a3726372907260726052b07176b065b071b097a0b2a0321063b853b7865390a26372a0726072605276b065b072a032a0b37063703170))).map Grid.toRows)
private def box30328_25_gram171_run32 : Option (Grid 12) := box30328_25_gram171_run32Rows.map Grid.ofRows
private theorem box30328_25_gram171_run32_eq : (box30328_25_gram171_run0.bind (run row30328Orientation.signs 32 0x86b186718761716061a991768194918498729172873287b097a032a0813061a982b680b6927690768653825390a2a672a372637291726172a6b076b065b0a1b071b097a032a063b882b6927690768653a3726372907260726052b07176b065b071b097a0b2a0321063b853b7865390a26372a0726072605276b065b072a032a0b37063703170)) = box30328_25_gram171_run32 := by decide +kernel

private def box30328_25_gram171_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram171_run32.bind (run row30328Orientation.signs 32 0x86b186718761716061a991768194918498729172873287b097a032a0813061a982b680b6927690768653825390a2a672a372637291726172a6b076b065b0a1b071b097a032a0))).map Grid.toRows)
private def box30328_25_gram171_run64 : Option (Grid 12) := box30328_25_gram171_run64Rows.map Grid.ofRows
private theorem box30328_25_gram171_run64_eq : (box30328_25_gram171_run32.bind (run row30328Orientation.signs 32 0x86b186718761716061a991768194918498729172873287b097a032a0813061a982b680b6927690768653825390a2a672a372637291726172a6b076b065b0a1b071b097a032a0)) = box30328_25_gram171_run64 := by decide +kernel

private def box30328_25_gram171_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram171_run64.bind (run row30328Orientation.signs 3 0x86b186718761))).map Grid.toRows)
private def box30328_25_gram171_run96 : Option (Grid 12) := box30328_25_gram171_run96Rows.map Grid.ofRows
private theorem box30328_25_gram171_run96_eq : (box30328_25_gram171_run64.bind (run row30328Orientation.signs 3 0x86b186718761)) = box30328_25_gram171_run96 := by decide +kernel

private theorem box30328_25_gram171_run : box30328_25_gram170_left.bind (run row30328Orientation.signs 99 0x86b186718761716061a991768194918498729172873287b097a032a0813061a982b680b6927690768653825390a2a672a372637291726172a6b076b065b0a1b071b097a032a063b882b6927690768653a3726372907260726052b07176b065b071b097a0b2a0321063b853b7865390a26372a0726072605276b065b072a032a0b37063703170b31053b731b792a686b5a672a372a07260726052b071a6b076b065b071b0b3a072a032a0a3726372a0726072b07171b072a032a0a270b170217072b571a5ba75) = box30328_25_gram171_run96 :=
  run_from_eq row30328Orientation.signs 32 67 0x86b186718761716061a991768194918498729172873287b097a032a0813061a982b680b6927690768653825390a2a672a372637291726172a6b076b065b0a1b071b097a032a063b882b6927690768653a3726372907260726052b07176b065b071b097a0b2a0321063b853b7865390a26372a0726072605276b065b072a032a0b37063703170b31053b731b792a686b5a672a372a07260726052b071a6b076b065b071b0b3a072a032a0a3726372a0726072b07171b072a032a0a270b170217072b571a5ba75 box30328_25_gram171_run0_eq (run_from_eq row30328Orientation.signs 32 35 0x86b186718761716061a991768194918498729172873287b097a032a0813061a982b680b6927690768653825390a2a672a372637291726172a6b076b065b0a1b071b097a032a063b882b6927690768653a3726372907260726052b07176b065b071b097a0b2a0321063b853b7865390a26372a0726072605276b065b072a032a0b37063703170 box30328_25_gram171_run32_eq (run_from_eq row30328Orientation.signs 32 3 0x86b186718761716061a991768194918498729172873287b097a032a0813061a982b680b6927690768653825390a2a672a372637291726172a6b076b065b0a1b071b097a032a0 box30328_25_gram171_run64_eq (box30328_25_gram171_run96_eq)))

def box30328_25_gram171 : Tree 12 := .close 99 0x86b186718761716061a991768194918498729172873287b097a032a0813061a982b680b6927690768653825390a2a672a372637291726172a6b076b065b0a1b071b097a032a063b882b6927690768653a3726372907260726052b07176b065b071b097a0b2a0321063b853b7865390a26372a0726072605276b065b072a032a0b37063703170b31053b731b792a686b5a672a372a07260726052b071a6b076b065b071b0b3a072a032a0a3726372a0726072b07171b072a032a0a270b170217072b571a5ba75
private theorem box30328_25_gram171_checked : box30328_25_gram171.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram170_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram171_run (by decide +kernel)

private def box30328_25_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram170_right.bind (run row30328Orientation.signs 3 0x20a772b5a075))).map Grid.toRows)
private def box30328_25_gram172_run0 : Option (Grid 12) := box30328_25_gram172_run0Rows.map Grid.ofRows
private theorem box30328_25_gram172_run0_eq : (box30328_25_gram170_right.bind (run row30328Orientation.signs 3 0x20a772b5a075)) = box30328_25_gram172_run0 := by decide +kernel

private theorem box30328_25_gram172_run : box30328_25_gram170_right.bind (run row30328Orientation.signs 3 0x20a772b5a075) = box30328_25_gram172_run0 :=
  box30328_25_gram172_run0_eq

def box30328_25_gram172 : Tree 12 := .close 3 0x20a772b5a075
private theorem box30328_25_gram172_checked : box30328_25_gram172.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram170_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram172_run (by decide +kernel)

def box30328_25_gram170 : Tree 12 := .split 8 0xb07171b0b2a0a370a072b07171b072a0 5 7 (-188082736438698) box30328_25_gram171 box30328_25_gram172
private theorem box30328_25_gram170_checked : box30328_25_gram170.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram168_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram170_run box30328_25_gram170_left_eq box30328_25_gram170_right_eq box30328_25_gram171_checked box30328_25_gram172_checked

def box30328_25_gram168 : Tree 12 := .split 76 0xba7071a5b0a5a072a051a12072b5a072b052b27171b072a0712072b5b2a571a5b0a5a072b052b271a05172a0ba70a120712072b5b2a571a5b0a5a072b052a05172a0ba7072b5a1b5b2a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b052a051ba70a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a07272a0ba70b0a5b052a0512150 0 7 (49816930048273) box30328_25_gram169 box30328_25_gram170
private theorem box30328_25_gram168_checked : box30328_25_gram168.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram167_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram168_run box30328_25_gram168_left_eq box30328_25_gram168_right_eq box30328_25_gram169_checked box30328_25_gram170_checked

private def box30328_25_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram167_right.bind (run row30328Orientation.signs 5 0xa0b5b052a05140512150))).map Grid.toRows)
private def box30328_25_gram173_run0 : Option (Grid 12) := box30328_25_gram173_run0Rows.map Grid.ofRows
private theorem box30328_25_gram173_run0_eq : (box30328_25_gram167_right.bind (run row30328Orientation.signs 5 0xa0b5b052a05140512150)) = box30328_25_gram173_run0 := by decide +kernel

private theorem box30328_25_gram173_run : box30328_25_gram167_right.bind (run row30328Orientation.signs 5 0xa0b5b052a05140512150) = box30328_25_gram173_run0 :=
  box30328_25_gram173_run0_eq

private def box30328_25_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram173_run0 0 0 0 7 (49816930048273) false).map Grid.toRows)
private def box30328_25_gram173_left : Option (Grid 12) := box30328_25_gram173_leftRows.map Grid.ofRows
private theorem box30328_25_gram173_left_eq : splitChild? row30328Orientation.signs box30328_25_gram173_run0 0 0 0 7 (49816930048273) false = box30328_25_gram173_left := by decide +kernel

private def box30328_25_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram173_run0 0 0 0 7 (49816930048273) true).map Grid.toRows)
private def box30328_25_gram173_right : Option (Grid 12) := box30328_25_gram173_rightRows.map Grid.ofRows
private theorem box30328_25_gram173_right_eq : splitChild? row30328Orientation.signs box30328_25_gram173_run0 0 0 0 7 (49816930048273) true = box30328_25_gram173_right := by decide +kernel

private def box30328_25_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram173_left.bind (run row30328Orientation.signs 32 0x641064a961a940a990a790a6907697a270a260a2a67291726172a0726072a0b1a451a6b076b0a1b071b097a072a0ba70a270b170217021ba92a690a2a0726072b052b271b071a051a1b071b072a0ba70a670a270b17092a672b571a5a672a172a0726072b052b271a051a1b071b072a0ba70712072b5b2a571a5b0a5a172a072b052b27172a0ba707120))).map Grid.toRows)
private def box30328_25_gram174_run0 : Option (Grid 12) := box30328_25_gram174_run0Rows.map Grid.ofRows
private theorem box30328_25_gram174_run0_eq : (box30328_25_gram173_left.bind (run row30328Orientation.signs 32 0x641064a961a940a990a790a6907697a270a260a2a67291726172a0726072a0b1a451a6b076b0a1b071b097a072a0ba70a270b170217021ba92a690a2a0726072b052b271b071a051a1b071b072a0ba70a670a270b17092a672b571a5a672a172a0726072b052b271a051a1b071b072a0ba70712072b5b2a571a5b0a5a172a072b052b27172a0ba707120)) = box30328_25_gram174_run0 := by decide +kernel

private def box30328_25_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram174_run0.bind (run row30328Orientation.signs 32 0x641064a961a940a990a790a6907697a270a260a2a67291726172a0726072a0b1a451a6b076b0a1b071b097a072a0ba70a270b170217021ba92a690a2a0726072b052b271b071a051a1b0))).map Grid.toRows)
private def box30328_25_gram174_run32 : Option (Grid 12) := box30328_25_gram174_run32Rows.map Grid.ofRows
private theorem box30328_25_gram174_run32_eq : (box30328_25_gram174_run0.bind (run row30328Orientation.signs 32 0x641064a961a940a990a790a6907697a270a260a2a67291726172a0726072a0b1a451a6b076b0a1b071b097a072a0ba70a270b170217021ba92a690a2a0726072b052b271b071a051a1b0)) = box30328_25_gram174_run32 := by decide +kernel

private def box30328_25_gram174_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram174_run32.bind (run row30328Orientation.signs 5 0x641064a961a940a990a7))).map Grid.toRows)
private def box30328_25_gram174_run64 : Option (Grid 12) := box30328_25_gram174_run64Rows.map Grid.ofRows
private theorem box30328_25_gram174_run64_eq : (box30328_25_gram174_run32.bind (run row30328Orientation.signs 5 0x641064a961a940a990a7)) = box30328_25_gram174_run64 := by decide +kernel

private theorem box30328_25_gram174_run : box30328_25_gram173_left.bind (run row30328Orientation.signs 69 0x641064a961a940a990a790a6907697a270a260a2a67291726172a0726072a0b1a451a6b076b0a1b071b097a072a0ba70a270b170217021ba92a690a2a0726072b052b271b071a051a1b071b072a0ba70a670a270b17092a672b571a5a672a172a0726072b052b271a051a1b071b072a0ba70712072b5b2a571a5b0a5a172a072b052b27172a0ba707120) = box30328_25_gram174_run64 :=
  run_from_eq row30328Orientation.signs 32 37 0x641064a961a940a990a790a6907697a270a260a2a67291726172a0726072a0b1a451a6b076b0a1b071b097a072a0ba70a270b170217021ba92a690a2a0726072b052b271b071a051a1b071b072a0ba70a670a270b17092a672b571a5a672a172a0726072b052b271a051a1b071b072a0ba70712072b5b2a571a5b0a5a172a072b052b27172a0ba707120 box30328_25_gram174_run0_eq (run_from_eq row30328Orientation.signs 32 5 0x641064a961a940a990a790a6907697a270a260a2a67291726172a0726072a0b1a451a6b076b0a1b071b097a072a0ba70a270b170217021ba92a690a2a0726072b052b271b071a051a1b0 box30328_25_gram174_run32_eq (box30328_25_gram174_run64_eq))

def box30328_25_gram174 : Tree 12 := .close 69 0x641064a961a940a990a790a6907697a270a260a2a67291726172a0726072a0b1a451a6b076b0a1b071b097a072a0ba70a270b170217021ba92a690a2a0726072b052b271b071a051a1b071b072a0ba70a670a270b17092a672b571a5a672a172a0726072b052b271a051a1b071b072a0ba70712072b5b2a571a5b0a5a172a072b052b27172a0ba707120
private theorem box30328_25_gram174_checked : box30328_25_gram174.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram173_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram174_run (by decide +kernel)

private theorem box30328_25_gram175_run : box30328_25_gram173_right.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram173_right :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram173_right

private def box30328_25_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram173_right 0 0 5 7 (-188082736438698) false).map Grid.toRows)
private def box30328_25_gram175_left : Option (Grid 12) := box30328_25_gram175_leftRows.map Grid.ofRows
private theorem box30328_25_gram175_left_eq : splitChild? row30328Orientation.signs box30328_25_gram173_right 0 0 5 7 (-188082736438698) false = box30328_25_gram175_left := by decide +kernel

private def box30328_25_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram173_right 0 0 5 7 (-188082736438698) true).map Grid.toRows)
private def box30328_25_gram175_right : Option (Grid 12) := box30328_25_gram175_rightRows.map Grid.ofRows
private theorem box30328_25_gram175_right_eq : splitChild? row30328Orientation.signs box30328_25_gram173_right 0 0 5 7 (-188082736438698) true = box30328_25_gram175_right := by decide +kernel

private def box30328_25_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram175_left.bind (run row30328Orientation.signs 32 0x65b2a0726072b07171b0b2a072a0a072b052b271b071a051a1b071b072a0ba7072b571a5b052b271b071a051a1b071b072a071a5a072b052a05172b5a1b5b2a5b0a5ba75))).map Grid.toRows)
private def box30328_25_gram176_run0 : Option (Grid 12) := box30328_25_gram176_run0Rows.map Grid.ofRows
private theorem box30328_25_gram176_run0_eq : (box30328_25_gram175_left.bind (run row30328Orientation.signs 32 0x65b2a0726072b07171b0b2a072a0a072b052b271b071a051a1b071b072a0ba7072b571a5b052b271b071a051a1b071b072a071a5a072b052a05172b5a1b5b2a5b0a5ba75)) = box30328_25_gram176_run0 := by decide +kernel

private def box30328_25_gram176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram176_run0.bind (run row30328Orientation.signs 2 0x65b2a072))).map Grid.toRows)
private def box30328_25_gram176_run32 : Option (Grid 12) := box30328_25_gram176_run32Rows.map Grid.ofRows
private theorem box30328_25_gram176_run32_eq : (box30328_25_gram176_run0.bind (run row30328Orientation.signs 2 0x65b2a072)) = box30328_25_gram176_run32 := by decide +kernel

private theorem box30328_25_gram176_run : box30328_25_gram175_left.bind (run row30328Orientation.signs 34 0x65b2a0726072b07171b0b2a072a0a072b052b271b071a051a1b071b072a0ba7072b571a5b052b271b071a051a1b071b072a071a5a072b052a05172b5a1b5b2a5b0a5ba75) = box30328_25_gram176_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x65b2a0726072b07171b0b2a072a0a072b052b271b071a051a1b071b072a0ba7072b571a5b052b271b071a051a1b071b072a071a5a072b052a05172b5a1b5b2a5b0a5ba75 box30328_25_gram176_run0_eq (box30328_25_gram176_run32_eq)

private def box30328_25_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram176_run32 0 0 0 5 (151885685685651) false).map Grid.toRows)
private def box30328_25_gram176_left : Option (Grid 12) := box30328_25_gram176_leftRows.map Grid.ofRows
private theorem box30328_25_gram176_left_eq : splitChild? row30328Orientation.signs box30328_25_gram176_run32 0 0 0 5 (151885685685651) false = box30328_25_gram176_left := by decide +kernel

private def box30328_25_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram176_run32 0 0 0 5 (151885685685651) true).map Grid.toRows)
private def box30328_25_gram176_right : Option (Grid 12) := box30328_25_gram176_rightRows.map Grid.ofRows
private theorem box30328_25_gram176_right_eq : splitChild? row30328Orientation.signs box30328_25_gram176_run32 0 0 0 5 (151885685685651) true = box30328_25_gram176_right := by decide +kernel

private def box30328_25_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram176_left.bind (run row30328Orientation.signs 32 0x218581949184825398729172873287b097a032a0813082b6927690768653825390a2a3726372805276b097a032a063b882b692769076865390a2a37263726072605276b065b097a032a0531063b853b792a6865390a2a372637290726072605286b1a6b076b065b097a032a0b37063703170b31053b731b792a690a2a672a372617260726052a6b076b065b071b0b3a0b2a072a032a0ba5092a6a0b5b0a5a672a37263726072a6b076b072a032a0ba70a370a270b170b052a0512150))).map Grid.toRows)
private def box30328_25_gram177_run0 : Option (Grid 12) := box30328_25_gram177_run0Rows.map Grid.ofRows
private theorem box30328_25_gram177_run0_eq : (box30328_25_gram176_left.bind (run row30328Orientation.signs 32 0x218581949184825398729172873287b097a032a0813082b6927690768653825390a2a3726372805276b097a032a063b882b692769076865390a2a37263726072605276b065b097a032a0531063b853b792a6865390a2a372637290726072605286b1a6b076b065b097a032a0b37063703170b31053b731b792a690a2a672a372617260726052a6b076b065b071b0b3a0b2a072a032a0ba5092a6a0b5b0a5a672a37263726072a6b076b072a032a0ba70a370a270b170b052a0512150)) = box30328_25_gram177_run0 := by decide +kernel

private def box30328_25_gram177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram177_run0.bind (run row30328Orientation.signs 32 0x218581949184825398729172873287b097a032a0813082b6927690768653825390a2a3726372805276b097a032a063b882b692769076865390a2a37263726072605276b065b097a032a0531063b853b792a6865390a2a372637290726072605286b1a6b076b065b097a032a0b37063703170b31053b731b792a690a2))).map Grid.toRows)
private def box30328_25_gram177_run32 : Option (Grid 12) := box30328_25_gram177_run32Rows.map Grid.ofRows
private theorem box30328_25_gram177_run32_eq : (box30328_25_gram177_run0.bind (run row30328Orientation.signs 32 0x218581949184825398729172873287b097a032a0813082b6927690768653825390a2a3726372805276b097a032a063b882b692769076865390a2a37263726072605276b065b097a032a0531063b853b792a6865390a2a372637290726072605286b1a6b076b065b097a032a0b37063703170b31053b731b792a690a2)) = box30328_25_gram177_run32 := by decide +kernel

private def box30328_25_gram177_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram177_run32.bind (run row30328Orientation.signs 30 0x218581949184825398729172873287b097a032a0813082b6927690768653825390a2a3726372805276b097a032a063b882b692769076865390a2a372))).map Grid.toRows)
private def box30328_25_gram177_run64 : Option (Grid 12) := box30328_25_gram177_run64Rows.map Grid.ofRows
private theorem box30328_25_gram177_run64_eq : (box30328_25_gram177_run32.bind (run row30328Orientation.signs 30 0x218581949184825398729172873287b097a032a0813082b6927690768653825390a2a3726372805276b097a032a063b882b692769076865390a2a372)) = box30328_25_gram177_run64 := by decide +kernel

private theorem box30328_25_gram177_run : box30328_25_gram176_left.bind (run row30328Orientation.signs 94 0x218581949184825398729172873287b097a032a0813082b6927690768653825390a2a3726372805276b097a032a063b882b692769076865390a2a37263726072605276b065b097a032a0531063b853b792a6865390a2a372637290726072605286b1a6b076b065b097a032a0b37063703170b31053b731b792a690a2a672a372617260726052a6b076b065b071b0b3a0b2a072a032a0ba5092a6a0b5b0a5a672a37263726072a6b076b072a032a0ba70a370a270b170b052a0512150) = box30328_25_gram177_run64 :=
  run_from_eq row30328Orientation.signs 32 62 0x218581949184825398729172873287b097a032a0813082b6927690768653825390a2a3726372805276b097a032a063b882b692769076865390a2a37263726072605276b065b097a032a0531063b853b792a6865390a2a372637290726072605286b1a6b076b065b097a032a0b37063703170b31053b731b792a690a2a672a372617260726052a6b076b065b071b0b3a0b2a072a032a0ba5092a6a0b5b0a5a672a37263726072a6b076b072a032a0ba70a370a270b170b052a0512150 box30328_25_gram177_run0_eq (run_from_eq row30328Orientation.signs 32 30 0x218581949184825398729172873287b097a032a0813082b6927690768653825390a2a3726372805276b097a032a063b882b692769076865390a2a37263726072605276b065b097a032a0531063b853b792a6865390a2a372637290726072605286b1a6b076b065b097a032a0b37063703170b31053b731b792a690a2 box30328_25_gram177_run32_eq (box30328_25_gram177_run64_eq))

def box30328_25_gram177 : Tree 12 := .close 94 0x218581949184825398729172873287b097a032a0813082b6927690768653825390a2a3726372805276b097a032a063b882b692769076865390a2a37263726072605276b065b097a032a0531063b853b792a6865390a2a372637290726072605286b1a6b076b065b097a032a0b37063703170b31053b731b792a690a2a672a372617260726052a6b076b065b071b0b3a0b2a072a032a0ba5092a6a0b5b0a5a672a37263726072a6b076b072a032a0ba70a370a270b170b052a0512150
private theorem box30328_25_gram177_checked : box30328_25_gram177.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram176_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram177_run (by decide +kernel)

private def box30328_25_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram176_right.bind (run row30328Orientation.signs 32 0xb052a051a1b0b2a0ba70a8b5a0b5b0a56372b052a051a1b0b2a032a0ba70a370a0b5b0a5b052a051a1b0b2a0ba7092a6a0b5b0a5a672a051ba70a172b052b271a051ba502150))).map Grid.toRows)
private def box30328_25_gram178_run0 : Option (Grid 12) := box30328_25_gram178_run0Rows.map Grid.ofRows
private theorem box30328_25_gram178_run0_eq : (box30328_25_gram176_right.bind (run row30328Orientation.signs 32 0xb052a051a1b0b2a0ba70a8b5a0b5b0a56372b052a051a1b0b2a032a0ba70a370a0b5b0a5b052a051a1b0b2a0ba7092a6a0b5b0a5a672a051ba70a172b052b271a051ba502150)) = box30328_25_gram178_run0 := by decide +kernel

private def box30328_25_gram178_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram178_run0.bind (run row30328Orientation.signs 3 0xb052a051a1b0))).map Grid.toRows)
private def box30328_25_gram178_run32 : Option (Grid 12) := box30328_25_gram178_run32Rows.map Grid.ofRows
private theorem box30328_25_gram178_run32_eq : (box30328_25_gram178_run0.bind (run row30328Orientation.signs 3 0xb052a051a1b0)) = box30328_25_gram178_run32 := by decide +kernel

private theorem box30328_25_gram178_run : box30328_25_gram176_right.bind (run row30328Orientation.signs 35 0xb052a051a1b0b2a0ba70a8b5a0b5b0a56372b052a051a1b0b2a032a0ba70a370a0b5b0a5b052a051a1b0b2a0ba7092a6a0b5b0a5a672a051ba70a172b052b271a051ba502150) = box30328_25_gram178_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0xb052a051a1b0b2a0ba70a8b5a0b5b0a56372b052a051a1b0b2a032a0ba70a370a0b5b0a5b052a051a1b0b2a0ba7092a6a0b5b0a5a672a051ba70a172b052b271a051ba502150 box30328_25_gram178_run0_eq (box30328_25_gram178_run32_eq)

private def box30328_25_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram178_run32 0 0 0 7 (61157902896870) false).map Grid.toRows)
private def box30328_25_gram178_left : Option (Grid 12) := box30328_25_gram178_leftRows.map Grid.ofRows
private theorem box30328_25_gram178_left_eq : splitChild? row30328Orientation.signs box30328_25_gram178_run32 0 0 0 7 (61157902896870) false = box30328_25_gram178_left := by decide +kernel

private def box30328_25_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram178_run32 0 0 0 7 (61157902896870) true).map Grid.toRows)
private def box30328_25_gram178_right : Option (Grid 12) := box30328_25_gram178_rightRows.map Grid.ofRows
private theorem box30328_25_gram178_right_eq : splitChild? row30328Orientation.signs box30328_25_gram178_run32 0 0 0 7 (61157902896870) true = box30328_25_gram178_right := by decide +kernel

private def box30328_25_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram178_left.bind (run row30328Orientation.signs 32 0x64b0b470b460746064506540b4107410541064a940a990a69076a0b5b0a590a2a6726072b052a2b1a451a0514051a6b076b065b0a1b071b097a0b2a072a0ba70b170ba50a0b5b0a590a2a0726072b05254a1b271a451a05176b0a1b071b072a0ba70a270b170))).map Grid.toRows)
private def box30328_25_gram179_run0 : Option (Grid 12) := box30328_25_gram179_run0Rows.map Grid.ofRows
private theorem box30328_25_gram179_run0_eq : (box30328_25_gram178_left.bind (run row30328Orientation.signs 32 0x64b0b470b460746064506540b4107410541064a940a990a69076a0b5b0a590a2a6726072b052a2b1a451a0514051a6b076b065b0a1b071b097a0b2a072a0ba70b170ba50a0b5b0a590a2a0726072b05254a1b271a451a05176b0a1b071b072a0ba70a270b170)) = box30328_25_gram179_run0 := by decide +kernel

private def box30328_25_gram179_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram179_run0.bind (run row30328Orientation.signs 19 0x64b0b470b460746064506540b4107410541064a940a990a69076a0b5b0a590a2a6726072b052))).map Grid.toRows)
private def box30328_25_gram179_run32 : Option (Grid 12) := box30328_25_gram179_run32Rows.map Grid.ofRows
private theorem box30328_25_gram179_run32_eq : (box30328_25_gram179_run0.bind (run row30328Orientation.signs 19 0x64b0b470b460746064506540b4107410541064a940a990a69076a0b5b0a590a2a6726072b052)) = box30328_25_gram179_run32 := by decide +kernel

private theorem box30328_25_gram179_run : box30328_25_gram178_left.bind (run row30328Orientation.signs 51 0x64b0b470b460746064506540b4107410541064a940a990a69076a0b5b0a590a2a6726072b052a2b1a451a0514051a6b076b065b0a1b071b097a0b2a072a0ba70b170ba50a0b5b0a590a2a0726072b05254a1b271a451a05176b0a1b071b072a0ba70a270b170) = box30328_25_gram179_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x64b0b470b460746064506540b4107410541064a940a990a69076a0b5b0a590a2a6726072b052a2b1a451a0514051a6b076b065b0a1b071b097a0b2a072a0ba70b170ba50a0b5b0a590a2a0726072b05254a1b271a451a05176b0a1b071b072a0ba70a270b170 box30328_25_gram179_run0_eq (box30328_25_gram179_run32_eq)

def box30328_25_gram179 : Tree 12 := .close 51 0x64b0b470b460746064506540b4107410541064a940a990a69076a0b5b0a590a2a6726072b052a2b1a451a0514051a6b076b065b0a1b071b097a0b2a072a0ba70b170ba50a0b5b0a590a2a0726072b05254a1b271a451a05176b0a1b071b072a0ba70a270b170
private theorem box30328_25_gram179_checked : box30328_25_gram179.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram178_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram179_run (by decide +kernel)

private def box30328_25_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram178_right.bind (run row30328Orientation.signs 32 0x643242b1b4714271b461746143616341643176b074b071b0b2a0746064a963b842b6b486a0b5b0a5618474838653a25361726072b0526532a0516431a6b076b0a1b061b0b2a072a0a480ba70a870b370a37063703170a8508730813064a963b843b853b7a0b5b0a58653a25361726072b05280526532a051a6b076b0a1b071b0b2a072a0a480ba70b370a3706370ba5063b882b6a0b5865382536072b052805265324051b2a082a072a0637063b882b680b654838073a85387538653a25386b176b065b063705310321053b76172607276b0b370a370317031b7a0b5b0a5607276b0b3a072a0ba70b370a370))).map Grid.toRows)
private def box30328_25_gram180_run0 : Option (Grid 12) := box30328_25_gram180_run0Rows.map Grid.ofRows
private theorem box30328_25_gram180_run0_eq : (box30328_25_gram178_right.bind (run row30328Orientation.signs 32 0x643242b1b4714271b461746143616341643176b074b071b0b2a0746064a963b842b6b486a0b5b0a5618474838653a25361726072b0526532a0516431a6b076b0a1b061b0b2a072a0a480ba70a870b370a37063703170a8508730813064a963b843b853b7a0b5b0a58653a25361726072b05280526532a051a6b076b0a1b071b0b2a072a0a480ba70b370a3706370ba5063b882b6a0b5865382536072b052805265324051b2a082a072a0637063b882b680b654838073a85387538653a25386b176b065b063705310321053b76172607276b0b370a370317031b7a0b5b0a5607276b0b3a072a0ba70b370a370)) = box30328_25_gram180_run0 := by decide +kernel

private def box30328_25_gram180_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram180_run0.bind (run row30328Orientation.signs 32 0x643242b1b4714271b461746143616341643176b074b071b0b2a0746064a963b842b6b486a0b5b0a5618474838653a25361726072b0526532a0516431a6b076b0a1b061b0b2a072a0a480ba70a870b370a37063703170a8508730813064a963b843b853b7a0b5b0a58653a25361726072b05280526532a051a6b076b0a1b071b0b2a072a0a480ba70b370a3706370ba5063b882b6a0b5865382536072b052805265324051b2a082a072a06370))).map Grid.toRows)
private def box30328_25_gram180_run32 : Option (Grid 12) := box30328_25_gram180_run32Rows.map Grid.ofRows
private theorem box30328_25_gram180_run32_eq : (box30328_25_gram180_run0.bind (run row30328Orientation.signs 32 0x643242b1b4714271b461746143616341643176b074b071b0b2a0746064a963b842b6b486a0b5b0a5618474838653a25361726072b0526532a0516431a6b076b0a1b061b0b2a072a0a480ba70a870b370a37063703170a8508730813064a963b843b853b7a0b5b0a58653a25361726072b05280526532a051a6b076b0a1b071b0b2a072a0a480ba70b370a3706370ba5063b882b6a0b5865382536072b052805265324051b2a082a072a06370)) = box30328_25_gram180_run32 := by decide +kernel

private def box30328_25_gram180_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram180_run32.bind (run row30328Orientation.signs 32 0x643242b1b4714271b461746143616341643176b074b071b0b2a0746064a963b842b6b486a0b5b0a5618474838653a25361726072b0526532a0516431a6b076b0a1b061b0b2a072a0a480ba70a870b370a37063703170a8508730813064a963b843b853b7a0b5b0a58653a253))).map Grid.toRows)
private def box30328_25_gram180_run64 : Option (Grid 12) := box30328_25_gram180_run64Rows.map Grid.ofRows
private theorem box30328_25_gram180_run64_eq : (box30328_25_gram180_run32.bind (run row30328Orientation.signs 32 0x643242b1b4714271b461746143616341643176b074b071b0b2a0746064a963b842b6b486a0b5b0a5618474838653a25361726072b0526532a0516431a6b076b0a1b061b0b2a072a0a480ba70a870b370a37063703170a8508730813064a963b843b853b7a0b5b0a58653a253)) = box30328_25_gram180_run64 := by decide +kernel

private def box30328_25_gram180_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram180_run64.bind (run row30328Orientation.signs 22 0x643242b1b4714271b461746143616341643176b074b071b0b2a0746064a963b842b6b486a0b5b0a561847483))).map Grid.toRows)
private def box30328_25_gram180_run96 : Option (Grid 12) := box30328_25_gram180_run96Rows.map Grid.ofRows
private theorem box30328_25_gram180_run96_eq : (box30328_25_gram180_run64.bind (run row30328Orientation.signs 22 0x643242b1b4714271b461746143616341643176b074b071b0b2a0746064a963b842b6b486a0b5b0a561847483)) = box30328_25_gram180_run96 := by decide +kernel

private theorem box30328_25_gram180_run : box30328_25_gram178_right.bind (run row30328Orientation.signs 118 0x643242b1b4714271b461746143616341643176b074b071b0b2a0746064a963b842b6b486a0b5b0a5618474838653a25361726072b0526532a0516431a6b076b0a1b061b0b2a072a0a480ba70a870b370a37063703170a8508730813064a963b843b853b7a0b5b0a58653a25361726072b05280526532a051a6b076b0a1b071b0b2a072a0a480ba70b370a3706370ba5063b882b6a0b5865382536072b052805265324051b2a082a072a0637063b882b680b654838073a85387538653a25386b176b065b063705310321053b76172607276b0b370a370317031b7a0b5b0a5607276b0b3a072a0ba70b370a370) = box30328_25_gram180_run96 :=
  run_from_eq row30328Orientation.signs 32 86 0x643242b1b4714271b461746143616341643176b074b071b0b2a0746064a963b842b6b486a0b5b0a5618474838653a25361726072b0526532a0516431a6b076b0a1b061b0b2a072a0a480ba70a870b370a37063703170a8508730813064a963b843b853b7a0b5b0a58653a25361726072b05280526532a051a6b076b0a1b071b0b2a072a0a480ba70b370a3706370ba5063b882b6a0b5865382536072b052805265324051b2a082a072a0637063b882b680b654838073a85387538653a25386b176b065b063705310321053b76172607276b0b370a370317031b7a0b5b0a5607276b0b3a072a0ba70b370a370 box30328_25_gram180_run0_eq (run_from_eq row30328Orientation.signs 32 54 0x643242b1b4714271b461746143616341643176b074b071b0b2a0746064a963b842b6b486a0b5b0a5618474838653a25361726072b0526532a0516431a6b076b0a1b061b0b2a072a0a480ba70a870b370a37063703170a8508730813064a963b843b853b7a0b5b0a58653a25361726072b05280526532a051a6b076b0a1b071b0b2a072a0a480ba70b370a3706370ba5063b882b6a0b5865382536072b052805265324051b2a082a072a06370 box30328_25_gram180_run32_eq (run_from_eq row30328Orientation.signs 32 22 0x643242b1b4714271b461746143616341643176b074b071b0b2a0746064a963b842b6b486a0b5b0a5618474838653a25361726072b0526532a0516431a6b076b0a1b061b0b2a072a0a480ba70a870b370a37063703170a8508730813064a963b843b853b7a0b5b0a58653a253 box30328_25_gram180_run64_eq (box30328_25_gram180_run96_eq)))

def box30328_25_gram180 : Tree 12 := .close 118 0x643242b1b4714271b461746143616341643176b074b071b0b2a0746064a963b842b6b486a0b5b0a5618474838653a25361726072b0526532a0516431a6b076b0a1b061b0b2a072a0a480ba70a870b370a37063703170a8508730813064a963b843b853b7a0b5b0a58653a25361726072b05280526532a051a6b076b0a1b071b0b2a072a0a480ba70b370a3706370ba5063b882b6a0b5865382536072b052805265324051b2a082a072a0637063b882b680b654838073a85387538653a25386b176b065b063705310321053b76172607276b0b370a370317031b7a0b5b0a5607276b0b3a072a0ba70b370a370
private theorem box30328_25_gram180_checked : box30328_25_gram180.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram178_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram180_run (by decide +kernel)

def box30328_25_gram178 : Tree 12 := .split 35 0xb052a051a1b0b2a0ba70a8b5a0b5b0a56372b052a051a1b0b2a032a0ba70a370a0b5b0a5b052a051a1b0b2a0ba7092a6a0b5b0a5a672a051ba70a172b052b271a051ba502150 0 7 (61157902896870) box30328_25_gram179 box30328_25_gram180
private theorem box30328_25_gram178_checked : box30328_25_gram178.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram176_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram178_run box30328_25_gram178_left_eq box30328_25_gram178_right_eq box30328_25_gram179_checked box30328_25_gram180_checked

def box30328_25_gram176 : Tree 12 := .split 34 0x65b2a0726072b07171b0b2a072a0a072b052b271b071a051a1b071b072a0ba7072b571a5b052b271b071a051a1b071b072a071a5a072b052a05172b5a1b5b2a5b0a5ba75 0 5 (151885685685651) box30328_25_gram177 box30328_25_gram178
private theorem box30328_25_gram176_checked : box30328_25_gram176.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram175_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram176_run box30328_25_gram176_left_eq box30328_25_gram176_right_eq box30328_25_gram177_checked box30328_25_gram178_checked

private def box30328_25_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram175_right.bind (run row30328Orientation.signs 32 0x40a3408343a2a372a4616431a6b0a1b072a032a0ba70a27064a942a961a963b843b831b780b692a68653a6726572a3726372537291726172a072607286b1a451a051a6b076b065b0a1b071b097a053a072a032a0ba70b370a270b170b3105310421031b7b3a290a2a3726172a0726072b052b271b071a051a1b071b072a032a0ba70a370a270b170217092a672b571a5a672a072b052b271b071a051a1b071b072a072b571a5a072b052b271a05172a0712072b5a1b5a0b5b2a571a5b0a5ba75))).map Grid.toRows)
private def box30328_25_gram181_run0 : Option (Grid 12) := box30328_25_gram181_run0Rows.map Grid.ofRows
private theorem box30328_25_gram181_run0_eq : (box30328_25_gram175_right.bind (run row30328Orientation.signs 32 0x40a3408343a2a372a4616431a6b0a1b072a032a0ba70a27064a942a961a963b843b831b780b692a68653a6726572a3726372537291726172a072607286b1a451a051a6b076b065b0a1b071b097a053a072a032a0ba70b370a270b170b3105310421031b7b3a290a2a3726172a0726072b052b271b071a051a1b071b072a032a0ba70a370a270b170217092a672b571a5a672a072b052b271b071a051a1b071b072a072b571a5a072b052b271a05172a0712072b5a1b5a0b5b2a571a5b0a5ba75)) = box30328_25_gram181_run0 := by decide +kernel

private def box30328_25_gram181_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram181_run0.bind (run row30328Orientation.signs 32 0x40a3408343a2a372a4616431a6b0a1b072a032a0ba70a27064a942a961a963b843b831b780b692a68653a6726572a3726372537291726172a072607286b1a451a051a6b076b065b0a1b071b097a053a072a032a0ba70b370a270b170b3105310421031b7b3a290a2a3726172a0726072b052b271b071a051a1b071b072a032a0))).map Grid.toRows)
private def box30328_25_gram181_run32 : Option (Grid 12) := box30328_25_gram181_run32Rows.map Grid.ofRows
private theorem box30328_25_gram181_run32_eq : (box30328_25_gram181_run0.bind (run row30328Orientation.signs 32 0x40a3408343a2a372a4616431a6b0a1b072a032a0ba70a27064a942a961a963b843b831b780b692a68653a6726572a3726372537291726172a072607286b1a451a051a6b076b065b0a1b071b097a053a072a032a0ba70b370a270b170b3105310421031b7b3a290a2a3726172a0726072b052b271b071a051a1b071b072a032a0)) = box30328_25_gram181_run32 := by decide +kernel

private def box30328_25_gram181_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram181_run32.bind (run row30328Orientation.signs 32 0x40a3408343a2a372a4616431a6b0a1b072a032a0ba70a27064a942a961a963b843b831b780b692a68653a6726572a3726372537291726172a072607286b1a451))).map Grid.toRows)
private def box30328_25_gram181_run64 : Option (Grid 12) := box30328_25_gram181_run64Rows.map Grid.ofRows
private theorem box30328_25_gram181_run64_eq : (box30328_25_gram181_run32.bind (run row30328Orientation.signs 32 0x40a3408343a2a372a4616431a6b0a1b072a032a0ba70a27064a942a961a963b843b831b780b692a68653a6726572a3726372537291726172a072607286b1a451)) = box30328_25_gram181_run64 := by decide +kernel

private theorem box30328_25_gram181_run : box30328_25_gram175_right.bind (run row30328Orientation.signs 96 0x40a3408343a2a372a4616431a6b0a1b072a032a0ba70a27064a942a961a963b843b831b780b692a68653a6726572a3726372537291726172a072607286b1a451a051a6b076b065b0a1b071b097a053a072a032a0ba70b370a270b170b3105310421031b7b3a290a2a3726172a0726072b052b271b071a051a1b071b072a032a0ba70a370a270b170217092a672b571a5a672a072b052b271b071a051a1b071b072a072b571a5a072b052b271a05172a0712072b5a1b5a0b5b2a571a5b0a5ba75) = box30328_25_gram181_run64 :=
  run_from_eq row30328Orientation.signs 32 64 0x40a3408343a2a372a4616431a6b0a1b072a032a0ba70a27064a942a961a963b843b831b780b692a68653a6726572a3726372537291726172a072607286b1a451a051a6b076b065b0a1b071b097a053a072a032a0ba70b370a270b170b3105310421031b7b3a290a2a3726172a0726072b052b271b071a051a1b071b072a032a0ba70a370a270b170217092a672b571a5a672a072b052b271b071a051a1b071b072a072b571a5a072b052b271a05172a0712072b5a1b5a0b5b2a571a5b0a5ba75 box30328_25_gram181_run0_eq (run_from_eq row30328Orientation.signs 32 32 0x40a3408343a2a372a4616431a6b0a1b072a032a0ba70a27064a942a961a963b843b831b780b692a68653a6726572a3726372537291726172a072607286b1a451a051a6b076b065b0a1b071b097a053a072a032a0ba70b370a270b170b3105310421031b7b3a290a2a3726172a0726072b052b271b071a051a1b071b072a032a0 box30328_25_gram181_run32_eq (box30328_25_gram181_run64_eq))

def box30328_25_gram181 : Tree 12 := .close 96 0x40a3408343a2a372a4616431a6b0a1b072a032a0ba70a27064a942a961a963b843b831b780b692a68653a6726572a3726372537291726172a072607286b1a451a051a6b076b065b0a1b071b097a053a072a032a0ba70b370a270b170b3105310421031b7b3a290a2a3726172a0726072b052b271b071a051a1b071b072a032a0ba70a370a270b170217092a672b571a5a672a072b052b271b071a051a1b071b072a072b571a5a072b052b271a05172a0712072b5a1b5a0b5b2a571a5b0a5ba75
private theorem box30328_25_gram181_checked : box30328_25_gram181.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram175_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram181_run (by decide +kernel)

def box30328_25_gram175 : Tree 12 := .split 0 0x0 5 7 (-188082736438698) box30328_25_gram176 box30328_25_gram181
private theorem box30328_25_gram175_checked : box30328_25_gram175.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram173_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram175_run box30328_25_gram175_left_eq box30328_25_gram175_right_eq box30328_25_gram176_checked box30328_25_gram181_checked

def box30328_25_gram173 : Tree 12 := .split 5 0xa0b5b052a05140512150 0 7 (49816930048273) box30328_25_gram174 box30328_25_gram175
private theorem box30328_25_gram173_checked : box30328_25_gram173.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram167_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram173_run box30328_25_gram173_left_eq box30328_25_gram173_right_eq box30328_25_gram174_checked box30328_25_gram175_checked

def box30328_25_gram167 : Tree 12 := .split 11 0xa07272a0a07272a071a5a072a05172b5a1b5b2a5ba75 0 5 (140544712837054) box30328_25_gram168 box30328_25_gram173
theorem box30328_25_gram167_checked : box30328_25_gram167.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram166_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram167_run box30328_25_gram167_left_eq box30328_25_gram167_right_eq box30328_25_gram168_checked box30328_25_gram173_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
