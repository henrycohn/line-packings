module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part42.Row14299Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part42.Row14299Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14299 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14299_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14299Pattern row14299Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box14299_9_start : Option (Grid 12) := box14299_9_startRows.map Grid.ofRows
private theorem box14299_9_start_eq : (some (angleStart row14299Pattern row14299Cuts (207482242207841, 207851678114774))) = box14299_9_start := by decide +kernel

private def box14299_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_9_start.bind (run row14299Orientation.signs 13 0x213032102130321021303210a83021303210a03140312130a093))).map Grid.toRows)
private def box14299_9_gram0_run0 : Option (Grid 12) := box14299_9_gram0_run0Rows.map Grid.ofRows
private theorem box14299_9_gram0_run0_eq : (box14299_9_start.bind (run row14299Orientation.signs 13 0x213032102130321021303210a83021303210a03140312130a093)) = box14299_9_gram0_run0 := by decide +kernel

private theorem box14299_9_gram0_run : box14299_9_start.bind (run row14299Orientation.signs 13 0x213032102130321021303210a83021303210a03140312130a093) = box14299_9_gram0_run0 :=
  box14299_9_gram0_run0_eq

private def box14299_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_9_gram0_run0 0 0 3 11 (-96988848887475) false).map Grid.toRows)
private def box14299_9_gram0_left : Option (Grid 12) := box14299_9_gram0_leftRows.map Grid.ofRows
private theorem box14299_9_gram0_left_eq : splitChild? row14299Orientation.signs box14299_9_gram0_run0 0 0 3 11 (-96988848887475) false = box14299_9_gram0_left := by decide +kernel

private def box14299_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_9_gram0_run0 0 0 3 11 (-96988848887475) true).map Grid.toRows)
private def box14299_9_gram0_right : Option (Grid 12) := box14299_9_gram0_rightRows.map Grid.ofRows
private theorem box14299_9_gram0_right_eq : splitChild? row14299Orientation.signs box14299_9_gram0_run0 0 0 3 11 (-96988848887475) true = box14299_9_gram0_right := by decide +kernel

private def box14299_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_9_gram0_left.bind (run row14299Orientation.signs 32 0xa1949173b07343a14031b3904310a19497839173b073403198b0b3904310b07343a14031b3904310a19497839173b073403198b0b39043109783b073403198b0b3904310b0734031b390b073b390b07343a1b390b097a194b093b073))).map Grid.toRows)
private def box14299_9_gram1_run0 : Option (Grid 12) := box14299_9_gram1_run0Rows.map Grid.ofRows
private theorem box14299_9_gram1_run0_eq : (box14299_9_gram0_left.bind (run row14299Orientation.signs 32 0xa1949173b07343a14031b3904310a19497839173b073403198b0b3904310b07343a14031b3904310a19497839173b073403198b0b39043109783b073403198b0b3904310b0734031b390b073b390b07343a1b390b097a194b093b073)) = box14299_9_gram1_run0 := by decide +kernel

private def box14299_9_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_9_gram1_run0.bind (run row14299Orientation.signs 14 0xa1949173b07343a14031b3904310a19497839173b073403198b0b390))).map Grid.toRows)
private def box14299_9_gram1_run32 : Option (Grid 12) := box14299_9_gram1_run32Rows.map Grid.ofRows
private theorem box14299_9_gram1_run32_eq : (box14299_9_gram1_run0.bind (run row14299Orientation.signs 14 0xa1949173b07343a14031b3904310a19497839173b073403198b0b390)) = box14299_9_gram1_run32 := by decide +kernel

private theorem box14299_9_gram1_run : box14299_9_gram0_left.bind (run row14299Orientation.signs 46 0xa1949173b07343a14031b3904310a19497839173b073403198b0b3904310b07343a14031b3904310a19497839173b073403198b0b39043109783b073403198b0b3904310b0734031b390b073b390b07343a1b390b097a194b093b073) = box14299_9_gram1_run32 :=
  run_from_eq row14299Orientation.signs 32 14 0xa1949173b07343a14031b3904310a19497839173b073403198b0b3904310b07343a14031b3904310a19497839173b073403198b0b39043109783b073403198b0b3904310b0734031b390b073b390b07343a1b390b097a194b093b073 box14299_9_gram1_run0_eq (box14299_9_gram1_run32_eq)

private def box14299_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_9_gram1_run32 0 0 3 4 (95044339679668) false).map Grid.toRows)
private def box14299_9_gram1_left : Option (Grid 12) := box14299_9_gram1_leftRows.map Grid.ofRows
private theorem box14299_9_gram1_left_eq : splitChild? row14299Orientation.signs box14299_9_gram1_run32 0 0 3 4 (95044339679668) false = box14299_9_gram1_left := by decide +kernel

private def box14299_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_9_gram1_run32 0 0 3 4 (95044339679668) true).map Grid.toRows)
private def box14299_9_gram1_right : Option (Grid 12) := box14299_9_gram1_rightRows.map Grid.ofRows
private theorem box14299_9_gram1_right_eq : splitChild? row14299Orientation.signs box14299_9_gram1_run32 0 0 3 4 (95044339679668) true = box14299_9_gram1_right := by decide +kernel

private def box14299_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_9_gram1_left.bind (run row14299Orientation.signs 32 0xa076a094a783708380a1a78187314031a180a810a31060baa076a89590a487b381a3a783607243a180a1a781a581ba90b390a180ba40a81070b972a6a0766072a781a2718731b940984070b972a6a89587b381a351939783b073a543a781a2718731b390b94072a6a895a394a0945384518487b381a3b073a843a543a781a2718731403184b0b390984072a6a895538487b381a3b073a54343a1a781a271a7318731403184b0b390984072a6a895a3945394a194538487b381a3b073a843a543914343a1a781a231403184b0b3909840a895a3945394a194538487b38193b073a543914343a1403184b0b39098405394a1945384b073914343a1403184b0b390))).map Grid.toRows)
private def box14299_9_gram2_run0 : Option (Grid 12) := box14299_9_gram2_run0Rows.map Grid.ofRows
private theorem box14299_9_gram2_run0_eq : (box14299_9_gram1_left.bind (run row14299Orientation.signs 32 0xa076a094a783708380a1a78187314031a180a810a31060baa076a89590a487b381a3a783607243a180a1a781a581ba90b390a180ba40a81070b972a6a0766072a781a2718731b940984070b972a6a89587b381a351939783b073a543a781a2718731b390b94072a6a895a394a0945384518487b381a3b073a843a543a781a2718731403184b0b390984072a6a895538487b381a3b073a54343a1a781a271a7318731403184b0b390984072a6a895a3945394a194538487b381a3b073a843a543914343a1a781a231403184b0b3909840a895a3945394a194538487b38193b073a543914343a1403184b0b39098405394a1945384b073914343a1403184b0b390)) = box14299_9_gram2_run0 := by decide +kernel

private def box14299_9_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_9_gram2_run0.bind (run row14299Orientation.signs 32 0xa076a094a783708380a1a78187314031a180a810a31060baa076a89590a487b381a3a783607243a180a1a781a581ba90b390a180ba40a81070b972a6a0766072a781a2718731b940984070b972a6a89587b381a351939783b073a543a781a2718731b390b94072a6a895a394a0945384518487b381a3b073a843a543a781a2718731403184b0b390984072a6a895538487b381a3b073a54343a1a781a271a7318731403184b0b390984072a6a895a3945394a194538487b381a3b073a843a543))).map Grid.toRows)
private def box14299_9_gram2_run32 : Option (Grid 12) := box14299_9_gram2_run32Rows.map Grid.ofRows
private theorem box14299_9_gram2_run32_eq : (box14299_9_gram2_run0.bind (run row14299Orientation.signs 32 0xa076a094a783708380a1a78187314031a180a810a31060baa076a89590a487b381a3a783607243a180a1a781a581ba90b390a180ba40a81070b972a6a0766072a781a2718731b940984070b972a6a89587b381a351939783b073a543a781a2718731b390b94072a6a895a394a0945384518487b381a3b073a843a543a781a2718731403184b0b390984072a6a895538487b381a3b073a54343a1a781a271a7318731403184b0b390984072a6a895a3945394a194538487b381a3b073a843a543)) = box14299_9_gram2_run32 := by decide +kernel

private def box14299_9_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_9_gram2_run32.bind (run row14299Orientation.signs 32 0xa076a094a783708380a1a78187314031a180a810a31060baa076a89590a487b381a3a783607243a180a1a781a581ba90b390a180ba40a81070b972a6a0766072a781a2718731b940984070b972a6a89587b381a351939783b073a543a781a2718731b390b94072a6a895a394a0945384518487b381a3b073a843a543a781a271))).map Grid.toRows)
private def box14299_9_gram2_run64 : Option (Grid 12) := box14299_9_gram2_run64Rows.map Grid.ofRows
private theorem box14299_9_gram2_run64_eq : (box14299_9_gram2_run32.bind (run row14299Orientation.signs 32 0xa076a094a783708380a1a78187314031a180a810a31060baa076a89590a487b381a3a783607243a180a1a781a581ba90b390a180ba40a81070b972a6a0766072a781a2718731b940984070b972a6a89587b381a351939783b073a543a781a2718731b390b94072a6a895a394a0945384518487b381a3b073a843a543a781a271)) = box14299_9_gram2_run64 := by decide +kernel

private def box14299_9_gram2_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_9_gram2_run64.bind (run row14299Orientation.signs 32 0xa076a094a783708380a1a78187314031a180a810a31060baa076a89590a487b381a3a783607243a180a1a781a581ba90b390a180ba40a81070b972a6a0766072))).map Grid.toRows)
private def box14299_9_gram2_run96 : Option (Grid 12) := box14299_9_gram2_run96Rows.map Grid.ofRows
private theorem box14299_9_gram2_run96_eq : (box14299_9_gram2_run64.bind (run row14299Orientation.signs 32 0xa076a094a783708380a1a78187314031a180a810a31060baa076a89590a487b381a3a783607243a180a1a781a581ba90b390a180ba40a81070b972a6a0766072)) = box14299_9_gram2_run96 := by decide +kernel

private theorem box14299_9_gram2_run : box14299_9_gram1_left.bind (run row14299Orientation.signs 128 0xa076a094a783708380a1a78187314031a180a810a31060baa076a89590a487b381a3a783607243a180a1a781a581ba90b390a180ba40a81070b972a6a0766072a781a2718731b940984070b972a6a89587b381a351939783b073a543a781a2718731b390b94072a6a895a394a0945384518487b381a3b073a843a543a781a2718731403184b0b390984072a6a895538487b381a3b073a54343a1a781a271a7318731403184b0b390984072a6a895a3945394a194538487b381a3b073a843a543914343a1a781a231403184b0b3909840a895a3945394a194538487b38193b073a543914343a1403184b0b39098405394a1945384b073914343a1403184b0b390) = box14299_9_gram2_run96 :=
  run_from_eq row14299Orientation.signs 32 96 0xa076a094a783708380a1a78187314031a180a810a31060baa076a89590a487b381a3a783607243a180a1a781a581ba90b390a180ba40a81070b972a6a0766072a781a2718731b940984070b972a6a89587b381a351939783b073a543a781a2718731b390b94072a6a895a394a0945384518487b381a3b073a843a543a781a2718731403184b0b390984072a6a895538487b381a3b073a54343a1a781a271a7318731403184b0b390984072a6a895a3945394a194538487b381a3b073a843a543914343a1a781a231403184b0b3909840a895a3945394a194538487b38193b073a543914343a1403184b0b39098405394a1945384b073914343a1403184b0b390 box14299_9_gram2_run0_eq (run_from_eq row14299Orientation.signs 32 64 0xa076a094a783708380a1a78187314031a180a810a31060baa076a89590a487b381a3a783607243a180a1a781a581ba90b390a180ba40a81070b972a6a0766072a781a2718731b940984070b972a6a89587b381a351939783b073a543a781a2718731b390b94072a6a895a394a0945384518487b381a3b073a843a543a781a2718731403184b0b390984072a6a895538487b381a3b073a54343a1a781a271a7318731403184b0b390984072a6a895a3945394a194538487b381a3b073a843a543 box14299_9_gram2_run32_eq (run_from_eq row14299Orientation.signs 32 32 0xa076a094a783708380a1a78187314031a180a810a31060baa076a89590a487b381a3a783607243a180a1a781a581ba90b390a180ba40a81070b972a6a0766072a781a2718731b940984070b972a6a89587b381a351939783b073a543a781a2718731b390b94072a6a895a394a0945384518487b381a3b073a843a543a781a271 box14299_9_gram2_run64_eq (box14299_9_gram2_run96_eq)))

def box14299_9_gram2 : Tree 12 := .close 128 0xa076a094a783708380a1a78187314031a180a810a31060baa076a89590a487b381a3a783607243a180a1a781a581ba90b390a180ba40a81070b972a6a0766072a781a2718731b940984070b972a6a89587b381a351939783b073a543a781a2718731b390b94072a6a895a394a0945384518487b381a3b073a843a543a781a2718731403184b0b390984072a6a895538487b381a3b073a54343a1a781a271a7318731403184b0b390984072a6a895a3945394a194538487b381a3b073a843a543914343a1a781a231403184b0b3909840a895a3945394a194538487b38193b073a543914343a1403184b0b39098405394a1945384b073914343a1403184b0b390
private theorem box14299_9_gram2_checked : box14299_9_gram2.checkToFrom row14299Orientation.signs (fun _ => false) box14299_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box14299_9_gram2_run (by decide +kernel)

private def box14299_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_9_gram1_right.bind (run row14299Orientation.signs 10 0xb370b34070b887b3b073b04380434031b3404310))).map Grid.toRows)
private def box14299_9_gram3_run0 : Option (Grid 12) := box14299_9_gram3_run0Rows.map Grid.ofRows
private theorem box14299_9_gram3_run0_eq : (box14299_9_gram1_right.bind (run row14299Orientation.signs 10 0xb370b34070b887b3b073b04380434031b3404310)) = box14299_9_gram3_run0 := by decide +kernel

private theorem box14299_9_gram3_run : box14299_9_gram1_right.bind (run row14299Orientation.signs 10 0xb370b34070b887b3b073b04380434031b3404310) = box14299_9_gram3_run0 :=
  box14299_9_gram3_run0_eq

def box14299_9_gram3 : Tree 12 := .close 10 0xb370b34070b887b3b073b04380434031b3404310
private theorem box14299_9_gram3_checked : box14299_9_gram3.checkToFrom row14299Orientation.signs (fun _ => false) box14299_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box14299_9_gram3_run (by decide +kernel)

def box14299_9_gram1 : Tree 12 := .split 46 0xa1949173b07343a14031b3904310a19497839173b073403198b0b3904310b07343a14031b3904310a19497839173b073403198b0b39043109783b073403198b0b3904310b0734031b390b073b390b07343a1b390b097a194b093b073 3 4 (95044339679668) box14299_9_gram2 box14299_9_gram3
private theorem box14299_9_gram1_checked : box14299_9_gram1.checkToFrom row14299Orientation.signs (fun _ => false) box14299_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box14299_9_gram1_run box14299_9_gram1_left_eq box14299_9_gram1_right_eq box14299_9_gram2_checked box14299_9_gram3_checked

private def box14299_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_9_gram0_right.bind (run row14299Orientation.signs 32 0x978340319840431043a140314310a194917343a140314310a1949783917343a1403198404310a1949783917343a1403198404310a1949783917343a1403198404310a1949783917343a1403198404310a19497839173403198404310978340319840431043a140314310a1944031431043a140314310))).map Grid.toRows)
private def box14299_9_gram4_run0 : Option (Grid 12) := box14299_9_gram4_run0Rows.map Grid.ofRows
private theorem box14299_9_gram4_run0_eq : (box14299_9_gram0_right.bind (run row14299Orientation.signs 32 0x978340319840431043a140314310a194917343a140314310a1949783917343a1403198404310a1949783917343a1403198404310a1949783917343a1403198404310a1949783917343a1403198404310a19497839173403198404310978340319840431043a140314310a1944031431043a140314310)) = box14299_9_gram4_run0 := by decide +kernel

private def box14299_9_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_9_gram4_run0.bind (run row14299Orientation.signs 27 0x978340319840431043a140314310a194917343a140314310a1949783917343a1403198404310a1949783917343a1403198404310a194))).map Grid.toRows)
private def box14299_9_gram4_run32 : Option (Grid 12) := box14299_9_gram4_run32Rows.map Grid.ofRows
private theorem box14299_9_gram4_run32_eq : (box14299_9_gram4_run0.bind (run row14299Orientation.signs 27 0x978340319840431043a140314310a194917343a140314310a1949783917343a1403198404310a1949783917343a1403198404310a194)) = box14299_9_gram4_run32 := by decide +kernel

private theorem box14299_9_gram4_run : box14299_9_gram0_right.bind (run row14299Orientation.signs 59 0x978340319840431043a140314310a194917343a140314310a1949783917343a1403198404310a1949783917343a1403198404310a1949783917343a1403198404310a1949783917343a1403198404310a19497839173403198404310978340319840431043a140314310a1944031431043a140314310) = box14299_9_gram4_run32 :=
  run_from_eq row14299Orientation.signs 32 27 0x978340319840431043a140314310a194917343a140314310a1949783917343a1403198404310a1949783917343a1403198404310a1949783917343a1403198404310a1949783917343a1403198404310a19497839173403198404310978340319840431043a140314310a1944031431043a140314310 box14299_9_gram4_run0_eq (box14299_9_gram4_run32_eq)

private def box14299_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_9_gram4_run32 0 0 3 4 (95042378562148) false).map Grid.toRows)
private def box14299_9_gram4_left : Option (Grid 12) := box14299_9_gram4_leftRows.map Grid.ofRows
private theorem box14299_9_gram4_left_eq : splitChild? row14299Orientation.signs box14299_9_gram4_run32 0 0 3 4 (95042378562148) false = box14299_9_gram4_left := by decide +kernel

private def box14299_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_9_gram4_run32 0 0 3 4 (95042378562148) true).map Grid.toRows)
private def box14299_9_gram4_right : Option (Grid 12) := box14299_9_gram4_rightRows.map Grid.ofRows
private theorem box14299_9_gram4_right_eq : splitChild? row14299Orientation.signs box14299_9_gram4_run32 0 0 3 4 (95042378562148) true = box14299_9_gram4_right := by decide +kernel

private def box14299_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_9_gram4_left.bind (run row14299Orientation.signs 15 0xa8958193a543a731a2319840a3944031539843a198405394a19491434031))).map Grid.toRows)
private def box14299_9_gram5_run0 : Option (Grid 12) := box14299_9_gram5_run0Rows.map Grid.ofRows
private theorem box14299_9_gram5_run0_eq : (box14299_9_gram4_left.bind (run row14299Orientation.signs 15 0xa8958193a543a731a2319840a3944031539843a198405394a19491434031)) = box14299_9_gram5_run0 := by decide +kernel

private theorem box14299_9_gram5_run : box14299_9_gram4_left.bind (run row14299Orientation.signs 15 0xa8958193a543a731a2319840a3944031539843a198405394a19491434031) = box14299_9_gram5_run0 :=
  box14299_9_gram5_run0_eq

private def box14299_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_9_gram5_run0 0 0 3 11 (-60697283875863) false).map Grid.toRows)
private def box14299_9_gram5_left : Option (Grid 12) := box14299_9_gram5_leftRows.map Grid.ofRows
private theorem box14299_9_gram5_left_eq : splitChild? row14299Orientation.signs box14299_9_gram5_run0 0 0 3 11 (-60697283875863) false = box14299_9_gram5_left := by decide +kernel

private def box14299_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_9_gram5_run0 0 0 3 11 (-60697283875863) true).map Grid.toRows)
private def box14299_9_gram5_right : Option (Grid 12) := box14299_9_gram5_rightRows.map Grid.ofRows
private theorem box14299_9_gram5_right_eq : splitChild? row14299Orientation.signs box14299_9_gram5_run0 0 0 3 11 (-60697283875863) true = box14299_9_gram5_right := by decide +kernel

private def box14299_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_9_gram5_left.bind (run row14299Orientation.signs 18 0x72a6a27172a6a27172a6a27172a6a27172a6a27172a6a27172a6a78184b087b3b093b073))).map Grid.toRows)
private def box14299_9_gram6_run0 : Option (Grid 12) := box14299_9_gram6_run0Rows.map Grid.ofRows
private theorem box14299_9_gram6_run0_eq : (box14299_9_gram5_left.bind (run row14299Orientation.signs 18 0x72a6a27172a6a27172a6a27172a6a27172a6a27172a6a27172a6a78184b087b3b093b073)) = box14299_9_gram6_run0 := by decide +kernel

private theorem box14299_9_gram6_run : box14299_9_gram5_left.bind (run row14299Orientation.signs 18 0x72a6a27172a6a27172a6a27172a6a27172a6a27172a6a27172a6a78184b087b3b093b073) = box14299_9_gram6_run0 :=
  box14299_9_gram6_run0_eq

private def box14299_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_9_gram6_run0 0 0 3 4 (75946779226453) false).map Grid.toRows)
private def box14299_9_gram6_left : Option (Grid 12) := box14299_9_gram6_leftRows.map Grid.ofRows
private theorem box14299_9_gram6_left_eq : splitChild? row14299Orientation.signs box14299_9_gram6_run0 0 0 3 4 (75946779226453) false = box14299_9_gram6_left := by decide +kernel

private def box14299_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_9_gram6_run0 0 0 3 4 (75946779226453) true).map Grid.toRows)
private def box14299_9_gram6_right : Option (Grid 12) := box14299_9_gram6_rightRows.map Grid.ofRows
private theorem box14299_9_gram6_right_eq : splitChild? row14299Orientation.signs box14299_9_gram6_run0 0 0 3 4 (75946779226453) true = box14299_9_gram6_right := by decide +kernel

private def box14299_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_9_gram6_left.bind (run row14299Orientation.signs 17 0xa0767093a783978360ba60b996b7b6a7a895a094a8b34093a783ba43a8439843a341))).map Grid.toRows)
private def box14299_9_gram7_run0 : Option (Grid 12) := box14299_9_gram7_run0Rows.map Grid.ofRows
private theorem box14299_9_gram7_run0_eq : (box14299_9_gram6_left.bind (run row14299Orientation.signs 17 0xa0767093a783978360ba60b996b7b6a7a895a094a8b34093a783ba43a8439843a341)) = box14299_9_gram7_run0 := by decide +kernel

private theorem box14299_9_gram7_run : box14299_9_gram6_left.bind (run row14299Orientation.signs 17 0xa0767093a783978360ba60b996b7b6a7a895a094a8b34093a783ba43a8439843a341) = box14299_9_gram7_run0 :=
  box14299_9_gram7_run0_eq

def box14299_9_gram7 : Tree 12 := .close 17 0xa0767093a783978360ba60b996b7b6a7a895a094a8b34093a783ba43a8439843a341
private theorem box14299_9_gram7_checked : box14299_9_gram7.checkToFrom row14299Orientation.signs (fun _ => false) box14299_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box14299_9_gram7_run (by decide +kernel)

private def box14299_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_9_gram6_right.bind (run row14299Orientation.signs 23 0xa076a783607272a6a895a783a543a27198405340a83072a6a895a394a0945094508470839843a5438043a2714031))).map Grid.toRows)
private def box14299_9_gram8_run0 : Option (Grid 12) := box14299_9_gram8_run0Rows.map Grid.ofRows
private theorem box14299_9_gram8_run0_eq : (box14299_9_gram6_right.bind (run row14299Orientation.signs 23 0xa076a783607272a6a895a783a543a27198405340a83072a6a895a394a0945094508470839843a5438043a2714031)) = box14299_9_gram8_run0 := by decide +kernel

private theorem box14299_9_gram8_run : box14299_9_gram6_right.bind (run row14299Orientation.signs 23 0xa076a783607272a6a895a783a543a27198405340a83072a6a895a394a0945094508470839843a5438043a2714031) = box14299_9_gram8_run0 :=
  box14299_9_gram8_run0_eq

def box14299_9_gram8 : Tree 12 := .close 23 0xa076a783607272a6a895a783a543a27198405340a83072a6a895a394a0945094508470839843a5438043a2714031
private theorem box14299_9_gram8_checked : box14299_9_gram8.checkToFrom row14299Orientation.signs (fun _ => false) box14299_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box14299_9_gram8_run (by decide +kernel)

def box14299_9_gram6 : Tree 12 := .split 18 0x72a6a27172a6a27172a6a27172a6a27172a6a27172a6a27172a6a78184b087b3b093b073 3 4 (75946779226453) box14299_9_gram7 box14299_9_gram8
private theorem box14299_9_gram6_checked : box14299_9_gram6.checkToFrom row14299Orientation.signs (fun _ => false) box14299_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box14299_9_gram6_run box14299_9_gram6_left_eq box14299_9_gram6_right_eq box14299_9_gram7_checked box14299_9_gram8_checked

private def box14299_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_9_gram5_right.bind (run row14299Orientation.signs 1 0x87b3))).map Grid.toRows)
private def box14299_9_gram9_run0 : Option (Grid 12) := box14299_9_gram9_run0Rows.map Grid.ofRows
private theorem box14299_9_gram9_run0_eq : (box14299_9_gram5_right.bind (run row14299Orientation.signs 1 0x87b3)) = box14299_9_gram9_run0 := by decide +kernel

private theorem box14299_9_gram9_run : box14299_9_gram5_right.bind (run row14299Orientation.signs 1 0x87b3) = box14299_9_gram9_run0 :=
  box14299_9_gram9_run0_eq

def box14299_9_gram9 : Tree 12 := .close 1 0x87b3
private theorem box14299_9_gram9_checked : box14299_9_gram9.checkToFrom row14299Orientation.signs (fun _ => false) box14299_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box14299_9_gram9_run (by decide +kernel)

def box14299_9_gram5 : Tree 12 := .split 15 0xa8958193a543a731a2319840a3944031539843a198405394a19491434031 3 11 (-60697283875863) box14299_9_gram6 box14299_9_gram9
private theorem box14299_9_gram5_checked : box14299_9_gram5.checkToFrom row14299Orientation.signs (fun _ => false) box14299_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box14299_9_gram5_run box14299_9_gram5_left_eq box14299_9_gram5_right_eq box14299_9_gram6_checked box14299_9_gram9_checked

private def box14299_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_9_gram4_right.bind (run row14299Orientation.signs 32 0x10a3a052a581a871a841a731a23121803270825087307230713072a6a394a194518450848193a7837083a843984391438043a2314031a83084304310a394a194a09491739143804340314310))).map Grid.toRows)
private def box14299_9_gram10_run0 : Option (Grid 12) := box14299_9_gram10_run0Rows.map Grid.ofRows
private theorem box14299_9_gram10_run0_eq : (box14299_9_gram4_right.bind (run row14299Orientation.signs 32 0x10a3a052a581a871a841a731a23121803270825087307230713072a6a394a194518450848193a7837083a843984391438043a2314031a83084304310a394a194a09491739143804340314310)) = box14299_9_gram10_run0 := by decide +kernel

private def box14299_9_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_9_gram10_run0.bind (run row14299Orientation.signs 6 0x10a3a052a581a871a841a731))).map Grid.toRows)
private def box14299_9_gram10_run32 : Option (Grid 12) := box14299_9_gram10_run32Rows.map Grid.ofRows
private theorem box14299_9_gram10_run32_eq : (box14299_9_gram10_run0.bind (run row14299Orientation.signs 6 0x10a3a052a581a871a841a731)) = box14299_9_gram10_run32 := by decide +kernel

private theorem box14299_9_gram10_run : box14299_9_gram4_right.bind (run row14299Orientation.signs 38 0x10a3a052a581a871a841a731a23121803270825087307230713072a6a394a194518450848193a7837083a843984391438043a2314031a83084304310a394a194a09491739143804340314310) = box14299_9_gram10_run32 :=
  run_from_eq row14299Orientation.signs 32 6 0x10a3a052a581a871a841a731a23121803270825087307230713072a6a394a194518450848193a7837083a843984391438043a2314031a83084304310a394a194a09491739143804340314310 box14299_9_gram10_run0_eq (box14299_9_gram10_run32_eq)

def box14299_9_gram10 : Tree 12 := .close 38 0x10a3a052a581a871a841a731a23121803270825087307230713072a6a394a194518450848193a7837083a843984391438043a2314031a83084304310a394a194a09491739143804340314310
private theorem box14299_9_gram10_checked : box14299_9_gram10.checkToFrom row14299Orientation.signs (fun _ => false) box14299_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box14299_9_gram10_run (by decide +kernel)

def box14299_9_gram4 : Tree 12 := .split 59 0x978340319840431043a140314310a194917343a140314310a1949783917343a1403198404310a1949783917343a1403198404310a1949783917343a1403198404310a1949783917343a1403198404310a19497839173403198404310978340319840431043a140314310a1944031431043a140314310 3 4 (95042378562148) box14299_9_gram5 box14299_9_gram10
private theorem box14299_9_gram4_checked : box14299_9_gram4.checkToFrom row14299Orientation.signs (fun _ => false) box14299_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box14299_9_gram4_run box14299_9_gram4_left_eq box14299_9_gram4_right_eq box14299_9_gram5_checked box14299_9_gram10_checked

def box14299_9_gram0 : Tree 12 := .split 13 0x213032102130321021303210a83021303210a03140312130a093 3 11 (-96988848887475) box14299_9_gram1 box14299_9_gram4
private theorem box14299_9_gram0_checked : box14299_9_gram0.checkToFrom row14299Orientation.signs (fun _ => false) box14299_9_start = true :=
  Tree.checkToFrom_split_eq box14299_9_gram0_run box14299_9_gram0_left_eq box14299_9_gram0_right_eq box14299_9_gram1_checked box14299_9_gram4_checked

def box14299_9 : CoherenceTree 12 := .box box14299_9_gram0

theorem box14299_9_checked : box14299_9.withAngles row14299Pattern row14299Orientation.signs row14299Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14299Pattern) (s := row14299Orientation.signs) (cuts := row14299Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box14299_9_gram0)
    box14299_9_start_eq box14299_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
