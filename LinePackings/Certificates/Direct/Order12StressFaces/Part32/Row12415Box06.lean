module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12415Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12415Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12415 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12415_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12415Pattern row12415Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box12415_6_start : Option (Grid 12) := box12415_6_startRows.map Grid.ofRows
private theorem box12415_6_start_eq : (some (angleStart row12415Pattern row12415Cuts (206004498580110, 206373934487043))) = box12415_6_start := by decide +kernel

private def box12415_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_6_start.bind (run row12415Orientation.signs 23 0x96bab4a9ba94ba64b4a9ba94ba64b4a9ba94ba6440312130b4a9ba6443817081b4a961a4ba648143637243813270))).map Grid.toRows)
private def box12415_6_gram0_run0 : Option (Grid 12) := box12415_6_gram0_run0Rows.map Grid.ofRows
private theorem box12415_6_gram0_run0_eq : (box12415_6_start.bind (run row12415Orientation.signs 23 0x96bab4a9ba94ba64b4a9ba94ba64b4a9ba94ba6440312130b4a9ba6443817081b4a961a4ba648143637243813270)) = box12415_6_gram0_run0 := by decide +kernel

private theorem box12415_6_gram0_run : box12415_6_start.bind (run row12415Orientation.signs 23 0x96bab4a9ba94ba64b4a9ba94ba64b4a9ba94ba6440312130b4a9ba6443817081b4a961a4ba648143637243813270) = box12415_6_gram0_run0 :=
  box12415_6_gram0_run0_eq

private def box12415_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_6_gram0_run0 0 0 3 5 (-113219021286511) false).map Grid.toRows)
private def box12415_6_gram0_left : Option (Grid 12) := box12415_6_gram0_leftRows.map Grid.ofRows
private theorem box12415_6_gram0_left_eq : splitChild? row12415Orientation.signs box12415_6_gram0_run0 0 0 3 5 (-113219021286511) false = box12415_6_gram0_left := by decide +kernel

private def box12415_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_6_gram0_run0 0 0 3 5 (-113219021286511) true).map Grid.toRows)
private def box12415_6_gram0_right : Option (Grid 12) := box12415_6_gram0_rightRows.map Grid.ofRows
private theorem box12415_6_gram0_right_eq : splitChild? row12415Orientation.signs box12415_6_gram0_run0 0 0 3 5 (-113219021286511) true = box12415_6_gram0_right := by decide +kernel

private def box12415_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_6_gram0_left.bind (run row12415Orientation.signs 32 0x7621216021306120321076a871a861a881a721a7a187a2b6b28671867285a875a8b486b4ba94ba846084875376a1a571827187616120a8b984b9b4a961a853a7a875987586b495a4ba94ba8487532153a543513276a1a571a86187613241a3218170214021304320612084b961a853a7a875987586b495a451a48753a54381435132703276a1a5718761a24132414031a32140218170214021304320612084b9b4a953a7987598b486b495a4ba94ba648753a54381435132703276a17081a571a8618761a24132414031a32140212140213043206120b4a953a786b4ba94ba648753a5438143513276a1a24132414031a32140212140213043206120b4a953a7ba946084ba64a543a24132414031a3214021214021304320b4a986b4ba94ba648643a241324140314021214021304320b4a963b4ba94b384ba6432414031402121304320b4a9ba94a894ba643241403121304320b4a9ba94ba6432414031213043203210b4a921a4ba944253))).map Grid.toRows)
private def box12415_6_gram1_run0 : Option (Grid 12) := box12415_6_gram1_run0Rows.map Grid.ofRows
private theorem box12415_6_gram1_run0_eq : (box12415_6_gram0_left.bind (run row12415Orientation.signs 32 0x7621216021306120321076a871a861a881a721a7a187a2b6b28671867285a875a8b486b4ba94ba846084875376a1a571827187616120a8b984b9b4a961a853a7a875987586b495a4ba94ba8487532153a543513276a1a571a86187613241a3218170214021304320612084b961a853a7a875987586b495a451a48753a54381435132703276a1a5718761a24132414031a32140218170214021304320612084b9b4a953a7987598b486b495a4ba94ba648753a54381435132703276a17081a571a8618761a24132414031a32140212140213043206120b4a953a786b4ba94ba648753a5438143513276a1a24132414031a32140212140213043206120b4a953a7ba946084ba64a543a24132414031a3214021214021304320b4a986b4ba94ba648643a241324140314021214021304320b4a963b4ba94b384ba6432414031402121304320b4a9ba94a894ba643241403121304320b4a9ba94ba6432414031213043203210b4a921a4ba944253)) = box12415_6_gram1_run0 := by decide +kernel

private def box12415_6_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_6_gram1_run0.bind (run row12415Orientation.signs 32 0x7621216021306120321076a871a861a881a721a7a187a2b6b28671867285a875a8b486b4ba94ba846084875376a1a571827187616120a8b984b9b4a961a853a7a875987586b495a4ba94ba8487532153a543513276a1a571a86187613241a3218170214021304320612084b961a853a7a875987586b495a451a48753a54381435132703276a1a5718761a24132414031a32140218170214021304320612084b9b4a953a7987598b486b495a4ba94ba648753a54381435132703276a17081a571a8618761a24132414031a32140212140213043206120b4a953a786b4ba94ba648753a5438143513276a1a24132414031a32140212140213043206120b4a953a7ba946084ba64a543a24132414031a3214021214021304320b4a986b4ba94ba648643a2413241403140212140))).map Grid.toRows)
private def box12415_6_gram1_run32 : Option (Grid 12) := box12415_6_gram1_run32Rows.map Grid.ofRows
private theorem box12415_6_gram1_run32_eq : (box12415_6_gram1_run0.bind (run row12415Orientation.signs 32 0x7621216021306120321076a871a861a881a721a7a187a2b6b28671867285a875a8b486b4ba94ba846084875376a1a571827187616120a8b984b9b4a961a853a7a875987586b495a4ba94ba8487532153a543513276a1a571a86187613241a3218170214021304320612084b961a853a7a875987586b495a451a48753a54381435132703276a1a5718761a24132414031a32140218170214021304320612084b9b4a953a7987598b486b495a4ba94ba648753a54381435132703276a17081a571a8618761a24132414031a32140212140213043206120b4a953a786b4ba94ba648753a5438143513276a1a24132414031a32140212140213043206120b4a953a7ba946084ba64a543a24132414031a3214021214021304320b4a986b4ba94ba648643a2413241403140212140)) = box12415_6_gram1_run32 := by decide +kernel

private def box12415_6_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_6_gram1_run32.bind (run row12415Orientation.signs 32 0x7621216021306120321076a871a861a881a721a7a187a2b6b28671867285a875a8b486b4ba94ba846084875376a1a571827187616120a8b984b9b4a961a853a7a875987586b495a4ba94ba8487532153a543513276a1a571a86187613241a3218170214021304320612084b961a853a7a875987586b495a451a48753a54381435132703276a1a5718761a24132414031a32140218170214021304320612084b9b4a953a7987598b486b495a4ba94ba648753a54381435132703276a17081a571a8618761a24132414031a32140212140213043206120b4a953a786b4ba94ba648753a5438143513276a1a241))).map Grid.toRows)
private def box12415_6_gram1_run64 : Option (Grid 12) := box12415_6_gram1_run64Rows.map Grid.ofRows
private theorem box12415_6_gram1_run64_eq : (box12415_6_gram1_run32.bind (run row12415Orientation.signs 32 0x7621216021306120321076a871a861a881a721a7a187a2b6b28671867285a875a8b486b4ba94ba846084875376a1a571827187616120a8b984b9b4a961a853a7a875987586b495a4ba94ba8487532153a543513276a1a571a86187613241a3218170214021304320612084b961a853a7a875987586b495a451a48753a54381435132703276a1a5718761a24132414031a32140218170214021304320612084b9b4a953a7987598b486b495a4ba94ba648753a54381435132703276a17081a571a8618761a24132414031a32140212140213043206120b4a953a786b4ba94ba648753a5438143513276a1a241)) = box12415_6_gram1_run64 := by decide +kernel

private def box12415_6_gram1_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_6_gram1_run64.bind (run row12415Orientation.signs 32 0x7621216021306120321076a871a861a881a721a7a187a2b6b28671867285a875a8b486b4ba94ba846084875376a1a571827187616120a8b984b9b4a961a853a7a875987586b495a4ba94ba8487532153a543513276a1a571a86187613241a3218170214021304320612084b961a853a7a875987586b495a451a48753a54381435132703276a1a5718761a24132414031a32140218170214021304320612084b9b4a953a7987598b486b495a4))).map Grid.toRows)
private def box12415_6_gram1_run96 : Option (Grid 12) := box12415_6_gram1_run96Rows.map Grid.ofRows
private theorem box12415_6_gram1_run96_eq : (box12415_6_gram1_run64.bind (run row12415Orientation.signs 32 0x7621216021306120321076a871a861a881a721a7a187a2b6b28671867285a875a8b486b4ba94ba846084875376a1a571827187616120a8b984b9b4a961a853a7a875987586b495a4ba94ba8487532153a543513276a1a571a86187613241a3218170214021304320612084b961a853a7a875987586b495a451a48753a54381435132703276a1a5718761a24132414031a32140218170214021304320612084b9b4a953a7987598b486b495a4)) = box12415_6_gram1_run96 := by decide +kernel

private def box12415_6_gram1_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_6_gram1_run96.bind (run row12415Orientation.signs 32 0x7621216021306120321076a871a861a881a721a7a187a2b6b28671867285a875a8b486b4ba94ba846084875376a1a571827187616120a8b984b9b4a961a853a7a875987586b495a4ba94ba8487532153a543513276a1a571a86187613241a3218170214021304320612084b9))).map Grid.toRows)
private def box12415_6_gram1_run128 : Option (Grid 12) := box12415_6_gram1_run128Rows.map Grid.ofRows
private theorem box12415_6_gram1_run128_eq : (box12415_6_gram1_run96.bind (run row12415Orientation.signs 32 0x7621216021306120321076a871a861a881a721a7a187a2b6b28671867285a875a8b486b4ba94ba846084875376a1a571827187616120a8b984b9b4a961a853a7a875987586b495a4ba94ba8487532153a543513276a1a571a86187613241a3218170214021304320612084b9)) = box12415_6_gram1_run128 := by decide +kernel

private def box12415_6_gram1_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_6_gram1_run128.bind (run row12415Orientation.signs 22 0x7621216021306120321076a871a861a881a721a7a187a2b6b28671867285a875a8b486b4ba94ba8460848753))).map Grid.toRows)
private def box12415_6_gram1_run160 : Option (Grid 12) := box12415_6_gram1_run160Rows.map Grid.ofRows
private theorem box12415_6_gram1_run160_eq : (box12415_6_gram1_run128.bind (run row12415Orientation.signs 22 0x7621216021306120321076a871a861a881a721a7a187a2b6b28671867285a875a8b486b4ba94ba8460848753)) = box12415_6_gram1_run160 := by decide +kernel

private theorem box12415_6_gram1_run : box12415_6_gram0_left.bind (run row12415Orientation.signs 182 0x7621216021306120321076a871a861a881a721a7a187a2b6b28671867285a875a8b486b4ba94ba846084875376a1a571827187616120a8b984b9b4a961a853a7a875987586b495a4ba94ba8487532153a543513276a1a571a86187613241a3218170214021304320612084b961a853a7a875987586b495a451a48753a54381435132703276a1a5718761a24132414031a32140218170214021304320612084b9b4a953a7987598b486b495a4ba94ba648753a54381435132703276a17081a571a8618761a24132414031a32140212140213043206120b4a953a786b4ba94ba648753a5438143513276a1a24132414031a32140212140213043206120b4a953a7ba946084ba64a543a24132414031a3214021214021304320b4a986b4ba94ba648643a241324140314021214021304320b4a963b4ba94b384ba6432414031402121304320b4a9ba94a894ba643241403121304320b4a9ba94ba6432414031213043203210b4a921a4ba944253) = box12415_6_gram1_run160 :=
  run_from_eq row12415Orientation.signs 32 150 0x7621216021306120321076a871a861a881a721a7a187a2b6b28671867285a875a8b486b4ba94ba846084875376a1a571827187616120a8b984b9b4a961a853a7a875987586b495a4ba94ba8487532153a543513276a1a571a86187613241a3218170214021304320612084b961a853a7a875987586b495a451a48753a54381435132703276a1a5718761a24132414031a32140218170214021304320612084b9b4a953a7987598b486b495a4ba94ba648753a54381435132703276a17081a571a8618761a24132414031a32140212140213043206120b4a953a786b4ba94ba648753a5438143513276a1a24132414031a32140212140213043206120b4a953a7ba946084ba64a543a24132414031a3214021214021304320b4a986b4ba94ba648643a241324140314021214021304320b4a963b4ba94b384ba6432414031402121304320b4a9ba94a894ba643241403121304320b4a9ba94ba6432414031213043203210b4a921a4ba944253 box12415_6_gram1_run0_eq (run_from_eq row12415Orientation.signs 32 118 0x7621216021306120321076a871a861a881a721a7a187a2b6b28671867285a875a8b486b4ba94ba846084875376a1a571827187616120a8b984b9b4a961a853a7a875987586b495a4ba94ba8487532153a543513276a1a571a86187613241a3218170214021304320612084b961a853a7a875987586b495a451a48753a54381435132703276a1a5718761a24132414031a32140218170214021304320612084b9b4a953a7987598b486b495a4ba94ba648753a54381435132703276a17081a571a8618761a24132414031a32140212140213043206120b4a953a786b4ba94ba648753a5438143513276a1a24132414031a32140212140213043206120b4a953a7ba946084ba64a543a24132414031a3214021214021304320b4a986b4ba94ba648643a2413241403140212140 box12415_6_gram1_run32_eq (run_from_eq row12415Orientation.signs 32 86 0x7621216021306120321076a871a861a881a721a7a187a2b6b28671867285a875a8b486b4ba94ba846084875376a1a571827187616120a8b984b9b4a961a853a7a875987586b495a4ba94ba8487532153a543513276a1a571a86187613241a3218170214021304320612084b961a853a7a875987586b495a451a48753a54381435132703276a1a5718761a24132414031a32140218170214021304320612084b9b4a953a7987598b486b495a4ba94ba648753a54381435132703276a17081a571a8618761a24132414031a32140212140213043206120b4a953a786b4ba94ba648753a5438143513276a1a241 box12415_6_gram1_run64_eq (run_from_eq row12415Orientation.signs 32 54 0x7621216021306120321076a871a861a881a721a7a187a2b6b28671867285a875a8b486b4ba94ba846084875376a1a571827187616120a8b984b9b4a961a853a7a875987586b495a4ba94ba8487532153a543513276a1a571a86187613241a3218170214021304320612084b961a853a7a875987586b495a451a48753a54381435132703276a1a5718761a24132414031a32140218170214021304320612084b9b4a953a7987598b486b495a4 box12415_6_gram1_run96_eq (run_from_eq row12415Orientation.signs 32 22 0x7621216021306120321076a871a861a881a721a7a187a2b6b28671867285a875a8b486b4ba94ba846084875376a1a571827187616120a8b984b9b4a961a853a7a875987586b495a4ba94ba8487532153a543513276a1a571a86187613241a3218170214021304320612084b9 box12415_6_gram1_run128_eq (box12415_6_gram1_run160_eq)))))

def box12415_6_gram1 : Tree 12 := .close 182 0x7621216021306120321076a871a861a881a721a7a187a2b6b28671867285a875a8b486b4ba94ba846084875376a1a571827187616120a8b984b9b4a961a853a7a875987586b495a4ba94ba8487532153a543513276a1a571a86187613241a3218170214021304320612084b961a853a7a875987586b495a451a48753a54381435132703276a1a5718761a24132414031a32140218170214021304320612084b9b4a953a7987598b486b495a4ba94ba648753a54381435132703276a17081a571a8618761a24132414031a32140212140213043206120b4a953a786b4ba94ba648753a5438143513276a1a24132414031a32140212140213043206120b4a953a7ba946084ba64a543a24132414031a3214021214021304320b4a986b4ba94ba648643a241324140314021214021304320b4a963b4ba94b384ba6432414031402121304320b4a9ba94a894ba643241403121304320b4a9ba94ba6432414031213043203210b4a921a4ba944253
private theorem box12415_6_gram1_checked : box12415_6_gram1.checkToFrom row12415Orientation.signs (fun _ => false) box12415_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box12415_6_gram1_run (by decide +kernel)

private def box12415_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_6_gram0_right.bind (run row12415Orientation.signs 32 0xb4a998b4ba94b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94b4a9ba64b4a9ba94ba6486b9b4a9987598b4ba94ba648753))).map Grid.toRows)
private def box12415_6_gram2_run0 : Option (Grid 12) := box12415_6_gram2_run0Rows.map Grid.ofRows
private theorem box12415_6_gram2_run0_eq : (box12415_6_gram0_right.bind (run row12415Orientation.signs 32 0xb4a998b4ba94b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94b4a9ba64b4a9ba94ba6486b9b4a9987598b4ba94ba648753)) = box12415_6_gram2_run0 := by decide +kernel

private def box12415_6_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_6_gram2_run0.bind (run row12415Orientation.signs 6 0xb4a998b4ba94b4a9ba94ba64))).map Grid.toRows)
private def box12415_6_gram2_run32 : Option (Grid 12) := box12415_6_gram2_run32Rows.map Grid.ofRows
private theorem box12415_6_gram2_run32_eq : (box12415_6_gram2_run0.bind (run row12415Orientation.signs 6 0xb4a998b4ba94b4a9ba94ba64)) = box12415_6_gram2_run32 := by decide +kernel

private theorem box12415_6_gram2_run : box12415_6_gram0_right.bind (run row12415Orientation.signs 38 0xb4a998b4ba94b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94b4a9ba64b4a9ba94ba6486b9b4a9987598b4ba94ba648753) = box12415_6_gram2_run32 :=
  run_from_eq row12415Orientation.signs 32 6 0xb4a998b4ba94b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94b4a9ba64b4a9ba94ba6486b9b4a9987598b4ba94ba648753 box12415_6_gram2_run0_eq (box12415_6_gram2_run32_eq)

private def box12415_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_6_gram2_run32 0 0 1 5 (115294288355272) false).map Grid.toRows)
private def box12415_6_gram2_left : Option (Grid 12) := box12415_6_gram2_leftRows.map Grid.ofRows
private theorem box12415_6_gram2_left_eq : splitChild? row12415Orientation.signs box12415_6_gram2_run32 0 0 1 5 (115294288355272) false = box12415_6_gram2_left := by decide +kernel

private def box12415_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_6_gram2_run32 0 0 1 5 (115294288355272) true).map Grid.toRows)
private def box12415_6_gram2_right : Option (Grid 12) := box12415_6_gram2_rightRows.map Grid.ofRows
private theorem box12415_6_gram2_right_eq : splitChild? row12415Orientation.signs box12415_6_gram2_run32 0 0 1 5 (115294288355272) true = box12415_6_gram2_right := by decide +kernel

private def box12415_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_6_gram2_left.bind (run row12415Orientation.signs 3 0xa87586b4a541))).map Grid.toRows)
private def box12415_6_gram3_run0 : Option (Grid 12) := box12415_6_gram3_run0Rows.map Grid.ofRows
private theorem box12415_6_gram3_run0_eq : (box12415_6_gram2_left.bind (run row12415Orientation.signs 3 0xa87586b4a541)) = box12415_6_gram3_run0 := by decide +kernel

private theorem box12415_6_gram3_run : box12415_6_gram2_left.bind (run row12415Orientation.signs 3 0xa87586b4a541) = box12415_6_gram3_run0 :=
  box12415_6_gram3_run0_eq

private def box12415_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_6_gram3_run0 0 0 3 5 (-66641564686245) false).map Grid.toRows)
private def box12415_6_gram3_left : Option (Grid 12) := box12415_6_gram3_leftRows.map Grid.ofRows
private theorem box12415_6_gram3_left_eq : splitChild? row12415Orientation.signs box12415_6_gram3_run0 0 0 3 5 (-66641564686245) false = box12415_6_gram3_left := by decide +kernel

private def box12415_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_6_gram3_run0 0 0 3 5 (-66641564686245) true).map Grid.toRows)
private def box12415_6_gram3_right : Option (Grid 12) := box12415_6_gram3_rightRows.map Grid.ofRows
private theorem box12415_6_gram3_right_eq : splitChild? row12415Orientation.signs box12415_6_gram3_run0 0 0 3 5 (-66641564686245) true = box12415_6_gram3_right := by decide +kernel

private def box12415_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_6_gram3_left.bind (run row12415Orientation.signs 1 0x4253))).map Grid.toRows)
private def box12415_6_gram4_run0 : Option (Grid 12) := box12415_6_gram4_run0Rows.map Grid.ofRows
private theorem box12415_6_gram4_run0_eq : (box12415_6_gram3_left.bind (run row12415Orientation.signs 1 0x4253)) = box12415_6_gram4_run0 := by decide +kernel

private theorem box12415_6_gram4_run : box12415_6_gram3_left.bind (run row12415Orientation.signs 1 0x4253) = box12415_6_gram4_run0 :=
  box12415_6_gram4_run0_eq

private def box12415_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_6_gram4_run0 0 0 1 5 (69907557819072) false).map Grid.toRows)
private def box12415_6_gram4_left : Option (Grid 12) := box12415_6_gram4_leftRows.map Grid.ofRows
private theorem box12415_6_gram4_left_eq : splitChild? row12415Orientation.signs box12415_6_gram4_run0 0 0 1 5 (69907557819072) false = box12415_6_gram4_left := by decide +kernel

private def box12415_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_6_gram4_run0 0 0 1 5 (69907557819072) true).map Grid.toRows)
private def box12415_6_gram4_right : Option (Grid 12) := box12415_6_gram4_rightRows.map Grid.ofRows
private theorem box12415_6_gram4_right_eq : splitChild? row12415Orientation.signs box12415_6_gram4_run0 0 0 1 5 (69907557819072) true = box12415_6_gram4_right := by decide +kernel

private def box12415_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_6_gram4_left.bind (run row12415Orientation.signs 13 0x817371a5879581959875817595a491a451a4a1549154a571a541))).map Grid.toRows)
private def box12415_6_gram5_run0 : Option (Grid 12) := box12415_6_gram5_run0Rows.map Grid.ofRows
private theorem box12415_6_gram5_run0_eq : (box12415_6_gram4_left.bind (run row12415Orientation.signs 13 0x817371a5879581959875817595a491a451a4a1549154a571a541)) = box12415_6_gram5_run0 := by decide +kernel

private theorem box12415_6_gram5_run : box12415_6_gram4_left.bind (run row12415Orientation.signs 13 0x817371a5879581959875817595a491a451a4a1549154a571a541) = box12415_6_gram5_run0 :=
  box12415_6_gram5_run0_eq

def box12415_6_gram5 : Tree 12 := .close 13 0x817371a5879581959875817595a491a451a4a1549154a571a541
private theorem box12415_6_gram5_checked : box12415_6_gram5.checkToFrom row12415Orientation.signs (fun _ => false) box12415_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box12415_6_gram5_run (by decide +kernel)

private theorem box12415_6_gram6_run : box12415_6_gram4_right.bind (run row12415Orientation.signs 0 0x0) = box12415_6_gram4_right :=
  run_from_zero row12415Orientation.signs 0 box12415_6_gram4_right

private def box12415_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_6_gram4_right 0 0 3 5 (-89930292986378) false).map Grid.toRows)
private def box12415_6_gram6_left : Option (Grid 12) := box12415_6_gram6_leftRows.map Grid.ofRows
private theorem box12415_6_gram6_left_eq : splitChild? row12415Orientation.signs box12415_6_gram4_right 0 0 3 5 (-89930292986378) false = box12415_6_gram6_left := by decide +kernel

private def box12415_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_6_gram4_right 0 0 3 5 (-89930292986378) true).map Grid.toRows)
private def box12415_6_gram6_right : Option (Grid 12) := box12415_6_gram6_rightRows.map Grid.ofRows
private theorem box12415_6_gram6_right_eq : splitChild? row12415Orientation.signs box12415_6_gram4_right 0 0 3 5 (-89930292986378) true = box12415_6_gram6_right := by decide +kernel

private def box12415_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_6_gram6_left.bind (run row12415Orientation.signs 32 0xa761762121306120321021a76187a2b6b286718676857285826586b4ba848253814376a1a8718271a86165214321213061203210b4a9ba84658460848143a871425121303210a8b984b9a875987587532153))).map Grid.toRows)
private def box12415_6_gram7_run0 : Option (Grid 12) := box12415_6_gram7_run0Rows.map Grid.ofRows
private theorem box12415_6_gram7_run0_eq : (box12415_6_gram6_left.bind (run row12415Orientation.signs 32 0xa761762121306120321021a76187a2b6b286718676857285826586b4ba848253814376a1a8718271a86165214321213061203210b4a9ba84658460848143a871425121303210a8b984b9a875987587532153)) = box12415_6_gram7_run0 := by decide +kernel

private def box12415_6_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_6_gram7_run0.bind (run row12415Orientation.signs 9 0xa761762121306120321021a76187a2b6b286))).map Grid.toRows)
private def box12415_6_gram7_run32 : Option (Grid 12) := box12415_6_gram7_run32Rows.map Grid.ofRows
private theorem box12415_6_gram7_run32_eq : (box12415_6_gram7_run0.bind (run row12415Orientation.signs 9 0xa761762121306120321021a76187a2b6b286)) = box12415_6_gram7_run32 := by decide +kernel

private theorem box12415_6_gram7_run : box12415_6_gram6_left.bind (run row12415Orientation.signs 41 0xa761762121306120321021a76187a2b6b286718676857285826586b4ba848253814376a1a8718271a86165214321213061203210b4a9ba84658460848143a871425121303210a8b984b9a875987587532153) = box12415_6_gram7_run32 :=
  run_from_eq row12415Orientation.signs 32 9 0xa761762121306120321021a76187a2b6b286718676857285826586b4ba848253814376a1a8718271a86165214321213061203210b4a9ba84658460848143a871425121303210a8b984b9a875987587532153 box12415_6_gram7_run0_eq (box12415_6_gram7_run32_eq)

def box12415_6_gram7 : Tree 12 := .close 41 0xa761762121306120321021a76187a2b6b286718676857285826586b4ba848253814376a1a8718271a86165214321213061203210b4a9ba84658460848143a871425121303210a8b984b9a875987587532153
private theorem box12415_6_gram7_checked : box12415_6_gram7.checkToFrom row12415Orientation.signs (fun _ => false) box12415_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box12415_6_gram7_run (by decide +kernel)

private def box12415_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_6_gram6_right.bind (run row12415Orientation.signs 4 0x2130327087537053))).map Grid.toRows)
private def box12415_6_gram8_run0 : Option (Grid 12) := box12415_6_gram8_run0Rows.map Grid.ofRows
private theorem box12415_6_gram8_run0_eq : (box12415_6_gram6_right.bind (run row12415Orientation.signs 4 0x2130327087537053)) = box12415_6_gram8_run0 := by decide +kernel

private theorem box12415_6_gram8_run : box12415_6_gram6_right.bind (run row12415Orientation.signs 4 0x2130327087537053) = box12415_6_gram8_run0 :=
  box12415_6_gram8_run0_eq

private def box12415_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_6_gram8_run0 0 0 1 5 (92600923087172) false).map Grid.toRows)
private def box12415_6_gram8_left : Option (Grid 12) := box12415_6_gram8_leftRows.map Grid.ofRows
private theorem box12415_6_gram8_left_eq : splitChild? row12415Orientation.signs box12415_6_gram8_run0 0 0 1 5 (92600923087172) false = box12415_6_gram8_left := by decide +kernel

private def box12415_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_6_gram8_run0 0 0 1 5 (92600923087172) true).map Grid.toRows)
private def box12415_6_gram8_right : Option (Grid 12) := box12415_6_gram8_rightRows.map Grid.ofRows
private theorem box12415_6_gram8_right_eq : splitChild? row12415Orientation.signs box12415_6_gram8_run0 0 0 1 5 (92600923087172) true = box12415_6_gram8_right := by decide +kernel

private def box12415_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_6_gram8_left.bind (run row12415Orientation.signs 32 0xa21021a7a2b6a08686b4ba8471838153b243425181a032402130a8b9b4a942b6b286a0864086a87586b4ba94ba84b384608481438043827143514251a051a5414031324021304310a8b984b9b4a9a875987598b486b495a4ba84a1548143a571a541403132404310a8b984b9a875987595a4a1547153a57142514051a5415031))).map Grid.toRows)
private def box12415_6_gram9_run0 : Option (Grid 12) := box12415_6_gram9_run0Rows.map Grid.ofRows
private theorem box12415_6_gram9_run0_eq : (box12415_6_gram8_left.bind (run row12415Orientation.signs 32 0xa21021a7a2b6a08686b4ba8471838153b243425181a032402130a8b9b4a942b6b286a0864086a87586b4ba94ba84b384608481438043827143514251a051a5414031324021304310a8b984b9b4a9a875987598b486b495a4ba84a1548143a571a541403132404310a8b984b9a875987595a4a1547153a57142514051a5415031)) = box12415_6_gram9_run0 := by decide +kernel

private def box12415_6_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_6_gram9_run0.bind (run row12415Orientation.signs 32 0xa21021a7a2b6a08686b4ba8471838153b243425181a032402130a8b9b4a942b6b286a0864086a87586b4ba94ba84b384608481438043827143514251a051a541))).map Grid.toRows)
private def box12415_6_gram9_run32 : Option (Grid 12) := box12415_6_gram9_run32Rows.map Grid.ofRows
private theorem box12415_6_gram9_run32_eq : (box12415_6_gram9_run0.bind (run row12415Orientation.signs 32 0xa21021a7a2b6a08686b4ba8471838153b243425181a032402130a8b9b4a942b6b286a0864086a87586b4ba94ba84b384608481438043827143514251a051a541)) = box12415_6_gram9_run32 := by decide +kernel

private theorem box12415_6_gram9_run : box12415_6_gram8_left.bind (run row12415Orientation.signs 64 0xa21021a7a2b6a08686b4ba8471838153b243425181a032402130a8b9b4a942b6b286a0864086a87586b4ba94ba84b384608481438043827143514251a051a5414031324021304310a8b984b9b4a9a875987598b486b495a4ba84a1548143a571a541403132404310a8b984b9a875987595a4a1547153a57142514051a5415031) = box12415_6_gram9_run32 :=
  run_from_eq row12415Orientation.signs 32 32 0xa21021a7a2b6a08686b4ba8471838153b243425181a032402130a8b9b4a942b6b286a0864086a87586b4ba94ba84b384608481438043827143514251a051a5414031324021304310a8b984b9b4a9a875987598b486b495a4ba84a1548143a571a541403132404310a8b984b9a875987595a4a1547153a57142514051a5415031 box12415_6_gram9_run0_eq (box12415_6_gram9_run32_eq)

def box12415_6_gram9 : Tree 12 := .close 64 0xa21021a7a2b6a08686b4ba8471838153b243425181a032402130a8b9b4a942b6b286a0864086a87586b4ba94ba84b384608481438043827143514251a051a5414031324021304310a8b984b9b4a9a875987598b486b495a4ba84a1548143a571a541403132404310a8b984b9a875987595a4a1547153a57142514051a5415031
private theorem box12415_6_gram9_checked : box12415_6_gram9.checkToFrom row12415Orientation.signs (fun _ => false) box12415_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box12415_6_gram9_run (by decide +kernel)

private def box12415_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_6_gram8_right.bind (run row12415Orientation.signs 31 0x605260424251654140314321502121306120321042b660842154b24342512130321042b6b384b2434251432121303210b384425143212130321021534251))).map Grid.toRows)
private def box12415_6_gram10_run0 : Option (Grid 12) := box12415_6_gram10_run0Rows.map Grid.ofRows
private theorem box12415_6_gram10_run0_eq : (box12415_6_gram8_right.bind (run row12415Orientation.signs 31 0x605260424251654140314321502121306120321042b660842154b24342512130321042b6b384b2434251432121303210b384425143212130321021534251)) = box12415_6_gram10_run0 := by decide +kernel

private theorem box12415_6_gram10_run : box12415_6_gram8_right.bind (run row12415Orientation.signs 31 0x605260424251654140314321502121306120321042b660842154b24342512130321042b6b384b2434251432121303210b384425143212130321021534251) = box12415_6_gram10_run0 :=
  box12415_6_gram10_run0_eq

def box12415_6_gram10 : Tree 12 := .close 31 0x605260424251654140314321502121306120321042b660842154b24342512130321042b6b384b2434251432121303210b384425143212130321021534251
private theorem box12415_6_gram10_checked : box12415_6_gram10.checkToFrom row12415Orientation.signs (fun _ => false) box12415_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box12415_6_gram10_run (by decide +kernel)

def box12415_6_gram8 : Tree 12 := .split 4 0x2130327087537053 1 5 (92600923087172) box12415_6_gram9 box12415_6_gram10
private theorem box12415_6_gram8_checked : box12415_6_gram8.checkToFrom row12415Orientation.signs (fun _ => false) box12415_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box12415_6_gram8_run box12415_6_gram8_left_eq box12415_6_gram8_right_eq box12415_6_gram9_checked box12415_6_gram10_checked

def box12415_6_gram6 : Tree 12 := .split 0 0x0 3 5 (-89930292986378) box12415_6_gram7 box12415_6_gram8
private theorem box12415_6_gram6_checked : box12415_6_gram6.checkToFrom row12415Orientation.signs (fun _ => false) box12415_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box12415_6_gram6_run box12415_6_gram6_left_eq box12415_6_gram6_right_eq box12415_6_gram7_checked box12415_6_gram8_checked

def box12415_6_gram4 : Tree 12 := .split 1 0x4253 1 5 (69907557819072) box12415_6_gram5 box12415_6_gram6
private theorem box12415_6_gram4_checked : box12415_6_gram4.checkToFrom row12415Orientation.signs (fun _ => false) box12415_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box12415_6_gram4_run box12415_6_gram4_left_eq box12415_6_gram4_right_eq box12415_6_gram5_checked box12415_6_gram6_checked

private def box12415_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_6_gram3_right.bind (run row12415Orientation.signs 13 0x5387875353878753538787535387875353878753538793858753))).map Grid.toRows)
private def box12415_6_gram11_run0 : Option (Grid 12) := box12415_6_gram11_run0Rows.map Grid.ofRows
private theorem box12415_6_gram11_run0_eq : (box12415_6_gram3_right.bind (run row12415Orientation.signs 13 0x5387875353878753538787535387875353878753538793858753)) = box12415_6_gram11_run0 := by decide +kernel

private theorem box12415_6_gram11_run : box12415_6_gram3_right.bind (run row12415Orientation.signs 13 0x5387875353878753538787535387875353878753538793858753) = box12415_6_gram11_run0 :=
  box12415_6_gram11_run0_eq

private def box12415_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_6_gram11_run0 0 0 1 5 (71272266447722) false).map Grid.toRows)
private def box12415_6_gram11_left : Option (Grid 12) := box12415_6_gram11_leftRows.map Grid.ofRows
private theorem box12415_6_gram11_left_eq : splitChild? row12415Orientation.signs box12415_6_gram11_run0 0 0 1 5 (71272266447722) false = box12415_6_gram11_left := by decide +kernel

private def box12415_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_6_gram11_run0 0 0 1 5 (71272266447722) true).map Grid.toRows)
private def box12415_6_gram11_right : Option (Grid 12) := box12415_6_gram11_rightRows.map Grid.ofRows
private theorem box12415_6_gram11_right_eq : splitChild? row12415Orientation.signs box12415_6_gram11_run0 0 0 1 5 (71272266447722) true = box12415_6_gram11_right := by decide +kernel

private def box12415_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_6_gram11_left.bind (run row12415Orientation.signs 7 0x953193a5a37595a49154a571a541))).map Grid.toRows)
private def box12415_6_gram12_run0 : Option (Grid 12) := box12415_6_gram12_run0Rows.map Grid.ofRows
private theorem box12415_6_gram12_run0_eq : (box12415_6_gram11_left.bind (run row12415Orientation.signs 7 0x953193a5a37595a49154a571a541)) = box12415_6_gram12_run0 := by decide +kernel

private theorem box12415_6_gram12_run : box12415_6_gram11_left.bind (run row12415Orientation.signs 7 0x953193a5a37595a49154a571a541) = box12415_6_gram12_run0 :=
  box12415_6_gram12_run0_eq

def box12415_6_gram12 : Tree 12 := .close 7 0x953193a5a37595a49154a571a541
private theorem box12415_6_gram12_checked : box12415_6_gram12.checkToFrom row12415Orientation.signs (fun _ => false) box12415_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box12415_6_gram12_run (by decide +kernel)

private def box12415_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_6_gram11_right.bind (run row12415Orientation.signs 32 0xb4a942b6b28686b4ba94ba84a8b9b4a9ba94ba84a8b9b4a998b4ba94ba84a87182712130b4a98175ba94ba8481537153b4a95387ba94ba84a15487533270b4a9ba94ba847081a871a571b4a95387ba94ba84a154875381537153b4a953878175ba94ba84b4a9ba94ba84875371537053a871a5715031b4a953878175ba84a154875381537153a871a57153878175a154875381537153a571538787537153))).map Grid.toRows)
private def box12415_6_gram13_run0 : Option (Grid 12) := box12415_6_gram13_run0Rows.map Grid.ofRows
private theorem box12415_6_gram13_run0_eq : (box12415_6_gram11_right.bind (run row12415Orientation.signs 32 0xb4a942b6b28686b4ba94ba84a8b9b4a9ba94ba84a8b9b4a998b4ba94ba84a87182712130b4a98175ba94ba8481537153b4a95387ba94ba84a15487533270b4a9ba94ba847081a871a571b4a95387ba94ba84a154875381537153b4a953878175ba94ba84b4a9ba94ba84875371537053a871a5715031b4a953878175ba84a154875381537153a871a57153878175a154875381537153a571538787537153)) = box12415_6_gram13_run0 := by decide +kernel

private def box12415_6_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_6_gram13_run0.bind (run row12415Orientation.signs 32 0xb4a942b6b28686b4ba94ba84a8b9b4a9ba94ba84a8b9b4a998b4ba94ba84a87182712130b4a98175ba94ba8481537153b4a95387ba94ba84a15487533270b4a9ba94ba847081a871a571b4a95387ba94ba84a154875381537153b4a95387))).map Grid.toRows)
private def box12415_6_gram13_run32 : Option (Grid 12) := box12415_6_gram13_run32Rows.map Grid.ofRows
private theorem box12415_6_gram13_run32_eq : (box12415_6_gram13_run0.bind (run row12415Orientation.signs 32 0xb4a942b6b28686b4ba94ba84a8b9b4a9ba94ba84a8b9b4a998b4ba94ba84a87182712130b4a98175ba94ba8481537153b4a95387ba94ba84a15487533270b4a9ba94ba847081a871a571b4a95387ba94ba84a154875381537153b4a95387)) = box12415_6_gram13_run32 := by decide +kernel

private def box12415_6_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_6_gram13_run32.bind (run row12415Orientation.signs 15 0xb4a942b6b28686b4ba94ba84a8b9b4a9ba94ba84a8b9b4a998b4ba94ba84))).map Grid.toRows)
private def box12415_6_gram13_run64 : Option (Grid 12) := box12415_6_gram13_run64Rows.map Grid.ofRows
private theorem box12415_6_gram13_run64_eq : (box12415_6_gram13_run32.bind (run row12415Orientation.signs 15 0xb4a942b6b28686b4ba94ba84a8b9b4a9ba94ba84a8b9b4a998b4ba94ba84)) = box12415_6_gram13_run64 := by decide +kernel

private theorem box12415_6_gram13_run : box12415_6_gram11_right.bind (run row12415Orientation.signs 79 0xb4a942b6b28686b4ba94ba84a8b9b4a9ba94ba84a8b9b4a998b4ba94ba84a87182712130b4a98175ba94ba8481537153b4a95387ba94ba84a15487533270b4a9ba94ba847081a871a571b4a95387ba94ba84a154875381537153b4a953878175ba94ba84b4a9ba94ba84875371537053a871a5715031b4a953878175ba84a154875381537153a871a57153878175a154875381537153a571538787537153) = box12415_6_gram13_run64 :=
  run_from_eq row12415Orientation.signs 32 47 0xb4a942b6b28686b4ba94ba84a8b9b4a9ba94ba84a8b9b4a998b4ba94ba84a87182712130b4a98175ba94ba8481537153b4a95387ba94ba84a15487533270b4a9ba94ba847081a871a571b4a95387ba94ba84a154875381537153b4a953878175ba94ba84b4a9ba94ba84875371537053a871a5715031b4a953878175ba84a154875381537153a871a57153878175a154875381537153a571538787537153 box12415_6_gram13_run0_eq (run_from_eq row12415Orientation.signs 32 15 0xb4a942b6b28686b4ba94ba84a8b9b4a9ba94ba84a8b9b4a998b4ba94ba84a87182712130b4a98175ba94ba8481537153b4a95387ba94ba84a15487533270b4a9ba94ba847081a871a571b4a95387ba94ba84a154875381537153b4a95387 box12415_6_gram13_run32_eq (box12415_6_gram13_run64_eq))

private def box12415_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_6_gram13_run64 0 0 1 5 (93283277401497) false).map Grid.toRows)
private def box12415_6_gram13_left : Option (Grid 12) := box12415_6_gram13_leftRows.map Grid.ofRows
private theorem box12415_6_gram13_left_eq : splitChild? row12415Orientation.signs box12415_6_gram13_run64 0 0 1 5 (93283277401497) false = box12415_6_gram13_left := by decide +kernel

private def box12415_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_6_gram13_run64 0 0 1 5 (93283277401497) true).map Grid.toRows)
private def box12415_6_gram13_right : Option (Grid 12) := box12415_6_gram13_rightRows.map Grid.ofRows
private theorem box12415_6_gram13_right_eq : splitChild? row12415Orientation.signs box12415_6_gram13_run64 0 0 1 5 (93283277401497) true = box12415_6_gram13_right := by decide +kernel

private def box12415_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_6_gram13_left.bind (run row12415Orientation.signs 14 0x605265a1a57161806150652061a86084a154718381536052a5715031))).map Grid.toRows)
private def box12415_6_gram14_run0 : Option (Grid 12) := box12415_6_gram14_run0Rows.map Grid.ofRows
private theorem box12415_6_gram14_run0_eq : (box12415_6_gram13_left.bind (run row12415Orientation.signs 14 0x605265a1a57161806150652061a86084a154718381536052a5715031)) = box12415_6_gram14_run0 := by decide +kernel

private theorem box12415_6_gram14_run : box12415_6_gram13_left.bind (run row12415Orientation.signs 14 0x605265a1a57161806150652061a86084a154718381536052a5715031) = box12415_6_gram14_run0 :=
  box12415_6_gram14_run0_eq

def box12415_6_gram14 : Tree 12 := .close 14 0x605265a1a57161806150652061a86084a154718381536052a5715031
private theorem box12415_6_gram14_checked : box12415_6_gram14.checkToFrom row12415Orientation.signs (fun _ => false) box12415_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box12415_6_gram14_run (by decide +kernel)

private def box12415_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_6_gram13_right.bind (run row12415Orientation.signs 28 0x216421544263425363726172634276a172a1a261435142512130632061204310321061a8a2b642b6b28686b4608421547183815340515031))).map Grid.toRows)
private def box12415_6_gram15_run0 : Option (Grid 12) := box12415_6_gram15_run0Rows.map Grid.ofRows
private theorem box12415_6_gram15_run0_eq : (box12415_6_gram13_right.bind (run row12415Orientation.signs 28 0x216421544263425363726172634276a172a1a261435142512130632061204310321061a8a2b642b6b28686b4608421547183815340515031)) = box12415_6_gram15_run0 := by decide +kernel

private theorem box12415_6_gram15_run : box12415_6_gram13_right.bind (run row12415Orientation.signs 28 0x216421544263425363726172634276a172a1a261435142512130632061204310321061a8a2b642b6b28686b4608421547183815340515031) = box12415_6_gram15_run0 :=
  box12415_6_gram15_run0_eq

def box12415_6_gram15 : Tree 12 := .close 28 0x216421544263425363726172634276a172a1a261435142512130632061204310321061a8a2b642b6b28686b4608421547183815340515031
private theorem box12415_6_gram15_checked : box12415_6_gram15.checkToFrom row12415Orientation.signs (fun _ => false) box12415_6_gram13_right = true :=
  Tree.checkToFrom_close_eq box12415_6_gram15_run (by decide +kernel)

def box12415_6_gram13 : Tree 12 := .split 79 0xb4a942b6b28686b4ba94ba84a8b9b4a9ba94ba84a8b9b4a998b4ba94ba84a87182712130b4a98175ba94ba8481537153b4a95387ba94ba84a15487533270b4a9ba94ba847081a871a571b4a95387ba94ba84a154875381537153b4a953878175ba94ba84b4a9ba94ba84875371537053a871a5715031b4a953878175ba84a154875381537153a871a57153878175a154875381537153a571538787537153 1 5 (93283277401497) box12415_6_gram14 box12415_6_gram15
private theorem box12415_6_gram13_checked : box12415_6_gram13.checkToFrom row12415Orientation.signs (fun _ => false) box12415_6_gram11_right = true :=
  Tree.checkToFrom_split_eq box12415_6_gram13_run box12415_6_gram13_left_eq box12415_6_gram13_right_eq box12415_6_gram14_checked box12415_6_gram15_checked

def box12415_6_gram11 : Tree 12 := .split 13 0x5387875353878753538787535387875353878753538793858753 1 5 (71272266447722) box12415_6_gram12 box12415_6_gram13
private theorem box12415_6_gram11_checked : box12415_6_gram11.checkToFrom row12415Orientation.signs (fun _ => false) box12415_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box12415_6_gram11_run box12415_6_gram11_left_eq box12415_6_gram11_right_eq box12415_6_gram12_checked box12415_6_gram13_checked

def box12415_6_gram3 : Tree 12 := .split 3 0xa87586b4a541 3 5 (-66641564686245) box12415_6_gram4 box12415_6_gram11
private theorem box12415_6_gram3_checked : box12415_6_gram3.checkToFrom row12415Orientation.signs (fun _ => false) box12415_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box12415_6_gram3_run box12415_6_gram3_left_eq box12415_6_gram3_right_eq box12415_6_gram4_checked box12415_6_gram11_checked

private def box12415_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_6_gram2_right.bind (run row12415Orientation.signs 11 0x321021303210213032102130321021303210217586b4))).map Grid.toRows)
private def box12415_6_gram16_run0 : Option (Grid 12) := box12415_6_gram16_run0Rows.map Grid.ofRows
private theorem box12415_6_gram16_run0_eq : (box12415_6_gram2_right.bind (run row12415Orientation.signs 11 0x321021303210213032102130321021303210217586b4)) = box12415_6_gram16_run0 := by decide +kernel

private theorem box12415_6_gram16_run : box12415_6_gram2_right.bind (run row12415Orientation.signs 11 0x321021303210213032102130321021303210217586b4) = box12415_6_gram16_run0 :=
  box12415_6_gram16_run0_eq

private def box12415_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_6_gram16_run0 0 0 3 5 (-66641564686245) false).map Grid.toRows)
private def box12415_6_gram16_left : Option (Grid 12) := box12415_6_gram16_leftRows.map Grid.ofRows
private theorem box12415_6_gram16_left_eq : splitChild? row12415Orientation.signs box12415_6_gram16_run0 0 0 3 5 (-66641564686245) false = box12415_6_gram16_left := by decide +kernel

private def box12415_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_6_gram16_run0 0 0 3 5 (-66641564686245) true).map Grid.toRows)
private def box12415_6_gram16_right : Option (Grid 12) := box12415_6_gram16_rightRows.map Grid.ofRows
private theorem box12415_6_gram16_right_eq : splitChild? row12415Orientation.signs box12415_6_gram16_run0 0 0 3 5 (-66641564686245) true = box12415_6_gram16_right := by decide +kernel

private def box12415_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_6_gram16_left.bind (run row12415Orientation.signs 13 0x6052604242514051654160215021213061203210608421535132))).map Grid.toRows)
private def box12415_6_gram17_run0 : Option (Grid 12) := box12415_6_gram17_run0Rows.map Grid.ofRows
private theorem box12415_6_gram17_run0_eq : (box12415_6_gram16_left.bind (run row12415Orientation.signs 13 0x6052604242514051654160215021213061203210608421535132)) = box12415_6_gram17_run0 := by decide +kernel

private theorem box12415_6_gram17_run : box12415_6_gram16_left.bind (run row12415Orientation.signs 13 0x6052604242514051654160215021213061203210608421535132) = box12415_6_gram17_run0 :=
  box12415_6_gram17_run0_eq

def box12415_6_gram17 : Tree 12 := .close 13 0x6052604242514051654160215021213061203210608421535132
private theorem box12415_6_gram17_checked : box12415_6_gram17.checkToFrom row12415Orientation.signs (fun _ => false) box12415_6_gram16_left = true :=
  Tree.checkToFrom_close_eq box12415_6_gram17_run (by decide +kernel)

private def box12415_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_6_gram16_right.bind (run row12415Orientation.signs 23 0x61848153516261525132657165417621213061203210538761842154875381535132538742b6b286608482738753))).map Grid.toRows)
private def box12415_6_gram18_run0 : Option (Grid 12) := box12415_6_gram18_run0Rows.map Grid.ofRows
private theorem box12415_6_gram18_run0_eq : (box12415_6_gram16_right.bind (run row12415Orientation.signs 23 0x61848153516261525132657165417621213061203210538761842154875381535132538742b6b286608482738753)) = box12415_6_gram18_run0 := by decide +kernel

private theorem box12415_6_gram18_run : box12415_6_gram16_right.bind (run row12415Orientation.signs 23 0x61848153516261525132657165417621213061203210538761842154875381535132538742b6b286608482738753) = box12415_6_gram18_run0 :=
  box12415_6_gram18_run0_eq

def box12415_6_gram18 : Tree 12 := .close 23 0x61848153516261525132657165417621213061203210538761842154875381535132538742b6b286608482738753
private theorem box12415_6_gram18_checked : box12415_6_gram18.checkToFrom row12415Orientation.signs (fun _ => false) box12415_6_gram16_right = true :=
  Tree.checkToFrom_close_eq box12415_6_gram18_run (by decide +kernel)

def box12415_6_gram16 : Tree 12 := .split 11 0x321021303210213032102130321021303210217586b4 3 5 (-66641564686245) box12415_6_gram17 box12415_6_gram18
private theorem box12415_6_gram16_checked : box12415_6_gram16.checkToFrom row12415Orientation.signs (fun _ => false) box12415_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box12415_6_gram16_run box12415_6_gram16_left_eq box12415_6_gram16_right_eq box12415_6_gram17_checked box12415_6_gram18_checked

def box12415_6_gram2 : Tree 12 := .split 38 0xb4a998b4ba94b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94b4a9ba64b4a9ba94ba6486b9b4a9987598b4ba94ba648753 1 5 (115294288355272) box12415_6_gram3 box12415_6_gram16
private theorem box12415_6_gram2_checked : box12415_6_gram2.checkToFrom row12415Orientation.signs (fun _ => false) box12415_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box12415_6_gram2_run box12415_6_gram2_left_eq box12415_6_gram2_right_eq box12415_6_gram3_checked box12415_6_gram16_checked

def box12415_6_gram0 : Tree 12 := .split 23 0x96bab4a9ba94ba64b4a9ba94ba64b4a9ba94ba6440312130b4a9ba6443817081b4a961a4ba648143637243813270 3 5 (-113219021286511) box12415_6_gram1 box12415_6_gram2
private theorem box12415_6_gram0_checked : box12415_6_gram0.checkToFrom row12415Orientation.signs (fun _ => false) box12415_6_start = true :=
  Tree.checkToFrom_split_eq box12415_6_gram0_run box12415_6_gram0_left_eq box12415_6_gram0_right_eq box12415_6_gram1_checked box12415_6_gram2_checked

def box12415_6 : CoherenceTree 12 := .box box12415_6_gram0

theorem box12415_6_checked : box12415_6.withAngles row12415Pattern row12415Orientation.signs row12415Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12415Pattern) (s := row12415Orientation.signs) (cuts := row12415Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box12415_6_gram0)
    box12415_6_start_eq box12415_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
