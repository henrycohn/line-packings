module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18785Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18785Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18785 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18785_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18785Pattern row18785Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box18785_8_start : Option (Grid 12) := box18785_8_startRows.map Grid.ofRows
private theorem box18785_8_start_eq : (some (angleStart row18785Pattern row18785Cuts (207482242207841, 207851678114774))) = box18785_8_start := by decide +kernel

private def box18785_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18785_8_start.bind (run row18785Orientation.signs 24 0x2130321087b9b86521536532321021532130321021532130321021532130321085937263b85398532153437121303210))).map Grid.toRows)
private def box18785_8_gram0_run0 : Option (Grid 12) := box18785_8_gram0_run0Rows.map Grid.ofRows
private theorem box18785_8_gram0_run0_eq : (box18785_8_start.bind (run row18785Orientation.signs 24 0x2130321087b9b86521536532321021532130321021532130321021532130321085937263b85398532153437121303210)) = box18785_8_gram0_run0 := by decide +kernel

private theorem box18785_8_gram0_run : box18785_8_start.bind (run row18785Orientation.signs 24 0x2130321087b9b86521536532321021532130321021532130321021532130321085937263b85398532153437121303210) = box18785_8_gram0_run0 :=
  box18785_8_gram0_run0_eq

private def box18785_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18785Orientation.signs box18785_8_gram0_run0 0 0 7 8 (112692883672221) false).map Grid.toRows)
private def box18785_8_gram0_left : Option (Grid 12) := box18785_8_gram0_leftRows.map Grid.ofRows
private theorem box18785_8_gram0_left_eq : splitChild? row18785Orientation.signs box18785_8_gram0_run0 0 0 7 8 (112692883672221) false = box18785_8_gram0_left := by decide +kernel

private def box18785_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18785Orientation.signs box18785_8_gram0_run0 0 0 7 8 (112692883672221) true).map Grid.toRows)
private def box18785_8_gram0_right : Option (Grid 12) := box18785_8_gram0_rightRows.map Grid.ofRows
private theorem box18785_8_gram0_right_eq : splitChild? row18785Orientation.signs box18785_8_gram0_run0 0 0 7 8 (112692883672221) true = box18785_8_gram0_right := by decide +kernel

private def box18785_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18785_8_gram0_left.bind (run row18785Orientation.signs 32 0x406260426432603243a1326142316031403163214321213032104286a19561848293216382539132613264312130321093a761848593a9832163925364326132a341423121306120321093a74286618482932163825343926152a3416431423160312130321093a76184a9532153439261526532603243a1a9416431423121303210a3876184918321536152653287a143a142512130321081a76487a3878173215321303210))).map Grid.toRows)
private def box18785_8_gram1_run0 : Option (Grid 12) := box18785_8_gram1_run0Rows.map Grid.ofRows
private theorem box18785_8_gram1_run0_eq : (box18785_8_gram0_left.bind (run row18785Orientation.signs 32 0x406260426432603243a1326142316031403163214321213032104286a19561848293216382539132613264312130321093a761848593a9832163925364326132a341423121306120321093a74286618482932163825343926152a3416431423160312130321093a76184a9532153439261526532603243a1a9416431423121303210a3876184918321536152653287a143a142512130321081a76487a3878173215321303210)) = box18785_8_gram1_run0 := by decide +kernel

private def box18785_8_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18785_8_gram1_run0.bind (run row18785Orientation.signs 32 0x406260426432603243a1326142316031403163214321213032104286a19561848293216382539132613264312130321093a761848593a9832163925364326132a341423121306120321093a74286618482932163825343926152a34164314231603121303210))).map Grid.toRows)
private def box18785_8_gram1_run32 : Option (Grid 12) := box18785_8_gram1_run32Rows.map Grid.ofRows
private theorem box18785_8_gram1_run32_eq : (box18785_8_gram1_run0.bind (run row18785Orientation.signs 32 0x406260426432603243a1326142316031403163214321213032104286a19561848293216382539132613264312130321093a761848593a9832163925364326132a341423121306120321093a74286618482932163825343926152a34164314231603121303210)) = box18785_8_gram1_run32 := by decide +kernel

private def box18785_8_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18785_8_gram1_run32.bind (run row18785Orientation.signs 19 0x406260426432603243a1326142316031403163214321213032104286a1956184829321638253))).map Grid.toRows)
private def box18785_8_gram1_run64 : Option (Grid 12) := box18785_8_gram1_run64Rows.map Grid.ofRows
private theorem box18785_8_gram1_run64_eq : (box18785_8_gram1_run32.bind (run row18785Orientation.signs 19 0x406260426432603243a1326142316031403163214321213032104286a1956184829321638253)) = box18785_8_gram1_run64 := by decide +kernel

private theorem box18785_8_gram1_run : box18785_8_gram0_left.bind (run row18785Orientation.signs 83 0x406260426432603243a1326142316031403163214321213032104286a19561848293216382539132613264312130321093a761848593a9832163925364326132a341423121306120321093a74286618482932163825343926152a3416431423160312130321093a76184a9532153439261526532603243a1a9416431423121303210a3876184918321536152653287a143a142512130321081a76487a3878173215321303210) = box18785_8_gram1_run64 :=
  run_from_eq row18785Orientation.signs 32 51 0x406260426432603243a1326142316031403163214321213032104286a19561848293216382539132613264312130321093a761848593a9832163925364326132a341423121306120321093a74286618482932163825343926152a3416431423160312130321093a76184a9532153439261526532603243a1a9416431423121303210a3876184918321536152653287a143a142512130321081a76487a3878173215321303210 box18785_8_gram1_run0_eq (run_from_eq row18785Orientation.signs 32 19 0x406260426432603243a1326142316031403163214321213032104286a19561848293216382539132613264312130321093a761848593a9832163925364326132a341423121306120321093a74286618482932163825343926152a34164314231603121303210 box18785_8_gram1_run32_eq (box18785_8_gram1_run64_eq))

def box18785_8_gram1 : Tree 12 := .close 83 0x406260426432603243a1326142316031403163214321213032104286a19561848293216382539132613264312130321093a761848593a9832163925364326132a341423121306120321093a74286618482932163825343926152a3416431423160312130321093a76184a9532153439261526532603243a1a9416431423121303210a3876184918321536152653287a143a142512130321081a76487a3878173215321303210
private theorem box18785_8_gram1_checked : box18785_8_gram1.checkToFrom row18785Orientation.signs (fun _ => false) box18785_8_gram0_left = true :=
  Tree.checkToFrom_close_eq box18785_8_gram1_run (by decide +kernel)

private def box18785_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18785_8_gram0_right.bind (run row18785Orientation.signs 15 0x213032102153321021536032502121303210213032106487817421533210))).map Grid.toRows)
private def box18785_8_gram2_run0 : Option (Grid 12) := box18785_8_gram2_run0Rows.map Grid.ofRows
private theorem box18785_8_gram2_run0_eq : (box18785_8_gram0_right.bind (run row18785Orientation.signs 15 0x213032102153321021536032502121303210213032106487817421533210)) = box18785_8_gram2_run0 := by decide +kernel

private theorem box18785_8_gram2_run : box18785_8_gram0_right.bind (run row18785Orientation.signs 15 0x213032102153321021536032502121303210213032106487817421533210) = box18785_8_gram2_run0 :=
  box18785_8_gram2_run0_eq

private def box18785_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18785Orientation.signs box18785_8_gram2_run0 0 0 7 8 (140792371893078) false).map Grid.toRows)
private def box18785_8_gram2_left : Option (Grid 12) := box18785_8_gram2_leftRows.map Grid.ofRows
private theorem box18785_8_gram2_left_eq : splitChild? row18785Orientation.signs box18785_8_gram2_run0 0 0 7 8 (140792371893078) false = box18785_8_gram2_left := by decide +kernel

private def box18785_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18785Orientation.signs box18785_8_gram2_run0 0 0 7 8 (140792371893078) true).map Grid.toRows)
private def box18785_8_gram2_right : Option (Grid 12) := box18785_8_gram2_rightRows.map Grid.ofRows
private theorem box18785_8_gram2_right_eq : splitChild? row18785Orientation.signs box18785_8_gram2_run0 0 0 7 8 (140792371893078) true = box18785_8_gram2_right := by decide +kernel

private def box18785_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18785_8_gram2_left.bind (run row18785Orientation.signs 2 0xa953a387))).map Grid.toRows)
private def box18785_8_gram3_run0 : Option (Grid 12) := box18785_8_gram3_run0Rows.map Grid.ofRows
private theorem box18785_8_gram3_run0_eq : (box18785_8_gram2_left.bind (run row18785Orientation.signs 2 0xa953a387)) = box18785_8_gram3_run0 := by decide +kernel

private theorem box18785_8_gram3_run : box18785_8_gram2_left.bind (run row18785Orientation.signs 2 0xa953a387) = box18785_8_gram3_run0 :=
  box18785_8_gram3_run0_eq

private def box18785_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18785Orientation.signs box18785_8_gram3_run0 0 0 8 9 (51121752778724) false).map Grid.toRows)
private def box18785_8_gram3_left : Option (Grid 12) := box18785_8_gram3_leftRows.map Grid.ofRows
private theorem box18785_8_gram3_left_eq : splitChild? row18785Orientation.signs box18785_8_gram3_run0 0 0 8 9 (51121752778724) false = box18785_8_gram3_left := by decide +kernel

private def box18785_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18785Orientation.signs box18785_8_gram3_run0 0 0 8 9 (51121752778724) true).map Grid.toRows)
private def box18785_8_gram3_right : Option (Grid 12) := box18785_8_gram3_rightRows.map Grid.ofRows
private theorem box18785_8_gram3_right_eq : splitChild? row18785Orientation.signs box18785_8_gram3_run0 0 0 8 9 (51121752778724) true = box18785_8_gram3_right := by decide +kernel

private theorem box18785_8_gram4_run : box18785_8_gram3_left.bind (run row18785Orientation.signs 0 0x0) = box18785_8_gram3_left :=
  run_from_zero row18785Orientation.signs 0 box18785_8_gram3_left

private def box18785_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18785Orientation.signs box18785_8_gram3_left 0 0 7 8 (126742627782649) false).map Grid.toRows)
private def box18785_8_gram4_left : Option (Grid 12) := box18785_8_gram4_leftRows.map Grid.ofRows
private theorem box18785_8_gram4_left_eq : splitChild? row18785Orientation.signs box18785_8_gram3_left 0 0 7 8 (126742627782649) false = box18785_8_gram4_left := by decide +kernel

private def box18785_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18785Orientation.signs box18785_8_gram3_left 0 0 7 8 (126742627782649) true).map Grid.toRows)
private def box18785_8_gram4_right : Option (Grid 12) := box18785_8_gram4_rightRows.map Grid.ofRows
private theorem box18785_8_gram4_right_eq : splitChild? row18785Orientation.signs box18785_8_gram3_left 0 0 7 8 (126742627782649) true = box18785_8_gram4_right := by decide +kernel

private def box18785_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18785_8_gram4_left.bind (run row18785Orientation.signs 32 0x431040626432603232614231403143212130632032104286219461846084829380938143904264329132613243a1423140314321213061203210428692a5a19521a46084a2938293913243a190514231428692a5a195a2938293a98391839253913243a193a743a781a7a987a387))).map Grid.toRows)
private def box18785_8_gram5_run0 : Option (Grid 12) := box18785_8_gram5_run0Rows.map Grid.ofRows
private theorem box18785_8_gram5_run0_eq : (box18785_8_gram4_left.bind (run row18785Orientation.signs 32 0x431040626432603232614231403143212130632032104286219461846084829380938143904264329132613243a1423140314321213061203210428692a5a19521a46084a2938293913243a190514231428692a5a195a2938293a98391839253913243a193a743a781a7a987a387)) = box18785_8_gram5_run0 := by decide +kernel

private def box18785_8_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18785_8_gram5_run0.bind (run row18785Orientation.signs 23 0x431040626432603232614231403143212130632032104286219461846084829380938143904264329132613243a1))).map Grid.toRows)
private def box18785_8_gram5_run32 : Option (Grid 12) := box18785_8_gram5_run32Rows.map Grid.ofRows
private theorem box18785_8_gram5_run32_eq : (box18785_8_gram5_run0.bind (run row18785Orientation.signs 23 0x431040626432603232614231403143212130632032104286219461846084829380938143904264329132613243a1)) = box18785_8_gram5_run32 := by decide +kernel

private theorem box18785_8_gram5_run : box18785_8_gram4_left.bind (run row18785Orientation.signs 55 0x431040626432603232614231403143212130632032104286219461846084829380938143904264329132613243a1423140314321213061203210428692a5a19521a46084a2938293913243a190514231428692a5a195a2938293a98391839253913243a193a743a781a7a987a387) = box18785_8_gram5_run32 :=
  run_from_eq row18785Orientation.signs 32 23 0x431040626432603232614231403143212130632032104286219461846084829380938143904264329132613243a1423140314321213061203210428692a5a19521a46084a2938293913243a190514231428692a5a195a2938293a98391839253913243a193a743a781a7a987a387 box18785_8_gram5_run0_eq (box18785_8_gram5_run32_eq)

def box18785_8_gram5 : Tree 12 := .close 55 0x431040626432603232614231403143212130632032104286219461846084829380938143904264329132613243a1423140314321213061203210428692a5a19521a46084a2938293913243a190514231428692a5a195a2938293a98391839253913243a193a743a781a7a987a387
private theorem box18785_8_gram5_checked : box18785_8_gram5.checkToFrom row18785Orientation.signs (fun _ => false) box18785_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box18785_8_gram5_run (by decide +kernel)

private def box18785_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18785_8_gram4_right.bind (run row18785Orientation.signs 32 0x216021303210618481642163643261326032326142316031632143212130321081a76184718321638143613243a14321213032104286829321632130321092a5a2932163613221303210216321306120321061842163612081a761846084718393a743a781a7a9876487a38781747183))).map Grid.toRows)
private def box18785_8_gram6_run0 : Option (Grid 12) := box18785_8_gram6_run0Rows.map Grid.ofRows
private theorem box18785_8_gram6_run0_eq : (box18785_8_gram4_right.bind (run row18785Orientation.signs 32 0x216021303210618481642163643261326032326142316031632143212130321081a76184718321638143613243a14321213032104286829321632130321092a5a2932163613221303210216321306120321061842163612081a761846084718393a743a781a7a9876487a38781747183)) = box18785_8_gram6_run0 := by decide +kernel

private def box18785_8_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18785_8_gram6_run0.bind (run row18785Orientation.signs 24 0x216021303210618481642163643261326032326142316031632143212130321081a76184718321638143613243a14321))).map Grid.toRows)
private def box18785_8_gram6_run32 : Option (Grid 12) := box18785_8_gram6_run32Rows.map Grid.ofRows
private theorem box18785_8_gram6_run32_eq : (box18785_8_gram6_run0.bind (run row18785Orientation.signs 24 0x216021303210618481642163643261326032326142316031632143212130321081a76184718321638143613243a14321)) = box18785_8_gram6_run32 := by decide +kernel

private theorem box18785_8_gram6_run : box18785_8_gram4_right.bind (run row18785Orientation.signs 56 0x216021303210618481642163643261326032326142316031632143212130321081a76184718321638143613243a14321213032104286829321632130321092a5a2932163613221303210216321306120321061842163612081a761846084718393a743a781a7a9876487a38781747183) = box18785_8_gram6_run32 :=
  run_from_eq row18785Orientation.signs 32 24 0x216021303210618481642163643261326032326142316031632143212130321081a76184718321638143613243a14321213032104286829321632130321092a5a2932163613221303210216321306120321061842163612081a761846084718393a743a781a7a9876487a38781747183 box18785_8_gram6_run0_eq (box18785_8_gram6_run32_eq)

def box18785_8_gram6 : Tree 12 := .close 56 0x216021303210618481642163643261326032326142316031632143212130321081a76184718321638143613243a14321213032104286829321632130321092a5a2932163613221303210216321306120321061842163612081a761846084718393a743a781a7a9876487a38781747183
private theorem box18785_8_gram6_checked : box18785_8_gram6.checkToFrom row18785Orientation.signs (fun _ => false) box18785_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box18785_8_gram6_run (by decide +kernel)

def box18785_8_gram4 : Tree 12 := .split 0 0x0 7 8 (126742627782649) box18785_8_gram5 box18785_8_gram6
private theorem box18785_8_gram4_checked : box18785_8_gram4.checkToFrom row18785Orientation.signs (fun _ => false) box18785_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box18785_8_gram4_run box18785_8_gram4_left_eq box18785_8_gram4_right_eq box18785_8_gram5_checked box18785_8_gram6_checked

private def box18785_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18785_8_gram3_right.bind (run row18785Orientation.signs 14 0x90844051502154902150213032105098219590859184908485939083))).map Grid.toRows)
private def box18785_8_gram7_run0 : Option (Grid 12) := box18785_8_gram7_run0Rows.map Grid.ofRows
private theorem box18785_8_gram7_run0_eq : (box18785_8_gram3_right.bind (run row18785Orientation.signs 14 0x90844051502154902150213032105098219590859184908485939083)) = box18785_8_gram7_run0 := by decide +kernel

private theorem box18785_8_gram7_run : box18785_8_gram3_right.bind (run row18785Orientation.signs 14 0x90844051502154902150213032105098219590859184908485939083) = box18785_8_gram7_run0 :=
  box18785_8_gram7_run0_eq

def box18785_8_gram7 : Tree 12 := .close 14 0x90844051502154902150213032105098219590859184908485939083
private theorem box18785_8_gram7_checked : box18785_8_gram7.checkToFrom row18785Orientation.signs (fun _ => false) box18785_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box18785_8_gram7_run (by decide +kernel)

def box18785_8_gram3 : Tree 12 := .split 2 0xa953a387 8 9 (51121752778724) box18785_8_gram4 box18785_8_gram7
private theorem box18785_8_gram3_checked : box18785_8_gram3.checkToFrom row18785Orientation.signs (fun _ => false) box18785_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box18785_8_gram3_run box18785_8_gram3_left_eq box18785_8_gram3_right_eq box18785_8_gram4_checked box18785_8_gram7_checked

private def box18785_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18785_8_gram2_right.bind (run row18785Orientation.signs 30 0x6321213061203210217660846174718372a1a27172612130321087b976b996b721766174718376b9729898b796b781a7b89796876487768481747183))).map Grid.toRows)
private def box18785_8_gram8_run0 : Option (Grid 12) := box18785_8_gram8_run0Rows.map Grid.ofRows
private theorem box18785_8_gram8_run0_eq : (box18785_8_gram2_right.bind (run row18785Orientation.signs 30 0x6321213061203210217660846174718372a1a27172612130321087b976b996b721766174718376b9729898b796b781a7b89796876487768481747183)) = box18785_8_gram8_run0 := by decide +kernel

private theorem box18785_8_gram8_run : box18785_8_gram2_right.bind (run row18785Orientation.signs 30 0x6321213061203210217660846174718372a1a27172612130321087b976b996b721766174718376b9729898b796b781a7b89796876487768481747183) = box18785_8_gram8_run0 :=
  box18785_8_gram8_run0_eq

def box18785_8_gram8 : Tree 12 := .close 30 0x6321213061203210217660846174718372a1a27172612130321087b976b996b721766174718376b9729898b796b781a7b89796876487768481747183
private theorem box18785_8_gram8_checked : box18785_8_gram8.checkToFrom row18785Orientation.signs (fun _ => false) box18785_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box18785_8_gram8_run (by decide +kernel)

def box18785_8_gram2 : Tree 12 := .split 15 0x213032102153321021536032502121303210213032106487817421533210 7 8 (140792371893078) box18785_8_gram3 box18785_8_gram8
private theorem box18785_8_gram2_checked : box18785_8_gram2.checkToFrom row18785Orientation.signs (fun _ => false) box18785_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box18785_8_gram2_run box18785_8_gram2_left_eq box18785_8_gram2_right_eq box18785_8_gram3_checked box18785_8_gram8_checked

def box18785_8_gram0 : Tree 12 := .split 24 0x2130321087b9b86521536532321021532130321021532130321021532130321085937263b85398532153437121303210 7 8 (112692883672221) box18785_8_gram1 box18785_8_gram2
private theorem box18785_8_gram0_checked : box18785_8_gram0.checkToFrom row18785Orientation.signs (fun _ => false) box18785_8_start = true :=
  Tree.checkToFrom_split_eq box18785_8_gram0_run box18785_8_gram0_left_eq box18785_8_gram0_right_eq box18785_8_gram1_checked box18785_8_gram2_checked

def box18785_8 : CoherenceTree 12 := .box box18785_8_gram0

theorem box18785_8_checked : box18785_8.withAngles row18785Pattern row18785Orientation.signs row18785Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18785Pattern) (s := row18785Orientation.signs) (cuts := row18785Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box18785_8_gram0)
    box18785_8_start_eq box18785_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
