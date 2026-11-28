module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21898Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21898Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21898 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21898_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21898Pattern row21898Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box21898_9_start : Option (Grid 12) := box21898_9_startRows.map Grid.ofRows
private theorem box21898_9_start_eq : (some (angleStart row21898Pattern row21898Cuts (207112806300908, 207482242207841))) = box21898_9_start := by decide +kernel

private def box21898_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_9_start.bind (run row21898Orientation.signs 32 0xb175a17521303210a7b8a7b521537532b781537121303210b3a5ba857385b1752153b78153712130321085baba857385b1752153b78185715371735121303210))).map Grid.toRows)
private def box21898_9_gram0_run0 : Option (Grid 12) := box21898_9_gram0_run0Rows.map Grid.ofRows
private theorem box21898_9_gram0_run0_eq : (box21898_9_start.bind (run row21898Orientation.signs 32 0xb175a17521303210a7b8a7b521537532b781537121303210b3a5ba857385b1752153b78153712130321085baba857385b1752153b78185715371735121303210)) = box21898_9_gram0_run0 := by decide +kernel

private theorem box21898_9_gram0_run : box21898_9_start.bind (run row21898Orientation.signs 32 0xb175a17521303210a7b8a7b521537532b781537121303210b3a5ba857385b1752153b78153712130321085baba857385b1752153b78185715371735121303210) = box21898_9_gram0_run0 :=
  box21898_9_gram0_run0_eq

private def box21898_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_9_gram0_run0 0 0 2 4 (-93891949984597) false).map Grid.toRows)
private def box21898_9_gram0_left : Option (Grid 12) := box21898_9_gram0_leftRows.map Grid.ofRows
private theorem box21898_9_gram0_left_eq : splitChild? row21898Orientation.signs box21898_9_gram0_run0 0 0 2 4 (-93891949984597) false = box21898_9_gram0_left := by decide +kernel

private def box21898_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_9_gram0_run0 0 0 2 4 (-93891949984597) true).map Grid.toRows)
private def box21898_9_gram0_right : Option (Grid 12) := box21898_9_gram0_rightRows.map Grid.ofRows
private theorem box21898_9_gram0_right_eq : splitChild? row21898Orientation.signs box21898_9_gram0_run0 0 0 2 4 (-93891949984597) true = box21898_9_gram0_right := by decide +kernel

private def box21898_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_9_gram0_left.bind (run row21898Orientation.signs 22 0x43a263b9b674a274b4a884a7a1b5b48121303210a7b8b175215376a284a2b781827121303210b17521537532))).map Grid.toRows)
private def box21898_9_gram1_run0 : Option (Grid 12) := box21898_9_gram1_run0Rows.map Grid.ofRows
private theorem box21898_9_gram1_run0_eq : (box21898_9_gram0_left.bind (run row21898Orientation.signs 22 0x43a263b9b674a274b4a884a7a1b5b48121303210a7b8b175215376a284a2b781827121303210b17521537532)) = box21898_9_gram1_run0 := by decide +kernel

private theorem box21898_9_gram1_run : box21898_9_gram0_left.bind (run row21898Orientation.signs 22 0x43a263b9b674a274b4a884a7a1b5b48121303210a7b8b175215376a284a2b781827121303210b17521537532) = box21898_9_gram1_run0 :=
  box21898_9_gram1_run0_eq

private def box21898_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_9_gram1_run0 0 0 1 2 (83836418461900) false).map Grid.toRows)
private def box21898_9_gram1_left : Option (Grid 12) := box21898_9_gram1_leftRows.map Grid.ofRows
private theorem box21898_9_gram1_left_eq : splitChild? row21898Orientation.signs box21898_9_gram1_run0 0 0 1 2 (83836418461900) false = box21898_9_gram1_left := by decide +kernel

private def box21898_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_9_gram1_run0 0 0 1 2 (83836418461900) true).map Grid.toRows)
private def box21898_9_gram1_right : Option (Grid 12) := box21898_9_gram1_rightRows.map Grid.ofRows
private theorem box21898_9_gram1_right_eq : splitChild? row21898Orientation.signs box21898_9_gram1_run0 0 0 1 2 (83836418461900) true = box21898_9_gram1_right := by decide +kernel

private def box21898_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_9_gram1_left.bind (run row21898Orientation.signs 32 0x436243515421321063b9b3a5ba85b674215342a0b4909460a3b8b7a8b4a884a76072b352b052a73270b140b18571b251b051a05170513210a3b8b3a5b1a5b17571a4b28321536372b352b052a7327532a132b251325153215021))).map Grid.toRows)
private def box21898_9_gram2_run0 : Option (Grid 12) := box21898_9_gram2_run0Rows.map Grid.ofRows
private theorem box21898_9_gram2_run0_eq : (box21898_9_gram1_left.bind (run row21898Orientation.signs 32 0x436243515421321063b9b3a5ba85b674215342a0b4909460a3b8b7a8b4a884a76072b352b052a73270b140b18571b251b051a05170513210a3b8b3a5b1a5b17571a4b28321536372b352b052a7327532a132b251325153215021)) = box21898_9_gram2_run0 := by decide +kernel

private def box21898_9_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_9_gram2_run0.bind (run row21898Orientation.signs 13 0x436243515421321063b9b3a5ba85b674215342a0b4909460a3b8))).map Grid.toRows)
private def box21898_9_gram2_run32 : Option (Grid 12) := box21898_9_gram2_run32Rows.map Grid.ofRows
private theorem box21898_9_gram2_run32_eq : (box21898_9_gram2_run0.bind (run row21898Orientation.signs 13 0x436243515421321063b9b3a5ba85b674215342a0b4909460a3b8)) = box21898_9_gram2_run32 := by decide +kernel

private theorem box21898_9_gram2_run : box21898_9_gram1_left.bind (run row21898Orientation.signs 45 0x436243515421321063b9b3a5ba85b674215342a0b4909460a3b8b7a8b4a884a76072b352b052a73270b140b18571b251b051a05170513210a3b8b3a5b1a5b17571a4b28321536372b352b052a7327532a132b251325153215021) = box21898_9_gram2_run32 :=
  run_from_eq row21898Orientation.signs 32 13 0x436243515421321063b9b3a5ba85b674215342a0b4909460a3b8b7a8b4a884a76072b352b052a73270b140b18571b251b051a05170513210a3b8b3a5b1a5b17571a4b28321536372b352b052a7327532a132b251325153215021 box21898_9_gram2_run0_eq (box21898_9_gram2_run32_eq)

def box21898_9_gram2 : Tree 12 := .close 45 0x436243515421321063b9b3a5ba85b674215342a0b4909460a3b8b7a8b4a884a76072b352b052a73270b140b18571b251b051a05170513210a3b8b3a5b1a5b17571a4b28321536372b352b052a7327532a132b251325153215021
private theorem box21898_9_gram2_checked : box21898_9_gram2.checkToFrom row21898Orientation.signs (fun _ => false) box21898_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box21898_9_gram2_run (by decide +kernel)

private def box21898_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_9_gram1_right.bind (run row21898Orientation.signs 16 0xba74b493946363724362b35276426342a732b251a34142317321432121303210))).map Grid.toRows)
private def box21898_9_gram3_run0 : Option (Grid 12) := box21898_9_gram3_run0Rows.map Grid.ofRows
private theorem box21898_9_gram3_run0_eq : (box21898_9_gram1_right.bind (run row21898Orientation.signs 16 0xba74b493946363724362b35276426342a732b251a34142317321432121303210)) = box21898_9_gram3_run0 := by decide +kernel

private theorem box21898_9_gram3_run : box21898_9_gram1_right.bind (run row21898Orientation.signs 16 0xba74b493946363724362b35276426342a732b251a34142317321432121303210) = box21898_9_gram3_run0 :=
  box21898_9_gram3_run0_eq

def box21898_9_gram3 : Tree 12 := .close 16 0xba74b493946363724362b35276426342a732b251a34142317321432121303210
private theorem box21898_9_gram3_checked : box21898_9_gram3.checkToFrom row21898Orientation.signs (fun _ => false) box21898_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box21898_9_gram3_run (by decide +kernel)

def box21898_9_gram1 : Tree 12 := .split 22 0x43a263b9b674a274b4a884a7a1b5b48121303210a7b8b175215376a284a2b781827121303210b17521537532 1 2 (83836418461900) box21898_9_gram2 box21898_9_gram3
private theorem box21898_9_gram1_checked : box21898_9_gram1.checkToFrom row21898Orientation.signs (fun _ => false) box21898_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box21898_9_gram1_run box21898_9_gram1_left_eq box21898_9_gram1_right_eq box21898_9_gram2_checked box21898_9_gram3_checked

private def box21898_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_9_gram0_right.bind (run row21898Orientation.signs 25 0x548784a7215382713210a7b8a1b5b17521537532b78121303210b17521537532b78121303210b17521537532b78121303210))).map Grid.toRows)
private def box21898_9_gram4_run0 : Option (Grid 12) := box21898_9_gram4_run0Rows.map Grid.ofRows
private theorem box21898_9_gram4_run0_eq : (box21898_9_gram0_right.bind (run row21898Orientation.signs 25 0x548784a7215382713210a7b8a1b5b17521537532b78121303210b17521537532b78121303210b17521537532b78121303210)) = box21898_9_gram4_run0 := by decide +kernel

private theorem box21898_9_gram4_run : box21898_9_gram0_right.bind (run row21898Orientation.signs 25 0x548784a7215382713210a7b8a1b5b17521537532b78121303210b17521537532b78121303210b17521537532b78121303210) = box21898_9_gram4_run0 :=
  box21898_9_gram4_run0_eq

private def box21898_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_9_gram4_run0 0 0 2 4 (-58604678423256) false).map Grid.toRows)
private def box21898_9_gram4_left : Option (Grid 12) := box21898_9_gram4_leftRows.map Grid.ofRows
private theorem box21898_9_gram4_left_eq : splitChild? row21898Orientation.signs box21898_9_gram4_run0 0 0 2 4 (-58604678423256) false = box21898_9_gram4_left := by decide +kernel

private def box21898_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_9_gram4_run0 0 0 2 4 (-58604678423256) true).map Grid.toRows)
private def box21898_9_gram4_right : Option (Grid 12) := box21898_9_gram4_rightRows.map Grid.ofRows
private theorem box21898_9_gram4_right_eq : splitChild? row21898Orientation.signs box21898_9_gram4_run0 0 0 2 4 (-58604678423256) true = box21898_9_gram4_right := by decide +kernel

private def box21898_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_9_gram4_left.bind (run row21898Orientation.signs 3 0xa27443a27642))).map Grid.toRows)
private def box21898_9_gram5_run0 : Option (Grid 12) := box21898_9_gram5_run0Rows.map Grid.ofRows
private theorem box21898_9_gram5_run0_eq : (box21898_9_gram4_left.bind (run row21898Orientation.signs 3 0xa27443a27642)) = box21898_9_gram5_run0 := by decide +kernel

private theorem box21898_9_gram5_run : box21898_9_gram4_left.bind (run row21898Orientation.signs 3 0xa27443a27642) = box21898_9_gram5_run0 :=
  box21898_9_gram5_run0_eq

private def box21898_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_9_gram5_run0 0 0 1 2 (83836418461900) false).map Grid.toRows)
private def box21898_9_gram5_left : Option (Grid 12) := box21898_9_gram5_leftRows.map Grid.ofRows
private theorem box21898_9_gram5_left_eq : splitChild? row21898Orientation.signs box21898_9_gram5_run0 0 0 1 2 (83836418461900) false = box21898_9_gram5_left := by decide +kernel

private def box21898_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_9_gram5_run0 0 0 1 2 (83836418461900) true).map Grid.toRows)
private def box21898_9_gram5_right : Option (Grid 12) := box21898_9_gram5_rightRows.map Grid.ofRows
private theorem box21898_9_gram5_right_eq : splitChild? row21898Orientation.signs box21898_9_gram5_run0 0 0 1 2 (83836418461900) true = box21898_9_gram5_right := by decide +kernel

private def box21898_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_9_gram5_left.bind (run row21898Orientation.signs 32 0xa1646153a6326130321063b9a3b8b396a2b5a1b5b175215363726072b35275b170b1b781b271b251b05153215021b6a0b690321063b9b7a8b3a5b1a5ba85b17571a4b674a67421536072b052a142a7327532b7818571b251a051a3215321702150213210b7a8a2b5a1b5b4a5b1a57385b475b17571a470a4b2832153b352a1427042a7327532543270324351b2513251a05140515431532143215021))).map Grid.toRows)
private def box21898_9_gram6_run0 : Option (Grid 12) := box21898_9_gram6_run0Rows.map Grid.ofRows
private theorem box21898_9_gram6_run0_eq : (box21898_9_gram5_left.bind (run row21898Orientation.signs 32 0xa1646153a6326130321063b9a3b8b396a2b5a1b5b175215363726072b35275b170b1b781b271b251b05153215021b6a0b690321063b9b7a8b3a5b1a5ba85b17571a4b674a67421536072b052a142a7327532b7818571b251a051a3215321702150213210b7a8a2b5a1b5b4a5b1a57385b475b17571a470a4b2832153b352a1427042a7327532543270324351b2513251a05140515431532143215021)) = box21898_9_gram6_run0 := by decide +kernel

private def box21898_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_9_gram6_run0.bind (run row21898Orientation.signs 32 0xa1646153a6326130321063b9a3b8b396a2b5a1b5b175215363726072b35275b170b1b781b271b251b05153215021b6a0b690321063b9b7a8b3a5b1a5ba85b17571a4b674a67421536072b052a142a7327532b7818571b251a051a321))).map Grid.toRows)
private def box21898_9_gram6_run32 : Option (Grid 12) := box21898_9_gram6_run32Rows.map Grid.ofRows
private theorem box21898_9_gram6_run32_eq : (box21898_9_gram6_run0.bind (run row21898Orientation.signs 32 0xa1646153a6326130321063b9a3b8b396a2b5a1b5b175215363726072b35275b170b1b781b271b251b05153215021b6a0b690321063b9b7a8b3a5b1a5ba85b17571a4b674a67421536072b052a142a7327532b7818571b251a051a321)) = box21898_9_gram6_run32 := by decide +kernel

private def box21898_9_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_9_gram6_run32.bind (run row21898Orientation.signs 14 0xa1646153a6326130321063b9a3b8b396a2b5a1b5b175215363726072))).map Grid.toRows)
private def box21898_9_gram6_run64 : Option (Grid 12) := box21898_9_gram6_run64Rows.map Grid.ofRows
private theorem box21898_9_gram6_run64_eq : (box21898_9_gram6_run32.bind (run row21898Orientation.signs 14 0xa1646153a6326130321063b9a3b8b396a2b5a1b5b175215363726072)) = box21898_9_gram6_run64 := by decide +kernel

private theorem box21898_9_gram6_run : box21898_9_gram5_left.bind (run row21898Orientation.signs 78 0xa1646153a6326130321063b9a3b8b396a2b5a1b5b175215363726072b35275b170b1b781b271b251b05153215021b6a0b690321063b9b7a8b3a5b1a5ba85b17571a4b674a67421536072b052a142a7327532b7818571b251a051a3215321702150213210b7a8a2b5a1b5b4a5b1a57385b475b17571a470a4b2832153b352a1427042a7327532543270324351b2513251a05140515431532143215021) = box21898_9_gram6_run64 :=
  run_from_eq row21898Orientation.signs 32 46 0xa1646153a6326130321063b9a3b8b396a2b5a1b5b175215363726072b35275b170b1b781b271b251b05153215021b6a0b690321063b9b7a8b3a5b1a5ba85b17571a4b674a67421536072b052a142a7327532b7818571b251a051a3215321702150213210b7a8a2b5a1b5b4a5b1a57385b475b17571a470a4b2832153b352a1427042a7327532543270324351b2513251a05140515431532143215021 box21898_9_gram6_run0_eq (run_from_eq row21898Orientation.signs 32 14 0xa1646153a6326130321063b9a3b8b396a2b5a1b5b175215363726072b35275b170b1b781b271b251b05153215021b6a0b690321063b9b7a8b3a5b1a5ba85b17571a4b674a67421536072b052a142a7327532b7818571b251a051a321 box21898_9_gram6_run32_eq (box21898_9_gram6_run64_eq))

def box21898_9_gram6 : Tree 12 := .close 78 0xa1646153a6326130321063b9a3b8b396a2b5a1b5b175215363726072b35275b170b1b781b271b251b05153215021b6a0b690321063b9b7a8b3a5b1a5ba85b17571a4b674a67421536072b052a142a7327532b7818571b251a051a3215321702150213210b7a8a2b5a1b5b4a5b1a57385b475b17571a470a4b2832153b352a1427042a7327532543270324351b2513251a05140515431532143215021
private theorem box21898_9_gram6_checked : box21898_9_gram6.checkToFrom row21898Orientation.signs (fun _ => false) box21898_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box21898_9_gram6_run (by decide +kernel)

private def box21898_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_9_gram5_right.bind (run row21898Orientation.signs 19 0x63b9b387b375b6746372b481732121303210b7a8b4a884a784a2a73275328271732121303210))).map Grid.toRows)
private def box21898_9_gram7_run0 : Option (Grid 12) := box21898_9_gram7_run0Rows.map Grid.ofRows
private theorem box21898_9_gram7_run0_eq : (box21898_9_gram5_right.bind (run row21898Orientation.signs 19 0x63b9b387b375b6746372b481732121303210b7a8b4a884a784a2a73275328271732121303210)) = box21898_9_gram7_run0 := by decide +kernel

private theorem box21898_9_gram7_run : box21898_9_gram5_right.bind (run row21898Orientation.signs 19 0x63b9b387b375b6746372b481732121303210b7a8b4a884a784a2a73275328271732121303210) = box21898_9_gram7_run0 :=
  box21898_9_gram7_run0_eq

def box21898_9_gram7 : Tree 12 := .close 19 0x63b9b387b375b6746372b481732121303210b7a8b4a884a784a2a73275328271732121303210
private theorem box21898_9_gram7_checked : box21898_9_gram7.checkToFrom row21898Orientation.signs (fun _ => false) box21898_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box21898_9_gram7_run (by decide +kernel)

def box21898_9_gram5 : Tree 12 := .split 3 0xa27443a27642 1 2 (83836418461900) box21898_9_gram6 box21898_9_gram7
private theorem box21898_9_gram5_checked : box21898_9_gram5.checkToFrom row21898Orientation.signs (fun _ => false) box21898_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box21898_9_gram5_run box21898_9_gram5_left_eq box21898_9_gram5_right_eq box21898_9_gram6_checked box21898_9_gram7_checked

private def box21898_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_9_gram4_right.bind (run row21898Orientation.signs 1 0x7642))).map Grid.toRows)
private def box21898_9_gram8_run0 : Option (Grid 12) := box21898_9_gram8_run0Rows.map Grid.ofRows
private theorem box21898_9_gram8_run0_eq : (box21898_9_gram4_right.bind (run row21898Orientation.signs 1 0x7642)) = box21898_9_gram8_run0 := by decide +kernel

private theorem box21898_9_gram8_run : box21898_9_gram4_right.bind (run row21898Orientation.signs 1 0x7642) = box21898_9_gram8_run0 :=
  box21898_9_gram8_run0_eq

def box21898_9_gram8 : Tree 12 := .close 1 0x7642
private theorem box21898_9_gram8_checked : box21898_9_gram8.checkToFrom row21898Orientation.signs (fun _ => false) box21898_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box21898_9_gram8_run (by decide +kernel)

def box21898_9_gram4 : Tree 12 := .split 25 0x548784a7215382713210a7b8a1b5b17521537532b78121303210b17521537532b78121303210b17521537532b78121303210 2 4 (-58604678423256) box21898_9_gram5 box21898_9_gram8
private theorem box21898_9_gram4_checked : box21898_9_gram4.checkToFrom row21898Orientation.signs (fun _ => false) box21898_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box21898_9_gram4_run box21898_9_gram4_left_eq box21898_9_gram4_right_eq box21898_9_gram5_checked box21898_9_gram8_checked

def box21898_9_gram0 : Tree 12 := .split 32 0xb175a17521303210a7b8a7b521537532b781537121303210b3a5ba857385b1752153b78153712130321085baba857385b1752153b78185715371735121303210 2 4 (-93891949984597) box21898_9_gram1 box21898_9_gram4
private theorem box21898_9_gram0_checked : box21898_9_gram0.checkToFrom row21898Orientation.signs (fun _ => false) box21898_9_start = true :=
  Tree.checkToFrom_split_eq box21898_9_gram0_run box21898_9_gram0_left_eq box21898_9_gram0_right_eq box21898_9_gram1_checked box21898_9_gram4_checked

def box21898_9 : CoherenceTree 12 := .box box21898_9_gram0

theorem box21898_9_checked : box21898_9.withAngles row21898Pattern row21898Orientation.signs row21898Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21898Pattern) (s := row21898Orientation.signs) (cuts := row21898Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box21898_9_gram0)
    box21898_9_start_eq box21898_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
