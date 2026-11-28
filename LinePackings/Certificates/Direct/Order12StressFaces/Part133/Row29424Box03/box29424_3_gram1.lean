module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box03.Bounds

/-! # Gram checks for row 29424 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29424_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_3_gram0_left.bind (run row29424Orientation.signs 3 0x872060316082))).map Grid.toRows)
private def box29424_3_gram1_run0 : Option (Grid 12) := box29424_3_gram1_run0Rows.map Grid.ofRows
private theorem box29424_3_gram1_run0_eq : (box29424_3_gram0_left.bind (run row29424Orientation.signs 3 0x872060316082)) = box29424_3_gram1_run0 := by decide +kernel

private theorem box29424_3_gram1_run : box29424_3_gram0_left.bind (run row29424Orientation.signs 3 0x872060316082) = box29424_3_gram1_run0 :=
  box29424_3_gram1_run0_eq

private def box29424_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_3_gram1_run0 0 0 2 4 (-101662979667132) false).map Grid.toRows)
private def box29424_3_gram1_left : Option (Grid 12) := box29424_3_gram1_leftRows.map Grid.ofRows
private theorem box29424_3_gram1_left_eq : splitChild? row29424Orientation.signs box29424_3_gram1_run0 0 0 2 4 (-101662979667132) false = box29424_3_gram1_left := by decide +kernel

private def box29424_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_3_gram1_run0 0 0 2 4 (-101662979667132) true).map Grid.toRows)
private def box29424_3_gram1_right : Option (Grid 12) := box29424_3_gram1_rightRows.map Grid.ofRows
private theorem box29424_3_gram1_right_eq : splitChild? row29424Orientation.signs box29424_3_gram1_run0 0 0 2 4 (-101662979667132) true = box29424_3_gram1_right := by decide +kernel

private def box29424_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_3_gram1_left.bind (run row29424Orientation.signs 9 0x814080626021847087408120217484728420))).map Grid.toRows)
private def box29424_3_gram2_run0 : Option (Grid 12) := box29424_3_gram2_run0Rows.map Grid.ofRows
private theorem box29424_3_gram2_run0_eq : (box29424_3_gram1_left.bind (run row29424Orientation.signs 9 0x814080626021847087408120217484728420)) = box29424_3_gram2_run0 := by decide +kernel

private theorem box29424_3_gram2_run : box29424_3_gram1_left.bind (run row29424Orientation.signs 9 0x814080626021847087408120217484728420) = box29424_3_gram2_run0 :=
  box29424_3_gram2_run0_eq

private def box29424_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_3_gram2_run0 0 0 2 4 (-140895477128840) false).map Grid.toRows)
private def box29424_3_gram2_left : Option (Grid 12) := box29424_3_gram2_leftRows.map Grid.ofRows
private theorem box29424_3_gram2_left_eq : splitChild? row29424Orientation.signs box29424_3_gram2_run0 0 0 2 4 (-140895477128840) false = box29424_3_gram2_left := by decide +kernel

private def box29424_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_3_gram2_run0 0 0 2 4 (-140895477128840) true).map Grid.toRows)
private def box29424_3_gram2_right : Option (Grid 12) := box29424_3_gram2_rightRows.map Grid.ofRows
private theorem box29424_3_gram2_right_eq : splitChild? row29424Orientation.signs box29424_3_gram2_run0 0 0 2 4 (-140895477128840) true = box29424_3_gram2_right := by decide +kernel

private def box29424_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_3_gram2_left.bind (run row29424Orientation.signs 1 0x8420))).map Grid.toRows)
private def box29424_3_gram3_run0 : Option (Grid 12) := box29424_3_gram3_run0Rows.map Grid.ofRows
private theorem box29424_3_gram3_run0_eq : (box29424_3_gram2_left.bind (run row29424Orientation.signs 1 0x8420)) = box29424_3_gram3_run0 := by decide +kernel

private theorem box29424_3_gram3_run : box29424_3_gram2_left.bind (run row29424Orientation.signs 1 0x8420) = box29424_3_gram3_run0 :=
  box29424_3_gram3_run0_eq

def box29424_3_gram3 : Tree 12 := .close 1 0x8420
private theorem box29424_3_gram3_checked : box29424_3_gram3.checkToFrom row29424Orientation.signs (fun _ => false) box29424_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box29424_3_gram3_run (by decide +kernel)

private def box29424_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_3_gram2_right.bind (run row29424Orientation.signs 32 0x87a585a4876475a3768254718621a470a37085407540a340734081407140541075a885a750a4a08470625471a0517541a341a47084708540714075a885a7a187a087a18650a4a68460848764867270625471a0517541a47085407140a087a186a6846084617487645073a682768286727062a4715471a05175417680a47073407140a287a087a186a684608461748764a682867270625061862160217680a4708140a0872184608461748764a08286727062814280428621602176408140a28721846084617486728472874276428042))).map Grid.toRows)
private def box29424_3_gram4_run0 : Option (Grid 12) := box29424_3_gram4_run0Rows.map Grid.ofRows
private theorem box29424_3_gram4_run0_eq : (box29424_3_gram2_right.bind (run row29424Orientation.signs 32 0x87a585a4876475a3768254718621a470a37085407540a340734081407140541075a885a750a4a08470625471a0517541a341a47084708540714075a885a7a187a087a18650a4a68460848764867270625471a0517541a47085407140a087a186a6846084617487645073a682768286727062a4715471a05175417680a47073407140a287a087a186a684608461748764a682867270625061862160217680a4708140a0872184608461748764a08286727062814280428621602176408140a28721846084617486728472874276428042)) = box29424_3_gram4_run0 := by decide +kernel

private def box29424_3_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_3_gram4_run0.bind (run row29424Orientation.signs 32 0x87a585a4876475a3768254718621a470a37085407540a340734081407140541075a885a750a4a08470625471a0517541a341a47084708540714075a885a7a187a087a18650a4a68460848764867270625471a0517541a47085407140a087a186a6846084617487645073a682768286727062a4715471a05175417680a47073407140a287a087a186a684608461748764))).map Grid.toRows)
private def box29424_3_gram4_run32 : Option (Grid 12) := box29424_3_gram4_run32Rows.map Grid.ofRows
private theorem box29424_3_gram4_run32_eq : (box29424_3_gram4_run0.bind (run row29424Orientation.signs 32 0x87a585a4876475a3768254718621a470a37085407540a340734081407140541075a885a750a4a08470625471a0517541a341a47084708540714075a885a7a187a087a18650a4a68460848764867270625471a0517541a47085407140a087a186a6846084617487645073a682768286727062a4715471a05175417680a47073407140a287a087a186a684608461748764)) = box29424_3_gram4_run32 := by decide +kernel

private def box29424_3_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_3_gram4_run32.bind (run row29424Orientation.signs 32 0x87a585a4876475a3768254718621a470a37085407540a340734081407140541075a885a750a4a08470625471a0517541a341a47084708540714075a885a7a187a087a18650a4a6846084876486727062))).map Grid.toRows)
private def box29424_3_gram4_run64 : Option (Grid 12) := box29424_3_gram4_run64Rows.map Grid.ofRows
private theorem box29424_3_gram4_run64_eq : (box29424_3_gram4_run32.bind (run row29424Orientation.signs 32 0x87a585a4876475a3768254718621a470a37085407540a340734081407140541075a885a750a4a08470625471a0517541a341a47084708540714075a885a7a187a087a18650a4a6846084876486727062)) = box29424_3_gram4_run64 := by decide +kernel

private def box29424_3_gram4_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_3_gram4_run64.bind (run row29424Orientation.signs 8 0x87a585a4876475a3768254718621a470))).map Grid.toRows)
private def box29424_3_gram4_run96 : Option (Grid 12) := box29424_3_gram4_run96Rows.map Grid.ofRows
private theorem box29424_3_gram4_run96_eq : (box29424_3_gram4_run64.bind (run row29424Orientation.signs 8 0x87a585a4876475a3768254718621a470)) = box29424_3_gram4_run96 := by decide +kernel

private theorem box29424_3_gram4_run : box29424_3_gram2_right.bind (run row29424Orientation.signs 104 0x87a585a4876475a3768254718621a470a37085407540a340734081407140541075a885a750a4a08470625471a0517541a341a47084708540714075a885a7a187a087a18650a4a68460848764867270625471a0517541a47085407140a087a186a6846084617487645073a682768286727062a4715471a05175417680a47073407140a287a087a186a684608461748764a682867270625061862160217680a4708140a0872184608461748764a08286727062814280428621602176408140a28721846084617486728472874276428042) = box29424_3_gram4_run96 :=
  run_from_eq row29424Orientation.signs 32 72 0x87a585a4876475a3768254718621a470a37085407540a340734081407140541075a885a750a4a08470625471a0517541a341a47084708540714075a885a7a187a087a18650a4a68460848764867270625471a0517541a47085407140a087a186a6846084617487645073a682768286727062a4715471a05175417680a47073407140a287a087a186a684608461748764a682867270625061862160217680a4708140a0872184608461748764a08286727062814280428621602176408140a28721846084617486728472874276428042 box29424_3_gram4_run0_eq (run_from_eq row29424Orientation.signs 32 40 0x87a585a4876475a3768254718621a470a37085407540a340734081407140541075a885a750a4a08470625471a0517541a341a47084708540714075a885a7a187a087a18650a4a68460848764867270625471a0517541a47085407140a087a186a6846084617487645073a682768286727062a4715471a05175417680a47073407140a287a087a186a684608461748764 box29424_3_gram4_run32_eq (run_from_eq row29424Orientation.signs 32 8 0x87a585a4876475a3768254718621a470a37085407540a340734081407140541075a885a750a4a08470625471a0517541a341a47084708540714075a885a7a187a087a18650a4a6846084876486727062 box29424_3_gram4_run64_eq (box29424_3_gram4_run96_eq)))

def box29424_3_gram4 : Tree 12 := .close 104 0x87a585a4876475a3768254718621a470a37085407540a340734081407140541075a885a750a4a08470625471a0517541a341a47084708540714075a885a7a187a087a18650a4a68460848764867270625471a0517541a47085407140a087a186a6846084617487645073a682768286727062a4715471a05175417680a47073407140a287a087a186a684608461748764a682867270625061862160217680a4708140a0872184608461748764a08286727062814280428621602176408140a28721846084617486728472874276428042
private theorem box29424_3_gram4_checked : box29424_3_gram4.checkToFrom row29424Orientation.signs (fun _ => false) box29424_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box29424_3_gram4_run (by decide +kernel)

def box29424_3_gram2 : Tree 12 := .split 9 0x814080626021847087408120217484728420 2 4 (-140895477128840) box29424_3_gram3 box29424_3_gram4
private theorem box29424_3_gram2_checked : box29424_3_gram2.checkToFrom row29424Orientation.signs (fun _ => false) box29424_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box29424_3_gram2_run box29424_3_gram2_left_eq box29424_3_gram2_right_eq box29424_3_gram3_checked box29424_3_gram4_checked

private def box29424_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_3_gram1_right.bind (run row29424Orientation.signs 26 0x32103240214042303210324121404230321032414231214032102170714070626021217071406074706260316174607470627642))).map Grid.toRows)
private def box29424_3_gram5_run0 : Option (Grid 12) := box29424_3_gram5_run0Rows.map Grid.ofRows
private theorem box29424_3_gram5_run0_eq : (box29424_3_gram1_right.bind (run row29424Orientation.signs 26 0x32103240214042303210324121404230321032414231214032102170714070626021217071406074706260316174607470627642)) = box29424_3_gram5_run0 := by decide +kernel

private theorem box29424_3_gram5_run : box29424_3_gram1_right.bind (run row29424Orientation.signs 26 0x32103240214042303210324121404230321032414231214032102170714070626021217071406074706260316174607470627642) = box29424_3_gram5_run0 :=
  box29424_3_gram5_run0_eq

def box29424_3_gram5 : Tree 12 := .close 26 0x32103240214042303210324121404230321032414231214032102170714070626021217071406074706260316174607470627642
private theorem box29424_3_gram5_checked : box29424_3_gram5.checkToFrom row29424Orientation.signs (fun _ => false) box29424_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box29424_3_gram5_run (by decide +kernel)

def box29424_3_gram1 : Tree 12 := .split 3 0x872060316082 2 4 (-101662979667132) box29424_3_gram2 box29424_3_gram5
theorem box29424_3_gram1_checked : box29424_3_gram1.checkToFrom row29424Orientation.signs (fun _ => false) box29424_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box29424_3_gram1_run box29424_3_gram1_left_eq box29424_3_gram1_right_eq box29424_3_gram2_checked box29424_3_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
